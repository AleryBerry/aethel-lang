use std::hint::black_box;
use std::time::Instant;

use bytemuck::{cast_slice_mut, Pod, Zeroable};
use rayon::prelude::*;
use regex::{Regex, RegexSet};
use serde::{Deserialize, Serialize};
use tokio::sync::mpsc;

#[derive(Clone, Copy, Serialize, Deserialize, PartialEq, Debug)]
struct TelemetryEvent {
    hdr: bool,
    vsync: bool,
    raytracing: bool,
    dlss: bool,
    bloom: bool,
    vrr: bool,
    #[serde(rename = "target_fps")]
    fps: u32,
    #[serde(default)]
    frame_id: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
struct RichVertex {
    tag: u8,
    _pad0: [u8; 7],
    timestamp: u64,
    x: f32,
    y: f32,
    z: f32,
    channel: u8,
    _pad1: [u8; 3],
    rgba: u32,
    flags: u16,
    _pad2: [u8; 2],
}

#[derive(Clone, Copy)]
struct SimParticle {
    px: f32,
    vx: f32,
    score: u32,
    id: u64,
    team: u32,
    material: u32,
    epoch: u64,
}

fn fma_chunk_rs(chunk: &mut [SimParticle]) {
    for pt in chunk.iter_mut() {
        pt.px = pt.px * 1.0009765625 + 0.25;
    }
}

fn reduce_word_rs(bits: u32) -> u64 {
    (bits as u64).wrapping_mul(3).wrapping_add(1)
}

fn on_tokio_msg_rs(v: u32) -> u64 {
    (v as u64).wrapping_mul(3).wrapping_add(1)
}

fn on_regex_cap_rs(lvl: &str, code: u32) -> u64 {
    (lvl.len() as u64).wrapping_mul(1000).wrapping_add(code as u64)
}

fn bench_serde(events: &[TelemetryEvent], passes: u32) -> (u64, f64) {
    let t0 = Instant::now();
    let mut acc: u64 = 0;
    for p in 0..passes {
        for ev in events {
            if ev.hdr && ev.raytracing && !ev.vsync && ev.bloom && ev.vrr && ev.fps == 112 && ((ev.frame_id & 7) == 0) {
                let s = serde_json::to_string(ev).expect("serialize");
                let parsed: TelemetryEvent = serde_json::from_str(&s).expect("deserialize");
                acc = acc.wrapping_add(parsed.fps as u64 + parsed.frame_id + p as u64);
            }
        }
    }
    (black_box(acc), t0.elapsed().as_secs_f64() * 1000.0)
}

fn bench_bytemuck(verts: &mut [RichVertex], passes: u32) -> (u64, f64) {
    let t0 = Instant::now();
    let mut sum: u64 = 0;
    for p in 0..passes {
        {
            let words: &mut [u32] = cast_slice_mut(verts);
            let mut idx = 8usize;
            while idx < words.len() {
                words[idx] = (words[idx] | 0xFF00_0000).wrapping_add(p);
                idx += 10;
            }
        }
        for v in verts.iter() {
            sum = sum.wrapping_add((v.rgba as u64) ^ v.timestamp);
        }
    }
    (black_box(sum), t0.elapsed().as_secs_f64() * 1000.0)
}

fn bench_rayon(particles: &mut [SimParticle]) -> (u64, f64) {
    let t0 = Instant::now();
    for _ in 0..12 {
        particles.par_chunks_mut(4096).for_each(fma_chunk_rs);
    }
    let sum: u64 = particles
        .par_iter()
        .map(|pt| reduce_word_rs(pt.px.to_bits() ^ pt.score))
        .sum();
    (black_box(sum), t0.elapsed().as_secs_f64() * 1000.0)
}

fn bench_tokio(msgs_per_producer: u32) -> (u64, f64) {
    let t0 = Instant::now();
    let rt = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .expect("tokio runtime");
    let total = rt.block_on(async move {
        let (tx, mut rx) = mpsc::channel::<u32>(256);
        let mut handles = Vec::with_capacity(4);
        for p in 0u32..4 {
            let ptx = tx.clone();
            handles.push(tokio::spawn(async move {
                for k in 0..msgs_per_producer {
                    ptx.send(p * 1000 + k).await.expect("send");
                }
            }));
        }
        drop(tx);
        let mut acc: u64 = 0;
        while let Some(v) = rx.recv().await {
            acc = acc.wrapping_add(on_tokio_msg_rs(v));
        }
        for h in handles {
            h.await.expect("join");
        }
        acc
    });
    (black_box(total), t0.elapsed().as_secs_f64() * 1000.0)
}

fn bench_regex(log_text: &str) -> (u64, f64) {
    let t0 = Instant::now();
    let set = RegexSet::new([r"ERROR", r"WARN", r"code=\d+"]).expect("regex set");
    let re = Regex::new(r"(?P<lvl>INFO|WARN|ERROR):(?P<mod>[a-z_]+)=(?P<code>\d+)").expect("regex");
    let set_hits = set.matches(log_text).into_iter().count() as u64;
    let mut acc = set_hits;
    for cap in re.captures_iter(log_text) {
        let lvl = cap.name("lvl").map(|m| m.as_str()).unwrap_or("");
        let code: u32 = cap["code"].parse().unwrap_or(0);
        acc = acc.wrapping_add(on_regex_cap_rs(lvl, code));
    }
    (black_box(acc), t0.elapsed().as_secs_f64() * 1000.0)
}

fn main() {
    let t_all = Instant::now();

    let mut events = Vec::with_capacity(500_000);
    for i in 0u32..500_000 {
        events.push(TelemetryEvent {
            hdr: (i & 1) == 0,
            vsync: (i & 3) == 1,
            raytracing: (i & 2) == 0,
            dlss: (i & 4) != 0,
            bloom: true,
            vrr: (i & 8) == 0,
            fps: 60 + (i & 63),
            frame_id: (i as u64) * 7,
        });
    }
    let (serde_sum, serde_ms) = bench_serde(&events, 8);

    let mut verts = Vec::with_capacity(1_000_000);
    for i in 0u32..1_000_000 {
        verts.push(RichVertex {
            tag: (i & 255) as u8,
            _pad0: [0; 7],
            timestamp: (i as u64) * 3,
            x: 1.5,
            y: 2.5,
            z: 3.5,
            channel: (i & 7) as u8,
            _pad1: [0; 3],
            rgba: i & 0x00FF_FFFF,
            flags: (i & 0xFFFF) as u16,
            _pad2: [0; 2],
        });
    }
    let (bytemuck_sum, bytemuck_ms) = bench_bytemuck(&mut verts, 12);

    let mut particles = Vec::with_capacity(1_000_000);
    let mut fv: f32 = 0.0;
    for i in 0u32..1_000_000 {
        particles.push(SimParticle {
            px: fv,
            vx: 0.5,
            score: i & 1023,
            id: i as u64,
            team: i & 7,
            material: i & 15,
            epoch: (i as u64) + 100,
        });
        fv += 0.25;
        if fv >= 128.0 {
            fv = 0.0;
        }
    }
    let (rayon_sum, rayon_ms) = bench_rayon(&mut particles);

    let (tokio_sum, tokio_ms) = bench_tokio(2000);

    let unit = "INFO:render=200 WARN:audio=404 ERROR:ecs=500 INFO:io=101\n";
    let log_text = unit.repeat(2500);
    let (regex_sum, regex_ms) = bench_regex(&log_text);

    let total_sum = serde_sum
        .wrapping_add(bytemuck_sum)
        .wrapping_add(rayon_sum)
        .wrapping_add(tokio_sum)
        .wrapping_add(regex_sum);
    let total_ms = t_all.elapsed().as_secs_f64() * 1000.0;

    println!(
        "w3_rust_eco serde_ms={:.3} bytemuck_ms={:.3} rayon_ms={:.3} tokio_ms={:.3} regex_ms={:.3} total_ms={:.3} checksum={}",
        serde_ms, bytemuck_ms, rayon_ms, tokio_ms, regex_ms, total_ms, total_sum
    );
}
