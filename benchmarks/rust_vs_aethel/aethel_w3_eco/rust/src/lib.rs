use ::std::hint::black_box;
use ::std::time::Instant;

use ::bytemuck::cast_slice_mut;
use ::rayon::prelude::*;
use ::regex::{Regex, RegexSet};
use ::tokio::sync::mpsc;

pub fn bench_serde(events: &[TelemetryEvent], passes: u32) -> u64 {
    let t0 = Instant::now();
    let mut acc: u64 = 0;
    for p in 0..passes {
        for ev in events {
            if ev.hdr()
                && ev.raytracing()
                && !ev.vsync()
                && ev.bloom()
                && ev.vrr()
                && ev.fps == 112
                && ((ev.frame_id & 7) == 0)
            {
                let s = ::serde_json::to_string(ev).expect("serialize");
                let parsed: TelemetryEvent = ::serde_json::from_str(&s).expect("deserialize");
                acc = acc.wrapping_add(parsed.fps as u64 + parsed.frame_id + p as u64);
            }
        }
    }
    let ms = t0.elapsed().as_secs_f64() * 1000.0;
    eprintln!("stage serde_ms={:.3}", ms);
    black_box(acc)
}

pub fn bench_bytemuck(q: RichVertex_rgba_timestampQuery<'_>, passes: u32) -> u64 {
    let t0 = Instant::now();
    let mut sum: u64 = 0;
    let rgba_words: &mut [u32] = cast_slice_mut(q.rgba);
    let ts_slice: &[u64] = q.timestamp;
    for p in 0..passes {
        for w in rgba_words.iter_mut() {
            *w = (*w | 0xFF00_0000).wrapping_add(p);
        }
        for i in 0..rgba_words.len() {
            sum = sum.wrapping_add((rgba_words[i] as u64) ^ ts_slice[i]);
        }
    }
    let ms = t0.elapsed().as_secs_f64() * 1000.0;
    eprintln!("stage bytemuck_ms={:.3}", ms);
    black_box(sum)
}

pub fn bench_rayon(
    q: SimParticle_px_scoreQuery<'_>,
    fma_chunk: impl Fn(&mut [f32]) + Send + Sync,
    reduce_word: impl Fn(u32) -> u64 + Send + Sync,
) -> u64 {
    let t0 = Instant::now();
    for _ in 0..12 {
        q.px.par_chunks_mut(4096).for_each(|chunk| fma_chunk(chunk));
    }
    let sum: u64 = q
        .px
        .par_iter()
        .zip(q.score.par_iter())
        .map(|(&px, &sc)| reduce_word(px.to_bits() ^ sc))
        .sum();
    let ms = t0.elapsed().as_secs_f64() * 1000.0;
    eprintln!("stage rayon_ms={:.3}", ms);
    black_box(sum)
}

pub fn bench_tokio(
    packets: &[AsyncPacket],
    passes: u32,
    on_batch: impl Fn(&[AsyncPacket]) -> u64,
) -> u64 {
    let t0 = Instant::now();
    let shared: ::std::sync::Arc<[AsyncPacket]> = ::std::sync::Arc::from(packets);
    let rt = ::tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .expect("tokio runtime");
    let total = rt.block_on(async move {
        let (tx, mut rx) = mpsc::channel::<[AsyncPacket; 64]>(256);
        let mut handles = Vec::with_capacity(4);
        let chunk_len = shared.len() / 4;
        for p in 0usize..4 {
            let ptx = tx.clone();
            let s = ::std::sync::Arc::clone(&shared);
            handles.push(::tokio::spawn(async move {
                let sub = &s[p * chunk_len..(p + 1) * chunk_len];
                for _ in 0..passes {
                    let mut base = 0usize;
                    while base + 64 <= sub.len() {
                        let frame: [AsyncPacket; 64] = ::core::array::from_fn(|j| sub[base + j]);
                        ptx.send(frame).await.expect("send");
                        base += 64;
                    }
                }
            }));
        }
        drop(tx);
        let mut acc: u64 = 0;
        while let Some(frame) = rx.recv().await {
            acc = acc.wrapping_add(on_batch(&frame));
        }
        for h in handles {
            h.await.expect("join");
        }
        acc
    });
    let ms = t0.elapsed().as_secs_f64() * 1000.0;
    eprintln!("stage tokio_ms={:.3}", ms);
    black_box(total)
}

pub fn bench_regex(
    log_text: &str,
    q: LogEntry_severity_lvl_len_codeQuery<'_>,
    passes: u32,
    on_entry: impl Fn(u8, u16, u32) -> u64,
) -> u64 {
    let t0 = Instant::now();
    let set = RegexSet::new([r"ERROR", r"WARN", r"code=\d+"]).expect("regex set");
    let re = Regex::new(r"(?P<lvl>INFO|WARN|ERROR):(?P<mod>[a-z_]+)=(?P<code>\d+)").expect("regex");
    let set_hits = set.matches(log_text).into_iter().count() as u64;
    let mut count = 0usize;
    let max_len = q.len;
    for cap in re.captures_iter(log_text) {
        if count >= max_len {
            break;
        }
        let lvl = cap.name("lvl").map(|m| m.as_str()).unwrap_or("");
        let sev: u8 = match lvl.as_bytes().first().copied().unwrap_or(0) {
            b'E' => 3,
            b'W' => 2,
            _ => 1,
        };
        let code: u32 = cap["code"].parse().unwrap_or(0);
        q.severity[count] = sev;
        q.lvl_len[count] = lvl.len() as u16;
        q.code[count] = code;
        count += 1;
    }
    let sevs = &q.severity[..count];
    let llens = &q.lvl_len[..count];
    let codes = &mut q.code[..count];
    let mut acc = set_hits;
    for p in 0..passes {
        for i in 0..count {
            let c = codes[i].wrapping_add(p & 3);
            codes[i] = c;
            acc = acc.wrapping_add(on_entry(sevs[i], llens[i], c));
        }
    }
    let ms = t0.elapsed().as_secs_f64() * 1000.0;
    eprintln!("stage regex_ms={:.3}", ms);
    black_box(acc)
}
