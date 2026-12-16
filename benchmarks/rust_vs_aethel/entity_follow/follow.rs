use std::hint::black_box;
use std::time::Instant;

const BRAND: u64 = 1;

#[repr(C)]
#[derive(Clone, Copy)]
struct Slot {
    dense_index: u32,
    generation: u32,
    next_free: u32,
    live: bool,
    retired: bool,
}

fn mix(x0: u64) -> u64 {
    let mut x = x0.wrapping_add(0x9e3779b97f4a7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

#[inline(always)]
fn pack_id(slot: usize, generation: u32) -> u64 {
    slot as u64 | ((generation as u64) << 24) | (BRAND << 44)
}

#[inline(always)]
fn resolve(slots: &[Slot], id: u64) -> Option<usize> {
    let slot_index = (id & 0x00ff_ffff) as usize;
    let generation = ((id >> 24) & 0x000f_ffff) as u32;
    let brand = id >> 44;
    if brand != BRAND || slot_index >= slots.len() {
        return None;
    }
    let slot = &slots[slot_index];
    if !slot.live || slot.generation != generation {
        return None;
    }
    Some(slot.dense_index as usize)
}

fn main() {
    let mut n = 4096usize;
    let mut pattern = "local";
    let mut metadata = false;
    let mut api = "get";
    for arg in std::env::args().skip(1) {
        if let Some(v) = arg.strip_prefix("--n=") { n = v.parse().unwrap(); }
        else if let Some(v) = arg.strip_prefix("--pattern=") { pattern = Box::leak(v.to_owned().into_boxed_str()); }
        else if arg == "--metadata" { metadata = true; }
        else if arg == "--projected" { api = "projected"; }
    }
    assert!(n > 0 && n <= (1 << 24));

    let mut slots = vec![Slot { dense_index: 0, generation: 0, next_free: u32::MAX, live: false, retired: false }; n];
    let mut ids = Vec::with_capacity(n);
    let mut dense_to_slot = Vec::with_capacity(n);
    let mut xs = Vec::with_capacity(n);
    let mut ys = Vec::with_capacity(n);
    let mut follows = Vec::with_capacity(n);
    let mut metadata_column: Vec<[u8; 128]> = if metadata { Vec::with_capacity(n) } else { Vec::new() };
    for i in 0..n {
        ids.push(pack_id(i, 0));
        slots[i] = Slot { dense_index: i as u32, generation: 0, next_free: u32::MAX, live: true, retired: false };
        dense_to_slot.push(i as u32);
        xs.push(mix(i as u64));
        ys.push(mix(i as u64 + 17));
        follows.push(0u64);
        if metadata {
            let mut field = [0u8; 128];
            field.fill(i as u8);
            metadata_column.push(field);
        }
    }
    for i in 0..n {
        let target = match pattern {
            "local" => (i + 1) % n,
            "random" | "stale" => (mix(i as u64) as usize) % n,
            _ => panic!("unknown pattern"),
        };
        follows[i] = pack_id(target, 0);
        if pattern == "stale" && i % 5 == 0 { follows[i] = follows[i].wrapping_add(1 << 24); }
    }
    black_box((&mut ids, &mut dense_to_slot, &mut xs, &mut ys, &mut follows));

    let start = Instant::now();
    let mut checksum = 0u64;
    for i in 0..n {
        let Some(source_row) = resolve(&slots, ids[i]) else { continue };
        let target_id = follows[source_row];
        let Some(target_row) = resolve(&slots, target_id) else {
            checksum = checksum.wrapping_add(0xd6e8feb86659fd93 ^ i as u64);
            continue;
        };
        checksum = checksum.wrapping_add(xs[target_row] ^ ys[target_row].rotate_left(13));
        if metadata && i % 997 == 0 { checksum = checksum.wrapping_add(metadata_column[target_row][i % 128] as u64); }
    }
    let elapsed_ns = start.elapsed().as_nanos();
    black_box(checksum);
    let payload_bytes = n * (24 + if metadata { 128 } else { 0 });
    let total_capacity_bytes = n * (std::mem::size_of::<Slot>() + std::mem::size_of::<u32>() + std::mem::size_of::<u64>() + 24 + if metadata { 128 } else { 0 });
    println!("impl=rust n={n} pattern={pattern} metadata={} api={api} sizeof_entity={} checksum={checksum} elapsed_ns={elapsed_ns} payload_bytes={payload_bytes} slot_bytes={} total_capacity_bytes={total_capacity_bytes}", metadata as u8, 24 + if metadata { 128 } else { 0 }, std::mem::size_of::<Slot>());
}
