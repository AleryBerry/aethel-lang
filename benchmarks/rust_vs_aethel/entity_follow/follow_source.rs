use std::hint::black_box;
use std::num::NonZeroU64;

const N: usize = 4096;
const REPEATS: usize = 256;
const BRAND: u64 = 1;
const STALE_SENTINEL: u64 = 0xd6e8feb86659fd93;

#[repr(C)]
struct Position {
    x: u64,
    y: u64,
}

const _: () = assert!(size_of::<Option<NonZeroU64>>() == 8);

#[repr(C)]
#[derive(Clone, Copy)]
struct Slot {
    dense_index: u32,
    generation: u32,
    next_free: Option<u32>,
    live: bool,
    retired: bool,
}

#[inline(always)]
fn pack_id(slot: usize, generation: u32) -> NonZeroU64 {
    NonZeroU64::new(slot as u64 | ((generation as u64) << 24) | (BRAND << 44)).unwrap()
}

#[inline(always)]
fn resolve(slots: &[Slot], id: NonZeroU64) -> Option<usize> {
    let id = id.get();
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
    let mut slots: Vec<_> = (0..N)
        .map(|i| Slot {
            dense_index: 0,
            generation: 0,
            next_free: (i + 1 < N).then_some((i + 1) as u32),
            live: false,
            retired: false,
        })
        .collect();
    let mut free_head = Some(0u32);
    let mut dense_to_slot = Vec::with_capacity(N);
    let mut ids = Vec::with_capacity(N);
    let mut positions = Vec::with_capacity(N);
    let mut follows = Vec::with_capacity(N);
    for i in 0..N {
        let target = if i == 0 { None } else { Some(ids[i - 1]) };
        let index = free_head.expect("pool full");
        let slot = &mut slots[index as usize];
        free_head = slot.next_free;
        slot.dense_index = i as u32;
        slot.live = true;
        dense_to_slot.push(index);
        positions.push(Position {
            x: i as u64 * 17 + 3,
            y: i as u64 * 31 + 9,
        });
        follows.push(target);
        ids.push(pack_id(index as usize, slot.generation));
    }
    black_box((&slots, &dense_to_slot, &ids, &positions, &follows));

    let mut checksum = 0u64;
    for _ in 0..REPEATS {
        for i in 0..N {
            let contribution = match resolve(&slots, ids[i]).map(|row| follows[row]) {
                Some(Some(target)) => match resolve(&slots, target) {
                    Some(row) => positions[row].x,
                    None => STALE_SENTINEL,
                },
                Some(None) => 1,
                None => STALE_SENTINEL,
            };
            checksum = checksum.wrapping_add(contribution);
        }
    }
    black_box(checksum);
    println!("checksum={checksum}");
}
