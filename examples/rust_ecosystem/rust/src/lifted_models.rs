use ::bytemuck::{Pod, Zeroable as _};
use ::serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, PartialEq, Eq, Hash, Debug)]
pub struct FeatureFlags {
    pub hdr: bool,
    pub vsync: bool,
    pub raytracing: bool,
    pub dlss: bool,
    #[serde(rename = "preset_id")]
    pub preset: u32,
    pub shadow_cascade: bool,
}

#[derive(Pod, Zeroable, Serialize, Deserialize, PartialEq, Debug)]
pub struct PaddedSensor {
    pub tag: u8,
    pub timestamp: u64,
    pub channel: u8,
    pub reading: u32,
    pub flags: u16,
}

pub fn verify_lifted_serde_batch(batch: &[FeatureFlags]) -> bool {
    let json = ::serde_json::to_string(batch).expect("serialize lifted FeatureFlags batch");
    if !json.contains("\"preset_id\"") {
        return false;
    }
    let decoded: Vec<FeatureFlags> = ::serde_json::from_str(&json).expect("deserialize lifted FeatureFlags batch");
    decoded == batch
}

pub fn toggle_raytracing_lens(flags: &mut FeatureFlags) -> u32 {
    flags.raytracing = !flags.raytracing;
    flags.preset += 1;
    flags.preset
}

pub fn sum_rescued_pod_sensors(sensors: &[PaddedSensor]) -> u64 {
    let words: &[u64] = ::bytemuck::cast_slice(sensors);
    let mut total: u64 = 0;
    for s in sensors {
        total = total.wrapping_add(s.timestamp);
    }
    if !words.is_empty() {
        total
    } else {
        0
    }
}
