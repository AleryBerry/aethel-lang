use ::serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Serialize, Deserialize, PartialEq, Debug)]
pub struct TelemetryEvent {
    pub hdr: bool,
    pub vsync: bool,
    pub raytracing: bool,
    pub dlss: bool,
    pub bloom: bool,
    pub vrr: bool,
    #[serde(rename = "target_fps")]
    pub fps: u32,
    #[serde(default)]
    pub frame_id: u64,
}
