import Aethel.Entities.PoolLayout

namespace Aethel.Tests.PoolLayoutTests

open Aethel.Entities.Pool.Layout

-- {tag:u8, id:u64, pose:{u32,{u32,u32}}} cap 3 -> order id, pose, tag, cached 0, 64, 128
example :
    let tag : Field := { tag := 0, size := 1, alignment := 1, cached := 0 }
    let id : Field := { tag := 1, size := 8, alignment := 8, cached := 0 }
    let pose : Field := { tag := 2, size := 12, alignment := 4, cached := 0 }
    let placed := place 3 0 (zigOrder [tag, id, pose])
    placed.map (·.tag) = [1, 2, 0] ∧ placed.map (·.cached) = [0, 64, 128] := by
  decide

-- {a:u32, b:f32, c:u64} cap 20 -> order c, a, b, cached 0, 192, 320
example :
    let a : Field := { tag := 0, size := 4, alignment := 4, cached := 0 }
    let b : Field := { tag := 1, size := 4, alignment := 4, cached := 0 }
    let c : Field := { tag := 2, size := 8, alignment := 8, cached := 0 }
    let placed := place 20 0 (zigOrder [a, b, c])
    placed.map (·.tag) = [2, 0, 1] ∧ placed.map (·.cached) = [0, 192, 320] := by
  decide

-- {z:void, w:u16} cap 5 -> order w, cached 0
example :
    let z : Field := { tag := 0, size := 0, alignment := 1, cached := 0 }
    let w : Field := { tag := 1, size := 2, alignment := 2, cached := 0 }
    let placed := place 5 0 (zigOrder [z, w])
    placed.map (·.tag) = [1] ∧ placed.map (·.cached) = [0] := by
  decide

end Aethel.Tests.PoolLayoutTests
