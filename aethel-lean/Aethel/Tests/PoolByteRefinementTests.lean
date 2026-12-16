import Aethel.Entities.PoolByteRefinement

namespace Aethel.Tests.PoolByteRefinementTests

open Aethel.Core
open Aethel.Entities.Pool
open Aethel.Entities.Pool.Runtime
open Aethel.Entities.Pool.Byte

theorem backing_check_valid (s : Core.State) (b : Backing)
    (h : Backing.check s b = true) : Backing.Valid s b :=
  Backing.check_sound s b h

theorem trace_preserves (b : Backing) (m₀ m₁ : Image Nat) (s₀ s₁ : Core.State)
    (ops : List (Image.Op Nat)) (rs : List (Image.Response Nat))
    (ht : Trace b m₀ ops s₀ rs m₁ s₁) : Represents b m₁ s₁ :=
  Trace.preserves_representation ht

example (s : Core.State) :
    Backing.check s ⟨1, 2, 3, 64, 128, 192, 4, 8⟩ = true := by
  simp [Backing.check, slotLimit]

example (s : Core.State) :
    Backing.check s ⟨1, 1, 3, 64, 128, 192, 4, 8⟩ = false := by
  simp [Backing.check]

end Aethel.Tests.PoolByteRefinementTests
