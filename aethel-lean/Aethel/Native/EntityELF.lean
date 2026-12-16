import Aethel.Native.TraceX86
import Aethel.Source.EntityMIR

namespace Aethel.NativeLinuxX86

open Aethel.EntityMIR

def parseEntityELF (file : ByteArray) : Except String Image := do
  if file.size < 64 then throw "ELF too small"
  if file[0]! != 0x7f || file[1]! != 0x45 || file[2]! != 0x4c || file[3]! != 0x46 then throw "bad ELF magic"
  if file[4]! != 2 || file[5]! != 1 then throw "not ELF64 LE"
  let word (off width : Nat) : Except String Nat :=
    if off + width ≤ file.size then
      pure ((List.range width).foldl (fun acc i => acc + (file[off + i]!.toNat <<< (8 * i))) 0)
    else throw "ELF truncated"
  let machine ← word 18 2
  if machine != 62 then throw s!"unexpected e_machine {machine}"
  let entry ← word 24 8
  let phoff ← word 32 8
  let phentsize ← word 54 2
  let phnum ← word 56 2
  if phentsize != 56 || phnum == 0 || phoff + phnum * 56 > file.size then throw "bad program header table"
  let mut segments : List Segment := []
  for idx in List.range phnum do
    let atHeader := phoff + idx * 56
    let tag ← word atHeader 4
    if tag == 1 then
      let flags ← word (atHeader + 4) 4
      let offset ← word (atHeader + 8) 8
      let vaddr ← word (atHeader + 16) 8
      let filesz ← word (atHeader + 32) 8
      let memsz ← word (atHeader + 40) 8
      if offset + filesz > file.size || memsz < filesz then throw "bad PT_LOAD segment"
      let exec := (flags &&& 1) != 0
      segments := ⟨offset, vaddr, filesz, exec⟩ :: segments
  let ordered := segments.reverse
  if !(ordered.any fun s => s.executable && s.address ≤ entry && entry < s.address + s.size) then
    let info := ordered.map fun s => s!"({s.address},{s.size},{s.executable})"
    throw s!"entry {entry} not in executable PT_LOAD segment {info}"
  return ⟨ordered, entry⟩

structure EntityELF (source candidate : String) (file : ByteArray) where
  snap : EntityMIR.Snapshot
  ops : List EntityMIR.Node
  image : Image
  parsed : (Lean.Json.parse source >>= Lean.fromJson? (α := EntityMIR.Snapshot)) = .ok snap
  elaborated : EntityMIR.elaborate snap = .ok ops
  validated : EntityMIR.validate snap candidate ops = true
  loaded : parseEntityELF file = .ok image

def checkEntityELF (source candidate : String) (file : ByteArray) :
    Except String (EntityELF source candidate file) := do
  match parsed : Lean.Json.parse source >>= Lean.fromJson? (α := EntityMIR.Snapshot) with
  | .error e => throw s!"invalid entity package snapshot: {e}"
  | .ok snap =>
    match elaborated : EntityMIR.elaborate snap with
    | .error e => throw s!"entity source rejected: {e}"
    | .ok ops =>
      if validated : EntityMIR.validate snap candidate ops = true then
        match loaded : parseEntityELF file with
        | .error e => throw s!"unsupported ELF image: {e}"
        | .ok image =>
          return ⟨snap, ops, image, parsed, elaborated, validated, loaded⟩
      else
        throw "entity MIR does not match package and typed operations"

theorem EntityELF.correspondence {source candidate : String} {file : ByteArray}
    (accepted : EntityELF source candidate file) :
    EntityMIR.elaborate accepted.snap = .ok accepted.ops ∧
    candidate = EntityMIR.encode accepted.snap accepted.ops ∧
    parseEntityELF file = .ok accepted.image := by
  refine ⟨accepted.elaborated, ?_, accepted.loaded⟩
  exact (EntityMIR.validate_iff accepted.snap candidate accepted.ops).mp accepted.validated

end Aethel.NativeLinuxX86
