import Aethel.Source.SequentialVerification

namespace Aethel.NativeLinuxX86

structure Segment where
  offset : Nat
  address : Nat
  size : Nat
  executable : Bool

structure Image where
  segments : List Segment
  entry : Nat

private def word (file : ByteArray) (offset width : Nat) : Option Nat := do
  if offset + width > file.size then none else
    return (List.range width).foldl
      (fun result i => result + file[offset + i]!.toNat * 256 ^ i) 0

private def readLoad (file : ByteArray) (header : Nat) : Option Segment := do
  let flags ← word file (header + 4) 4
  let offset ← word file (header + 8) 8
  let address ← word file (header + 16) 8
  let fileSize ← word file (header + 32) 8
  let memSize ← word file (header + 40) 8
  let align ← word file (header + 48) 8
  -- Zig may also emit non-executable, file-backed data. Linux maps the entire
  -- page, so check both file congruence and virtual page separation.
  if (flags != 4 && flags != 5 && flags != 6) || align != 4096 ||
      offset % 4096 != address % 4096 || address < 65536 ||
      fileSize == 0 || fileSize != memSize ||
      offset + fileSize > file.size || address + fileSize ≥ 2 ^ 47 then
    none
  else
    return ⟨offset, address, fileSize, flags == 5⟩

private def endPage (s : Segment) : Nat := (s.address + s.size + 4095) / 4096

/-- Recognize the static ELF profile with immutable code used by the x86
backend. The correspondence theorem assumes Linux loads these file-backed
segments at their stated virtual addresses and begins at the ELF entry. It
models instruction execution after loading, including the exit syscall. -/
def parseFor (expectedMachine : Nat) (file : ByteArray) : Option Image := do
  let ident ← word file 0 8
  let kind ← word file 16 2
  let machine ← word file 18 2
  let version ← word file 20 4
  let entry ← word file 24 8
  let headers ← word file 32 8
  let flags ← word file 48 4
  let headerSize ← word file 52 2
  let headerStride ← word file 54 2
  let count ← word file 56 2
  if ident != 0x00010102464c457f || kind != 2 || machine != expectedMachine || version != 1 ||
      flags != 0 || headerSize != 64 || headerStride != 56 ||
      headers != 64 || count == 0 || count > 64 || headers + count * 56 > file.size then
    return ← none
  let mut segments := []
  let mut phdr := none
  let mut stack := false
  for i in [:count] do
    let atHeader := headers + i * 56
    let tag ← word file atHeader 4
    if tag == 1 then
      let seg ← readLoad file atHeader
      if segments.any (fun old =>
          !(endPage seg ≤ old.address / 4096 || endPage old ≤ seg.address / 4096)) then
        return ← none
      if let some previous := segments.head? then
        if seg.address ≤ previous.address then return ← none
      segments := seg :: segments
    else if tag == 0x6474e551 then
      let stackFlags ← word file (atHeader + 4) 4
      if stack || stackFlags != 6 then return ← none
      stack := true
    else if tag == 6 then
      let headerFlags ← word file (atHeader + 4) 4
      let headerOffset ← word file (atHeader + 8) 8
      let headerAddress ← word file (atHeader + 16) 8
      let headerFileSize ← word file (atHeader + 32) 8
      let headerMemSize ← word file (atHeader + 40) 8
      let headerAlign ← word file (atHeader + 48) 8
      if phdr.isSome || !segments.isEmpty || headerFlags != 4 ||
          headerOffset != headers || headerFileSize != count * 56 ||
          headerMemSize != headerFileSize || headerAlign != 8 then
        return ← none
      phdr := some headerAddress
    else if tag == 0x6474e550 && expectedMachine == 62 then
      -- GNU_EH_FRAME is non-loading metadata. The closed entry never unwinds.
      let metadataFlags ← word file (atHeader + 4) 4
      let offset ← word file (atHeader + 8) 8
      let address ← word file (atHeader + 16) 8
      let size ← word file (atHeader + 32) 8
      let extent ← word file (atHeader + 40) 8
      if metadataFlags != 4 || size != extent || !(segments.any fun seg =>
          !seg.executable && seg.offset ≤ offset && offset + size ≤ seg.offset + seg.size &&
          address = seg.address + (offset - seg.offset)) then return ← none
    else if tag != 0 then
      return ← none
  let ordered := segments.reverse
  let first ← ordered.head?
  if first.offset != 0 || first.size < headers + count * 56 || !stack then
    return ← none
  if let some address := phdr then
    if address != first.address + headers then return ← none
  return ⟨ordered, entry⟩

def parse (file : ByteArray) : Option Image := parseFor 62 file

/-- Fetch only bytes inside the file-backed extent of a read/execute segment. -/
def Image.fetch (image : Image) (file : ByteArray) (pc width : Nat) :
    Option (List UInt8) := do
  let seg ← image.segments.find? fun s =>
    s.executable && s.address ≤ pc && pc + width ≤ s.address + s.size
  (List.range width).mapM fun i => file[seg.offset + (pc - seg.address) + i]?

structure Registers where
  pc : Nat
  rax : Nat
  rdi : Nat

/-- The immediate of a 32-bit register write is interpreted as an unsigned
32-bit value. The effective 64-bit register is the zero-extended value. -/
private def immediate (a b c d : UInt8) : Nat :=
  a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat

/-- Restricted x86-64 execution steps. The only syscall modeled is successful
Linux x86-64 process exit. Data memory is untouched by each rule. -/
inductive Step (image : Image) (file : ByteArray) :
    Registers → (Registers ⊕ UInt8) → Prop
  | movEax {regs : Registers} {a b c d : UInt8}
      (fetch : image.fetch file regs.pc 5 = some [0xb8, a, b, c, d]) :
      Step image file regs (.inl { regs with pc := regs.pc + 5, rax := immediate a b c d })
  | movEdi {regs : Registers} {a b c d : UInt8}
      (fetch : image.fetch file regs.pc 5 = some [0xbf, a, b, c, d]) :
      Step image file regs (.inl { regs with pc := regs.pc + 5, rdi := immediate a b c d })
  | xorEdi {regs : Registers}
      (fetch : image.fetch file regs.pc 2 = some [0x31, 0xff]) :
      Step image file regs (.inl { regs with pc := regs.pc + 2, rdi := 0 })
  | exit {regs : Registers}
      (fetch : image.fetch file regs.pc 2 = some [0x0f, 0x05])
      (number : regs.rax = 60) :
      Step image file regs (.inr (UInt8.ofNat regs.rdi))

inductive Runs (image : Image) (file : ByteArray) : Registers → UInt8 → Prop
  | exit {regs : Registers} {status : UInt8}
      (step : Step image file regs (.inr status)) : Runs image file regs status
  | next {regs next : Registers} {status : UInt8}
      (step : Step image file regs (.inl next))
      (rest : Runs image file next status) : Runs image file regs status

def checkImage (image : Image) (file : ByteArray) (status : UInt8) : Bool :=
  image.fetch file image.entry 5 == some [0xb8, 60, 0, 0, 0] &&
    ((image.fetch file (image.entry + 5) 5 == some [0xbf, status, 0, 0, 0] &&
      image.fetch file (image.entry + 5 + 5) 2 == some [0x0f, 0x05]) ||
     (status == 0 && image.fetch file (image.entry + 5) 2 == some [0x31, 0xff] &&
      image.fetch file (image.entry + 5 + 2) 2 == some [0x0f, 0x05]))

theorem checkImage_sound {image : Image} {file : ByteArray} {status : UInt8}
    (checked : checkImage image file status = true) (rax rdi : Nat) :
    Runs image file ⟨image.entry, rax, rdi⟩ status := by
  simp only [checkImage, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at checked
  obtain ⟨number, body | ⟨⟨zero, body⟩, stop⟩⟩ := checked
  · obtain ⟨body, stop⟩ := body
    refine .next (Step.movEax number) (.next (Step.movEdi body) (.exit ?_))
    have stopped := @Step.exit image file ⟨image.entry + 5 + 5, 60, status.toNat⟩ stop rfl
    simpa [immediate] using stopped
  · subst status
    have stopped := @Step.exit image file ⟨image.entry + 5 + 2, 60, 0⟩ stop rfl
    exact .next (Step.movEax number) (.next (Step.xorEdi body) (.exit stopped))

structure Accepted (source candidate : String) (file : ByteArray) where
  record : SourceVerification.Verified source
  status : UInt8
  image : Image
  admission : checkReferenceSource source (some candidate) = .ok (.record record)
  observation : SourceVerification.execute record = some status
  loaded : parse file = some image
  checked : checkImage image file status = true

def checkNative (source candidate : String) (file : ByteArray) :
    Except String (Accepted source candidate file) := do
  match admission : checkReferenceSource source (some candidate) with
  | .error error => throw s!"source MIR admission failed: {repr error}"
  | .ok (.record record) =>
    match observation : SourceVerification.execute record with
    | none => throw "record did not return a byte"
    | some status =>
      match loaded : parse file with
      | none => throw "unsupported ELF image"
      | some image =>
        if checked : checkImage image file status = true then
          return ⟨record, status, image, admission, observation, loaded, checked⟩
        else
          throw "unsupported native instructions or exit status differs from checked source"
  | .ok _ => throw "native correspondence requires byte-record MIR"

theorem Accepted.correspondence {source candidate : String} {file : ByteArray}
    (accepted : Accepted source candidate file) :
    (∀ rax rdi, Runs accepted.image file ⟨accepted.image.entry, rax, rdi⟩ accepted.status) ∧
    ∃ steps final, (ReferenceSource.record accepted.record).MachineExecution none
      (toString accepted.status) steps final ∧ ReferenceMachineRun steps final := by
  refine ⟨checkImage_sound accepted.checked, ?_⟩
  obtain ⟨value, steps, final, observed, executed, safe⟩ :=
    SequentialGate.sequential_source_execution accepted.admission (modelText := none) (by trivial)
  have valueEq : value = toString accepted.status := by
    have result : (ReferenceSource.record accepted.record).observe none =
        .ok (toString accepted.status) := by
      simp only [ReferenceSource.observe, accepted.observation]
      rfl
    exact Except.ok.inj (observed.symm.trans result)
  exact ⟨steps, final, valueEq ▸ executed, safe⟩

end Aethel.NativeLinuxX86
