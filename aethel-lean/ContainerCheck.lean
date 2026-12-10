import Aethel.Source.SourceContainerTrace

def main (args : List String) : IO UInt32 := do
  if let ["--preflight", path] := args then
    try
      match Aethel.ContainerTrace.elaborateContainer (← IO.FS.readFile path) with
      | .error msg => IO.eprintln msg; return 1
      | .ok program =>
        if program.operations.length ≤ 1024 then return 0
        IO.eprintln "native container verification supports at most 1024 operations"
        return 1
    catch err =>
      IO.eprintln (toString err)
      return 1
  let (check, program, artifact) ← match args with
    | [program, artifact] => pure (Aethel.ContainerTrace.checkText, program, artifact)
    | ["--source", program, artifact] =>
      pure (Aethel.ContainerTrace.checkNativeStorageText, program, artifact)
    | _ =>
      IO.eprintln "usage: aethel-container-check [--source] <program> <artifact>"
      return 2
  try
    match check (← IO.FS.readFile program) (← IO.FS.readFile artifact) with
    | .ok _ => IO.println "container trace admitted"; return 0
    | .error msg => IO.eprintln msg; return 1
  catch err =>
    IO.eprintln (toString err)
    return 1
