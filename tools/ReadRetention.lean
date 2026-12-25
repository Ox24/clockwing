/- The independent evaluator checks all annotated decisions and each
   accepted guest in the finite family. This comparison is separate
   from the kernel proof of the general implication in Retention. -/
import Clockwing.Origin
open ClockwingFront ClockwingLower
set_option autoImplicit false

private def bytes (file : String) : IO (List Nat) := do
  return (← IO.FS.readBinFile file).data.toList.map UInt8.toNat

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected data directory")
  let some host := Host.read (← bytes "profiles/local.host") | throw (IO.userError "host")
  let mut checked := 0
  let mut passed := 0
  for line in (← IO.FS.readFile (dir ++ "/cases.tsv")).splitOn "\n" do
    if line == "" then continue
    let [id,admit,code] := line.splitOn "\t" | throw (IO.userError "bad case")
    let some n := id.toNat? | throw (IO.userError "invalid index")
    match Functions.read ((code ++ "\n").toUTF8.data.toList.map UInt8.toNat) with
    | none => unless admit == "0" do throw (IO.userError s!"unexpected refusal {checked}")
    | some image =>
      unless admit == "1" do throw (IO.userError s!"unexpected acceptance {checked}")
      unless owned image && Host.passes host image &&
             ClockwingIR.validLayout image.inputs image.outputs image.states image.code do
        throw (IO.userError s!"file was not admissible {checked}")
      let expected ← bytes s!"{dir}/{n}.wasm"
      unless encode (lower (build image host)) == expected do
        throw (IO.userError s!"different bytes {checked}")
      passed := passed + 1
    checked := checked + 1
  IO.println s!"{checked} cases and {passed} encodings agreed."
