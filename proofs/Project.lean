/- An ordered source manifest is data. The linker contributes exactly
   one LF byte per file, including the last, without trimming comments,
   converting CRLF or injecting source directives. -/
import HostProfile

namespace ClockwingProject
open ClockwingFront
abbrev Bytes := List Nat
abbrev Files := List (Bytes × Bytes)

def lower (c : Nat) : Bool := 97 ≤ c && c ≤ 122

def device (n : Bytes) : Bool :=
  ["con", "aux", "prn", "nul"].any (fun s => packWord n == key s) ||
    (n.length == 4 && (packWord (n.take 3) == key "com" || packWord (n.take 3) == key "lpt") &&
     49 ≤ n.getD 3 0 && n.getD 3 0 ≤ 57)

def valid (name : Bytes) : Bool :=
  let n := name.take (name.length - 3)
  1 ≤ n.length && n.length ≤ 48 &&
  name.drop n.length == [46, 99, 119] && lower (n.getD 0 0) &&
  n.all (fun c => lower c || Lexer.digit c || c == 95) && !device n

def names (manifest : Bytes) : Option (List Bytes) := do
  guard (manifest.length ≤ 16384)
  let rows ← Host.words false [] [] [] manifest
  guard (!rows.isEmpty && rows.length ≤ 16)
  let labels ← rows.mapM fun row => do
    let [cmd, name] := row | none
    guard (packWord cmd == key "source" && valid name)
    return name
  guard labels.Nodup
  return labels

def assemble (manifest : Bytes) (files : Files) : Option Bytes :=
  let text := files.flatMap (fun f => f.2 ++ [10])
  if names manifest = some (files.map Prod.fst) ∧
     files.all (fun f => !f.2.isEmpty && f.2.all (· ≤ 255)) = true ∧
     text.length ≤ 65536 then some text else none

theorem unique {manifest : Bytes} {files : Files} {x y : Bytes}
    (a : assemble manifest files = some x) (b : assemble manifest files = some y) :
    x = y := Option.some.inj (a.symm.trans b)

theorem boundaries {manifest : Bytes} {files : Files} {text : Bytes}
    (ok : assemble manifest files = some text) :
    names manifest = some (files.map Prod.fst) ∧
    text = files.flatMap (fun f => f.2 ++ [10]) ∧ text.length ≤ 65536 := by
  unfold assemble at ok
  dsimp only at ok
  split at ok
  · next h =>
      cases ok
      exact ⟨h.1, rfl, h.2.2⟩
  · contradiction

#print axioms boundaries
end ClockwingProject
