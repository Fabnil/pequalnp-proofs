import PEqualNP.Library.LRAT.Link2

open PEqualNP.Library.LRAT.Link

def main (args : List String) : IO UInt32 := do
  let [destination] := args | return 2
  let rows := (List.range 4).flatMap fun r => (List.range 6).map fun c => 2 ^ r + 2 ^ (4 + c)
  let bits (r : Nat) := (276398 : Nat).testBit (6 * Nat.log2 (r % 16) + Nat.log2 (r / 16))
  let clauses := enc2 10 11 bits rows
  let highest := clauses.foldl (fun n clause => clause.foldl (fun m literal => max m (literal / 2)) n) 0
  let header := s!"p cnf {highest} {clauses.length}\n"
  let dimacs := clauses.map fun clause =>
    String.intercalate " " (clause.map fun v => (if v % 2 = 0 then "" else "-") ++ toString (v / 2)) ++ " 0\n"
  IO.FS.writeFile destination (header ++ String.join dimacs)
  return 0
