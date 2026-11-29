import PEqualNP.Library.LRAT.PromiseN

open PEqualNP.Library.LRAT

def main (args : List String) : IO UInt32 := do
  let [destination] := args | return 2
  let clauses := LinkN.enc2 5 7 (fun r => (197438 : Nat).testBit r) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24]
  let maximum := clauses.foldl (fun bound clause =>
    clause.foldl (fun best value => max best (value / 2)) bound) 0
  let header := s!"p cnf {maximum} {clauses.length}\n"
  let lines := clauses.map fun clause =>
    String.intercalate " " (clause.map fun v =>
      (if v % 2 = 0 then "" else "-") ++ toString (v / 2)) ++ " 0\n"
  IO.FS.writeFile destination (header ++ String.join lines)
  return 0
