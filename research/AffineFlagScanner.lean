import Mathlib

namespace PEqualNP.Research.AffineFlagScanner

def buffer (flag color : Bool) : Fin 5 :=
  if flag then (if color then 1 else 3) else 2

def scan (phase overflow flag color : Bool) : Fin 5 → Fin 5 :=
  if !phase then ![0, 2, 2, 2, 2]
  else if overflow then ![0, 0, 2, 2, 4]
  else let b := buffer flag color
       ![0, b, b, if color then b else 4, 4]

theorem scan_ordered : ∀ phase overflow flag color : Bool,
    Monotone (scan phase overflow flag color) := by
  decide +kernel

theorem scan_rank : ∀ phase overflow flag color : Bool,
    (Finset.univ.image (scan phase overflow flag color)).card ≤ 3 := by
  decide +kernel

theorem scan_live_buffer : ∀ flag color : Bool,
    scan true false flag color 1 = buffer flag color ∧
    scan true false flag color 2 = buffer flag color := by
  decide +kernel

theorem scan_two_false_flags : ∀ flag : Bool,
    scan true false flag false (scan true false true false 2) = 4 := by
  decide +kernel

theorem sentinel_rule : ∀ flag color : Bool,
    scan true true flag color 1 = 0 ∧
      scan true true flag color 2 = 2 ∧ scan true true flag color 3 = 2 := by
  decide +kernel

theorem scan_absorbs : ∀ overflow flag color : Bool,
    scan true overflow flag color 0 = 0 ∧ scan true overflow flag color 4 = 4 := by
  decide +kernel

end PEqualNP.Research.AffineFlagScanner

#print axioms PEqualNP.Research.AffineFlagScanner.scan_ordered
#print axioms PEqualNP.Research.AffineFlagScanner.scan_rank
#print axioms PEqualNP.Research.AffineFlagScanner.scan_live_buffer
#print axioms PEqualNP.Research.AffineFlagScanner.scan_two_false_flags
#print axioms PEqualNP.Research.AffineFlagScanner.sentinel_rule
#print axioms PEqualNP.Research.AffineFlagScanner.scan_absorbs
