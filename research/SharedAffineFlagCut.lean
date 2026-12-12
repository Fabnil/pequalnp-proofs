import Mathlib

namespace PEqualNP.Research.SharedAffineFlagCut

/-- Code 0 is the absorbing forbidden point. Codes 1 through 5 are the scanner. -/
def route (x : Fin 6) : Fin 6 :=
  if x = 0 then 0 else if x = 5 then 5 else 3

def finish (x : Fin 6) : Fin 6 :=
  if x ≤ 1 then 0 else 3

theorem routing_order :
    Monotone route ∧ Monotone finish := by
  decide

theorem routing_stabilizes (x : Fin 6) :
    route (route x) = route x ∧ finish (finish x) = finish x := by
  revert x
  decide

/-- The ordinary trajectory always returns to the start. If the trial fails,
the probe instead reaches the state that stays forbidden in every later block. -/
theorem block_fate (accepted : Bool) (forward reflected : Fin 6 → Fin 6)
    (hf : forward 3 = if accepted then 1 else 5)
    (hr : reflected 3 = if accepted then 5 else 1)
    (htop : reflected 5 = 5) :
    finish (reflected (route (forward 3))) = 3 ∧
      (accepted = true → forward 3 = 1) ∧
      (accepted = false → finish (reflected (route 1)) = 0) := by
  cases accepted
  · simp [hf, hr, htop, route, finish]
  · simp [hf, hr, route, finish]

#print axioms routing_order
#print axioms routing_stabilizes
#print axioms block_fate

end PEqualNP.Research.SharedAffineFlagCut
