import Mathlib

namespace LeafReachSelector

def choose {V : Type*} (neg : V → V) (base possible forced : V → Bool) (v : V) : Bool :=
  if possible v then
    if possible (neg v) then forced v else true
  else if possible (neg v) then false else base v

/-- When two possible polarities have opposite actual forced values,
the three-way choice preserves all signed implications. -/
theorem choose_respects {V : Type*} (neg : V → V) (inv : Function.Involutive neg)
    (edge : V → V → Prop) (skew : ∀ u v, edge u v → edge (neg v) (neg u))
    (base possible forced : V → Bool)
    (baseNeg : ∀ v, base (neg v) = !(base v))
    (baseEdge : ∀ u v, edge u v → base u = true → base v = true)
    (possibleEdge : ∀ u v, edge u v → possible u = true → possible v = true)
    (forcedEdge : ∀ u v, edge u v → forced u = true → forced v = true)
    (forcedPossible : ∀ v, forced v = true → possible v = true)
    (both : ∀ v, possible v = true → possible (neg v) = true → forced (neg v) = !(forced v)) :
    (∀ v, choose neg base possible forced (neg v) = !(choose neg base possible forced v)) ∧
    (∀ u v, edge u v → choose neg base possible forced u = true →
      choose neg base possible forced v = true) := by
  constructor
  · intro v
    by_cases pos : possible v = true <;> by_cases opp : possible (neg v) = true
    · simp [choose, inv v, pos, opp, both v pos opp]
    · simp [choose, inv v, pos, opp]
    · simp [choose, inv v, pos, opp]
    · simp [choose, inv v, pos, opp, baseNeg v]
  · intro u v e htrue
    have back := possibleEdge (neg v) (neg u) (skew u v e)
    by_cases pos : possible u = true
    · by_cases opp : possible (neg u) = true
      · have h : forced u = true := by simpa [choose, pos, opp] using htrue
        have fv := forcedEdge u v e h
        simp [choose, forcedPossible v fv, fv]
      · have vpos := possibleEdge u v e pos
        have vopp : possible (neg v) ≠ true := fun h => opp (back h)
        simp [choose, vpos, vopp]
    · have opp : possible (neg u) ≠ true := by
        intro h
        simp [choose, pos, h] at htrue
      have bu : base u = true := by simpa [choose, pos, opp] using htrue
      have vopp : possible (neg v) ≠ true := fun h => opp (back h)
      simp [choose, vopp, baseEdge u v e bu]

end LeafReachSelector

#print axioms LeafReachSelector.choose_respects
