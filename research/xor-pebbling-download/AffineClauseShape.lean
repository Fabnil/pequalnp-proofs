import Mathlib

namespace AffineClauseShape

/-- The image of two affine Boolean functions is closed under ternary XOR.
An affine image satisfying a binary clause either forces a literal or
forces the two literals to have opposite truth values. -/
theorem clause_shape {P : Type*} (f g : P → Bool)
    (hClosed : ∀ x y z : P, ∃ w : P,
      f w = ((f x ^^ f y) ^^ f z) ∧ g w = ((g x ^^ g y) ^^ g z))
    (hClause : ∀ p : P, f p = true ∨ g p = true) :
    (∀ p, f p = true) ∨ (∀ p, g p = true) ∨ ∀ p, f p ≠ g p := by
  classical
  by_cases hf : ∀ p, f p = true
  · exact Or.inl hf
  by_cases hg : ∀ p, g p = true
  · exact Or.inr (Or.inl hg)
  push Not at hf hg
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  have fx : f x = false := by cases h : f x <;> simp_all
  have gy : g y = false := by cases h : g y <;> simp_all
  have gx : g x = true := (hClause x).resolve_left hx
  have fy : f y = true := (hClause y).resolve_right hy
  refine Or.inr (Or.inr (fun z hEq => ?_))
  have fz : f z = true := by
    rcases hClause z with hz | hz
    · exact hz
    · exact hEq.trans hz
  have gz : g z = true := hEq.symm.trans fz
  obtain ⟨w, hwf, hwg⟩ := hClosed x y z
  have fw : f w = false := by simpa [fx, fy, fz] using hwf
  have gw : g w = false := by simpa [gx, gy, gz] using hwg
  simpa [fw, gw] using hClause w

end AffineClauseShape

#print axioms AffineClauseShape.clause_shape
