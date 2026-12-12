import Mathlib

namespace PEqualNP.Research.DynamicCubicRank

def prefixAgree {n : ℕ} (x y : Fin n → Bool) (before : Fin n) : Prop :=
  ∀ k < before, x k = y k

def lexLess {n : ℕ} (x y : Fin n → Bool) : Prop :=
  ∃ i, prefixAgree x y i ∧ x i = false ∧ y i = true

/-- Truthful oracle replies are the largest feasible replies, even though negative
answers carry no certificate. The two hypotheses express feasibility of the positive
reply at any position after the truthful prefix. -/
theorem lexicographic_truthful {n : ℕ} (feasible : (Fin n → Bool) → Prop)
    (truth best : Fin n → Bool) (hbest : feasible best)
    (maximal : ∀ x, feasible x → ¬ lexLess best x)
    (sound : ∀ i x, feasible x → prefixAgree x truth i → x i = true → truth i = true)
    (extend : ∀ i, truth i = true → ∃ x, feasible x ∧ prefixAgree x truth i ∧ x i = true) :
    best = truth := by
  classical
  by_contra unequal
  let wrong := Finset.univ.filter fun i => best i ≠ truth i
  have wrong_nonempty : wrong.Nonempty := by
    by_contra! hempty
    apply unequal
    funext i
    by_contra hi
    have hi' : i ∈ wrong := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    simp [hempty] at hi'
  let i := wrong.min' wrong_nonempty
  have hi : i ∈ wrong := Finset.min'_mem _ _
  have firstMismatch : best i ≠ truth i := (Finset.mem_filter.mp hi).2
  have agreement : prefixAgree best truth i := by
    intro j hj
    by_contra hdiff
    have hmin : i ≤ j := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdiff⟩)
    exact (not_lt_of_ge hmin) hj
  cases hv : best i with
  | false =>
    have ht : truth i = true := by cases h : truth i <;> simp_all
    obtain ⟨x, hx, hprefix, hx_i⟩ := extend i ht
    have hl : lexLess best x := ⟨i, fun j hj => (agreement j hj).trans (hprefix j hj).symm, hv, hx_i⟩
    exact maximal x hx hl
  | true =>
    exact firstMismatch (hv.trans (sound i best hbest agreement hv).symm)

theorem existence_of_retained_block {ι : Type*} (rank : ι → ℕ) (ok : ι → Prop)
    [DecidablePred ok]
    (block : ∀ i, rank i = if ok i then 2 else 1) :
    (∃ i, 2 ≤ rank i) ↔ ∃ i, ok i := by
  classical
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    by_contra fail
    simp [block i, fail] at hi
  · rintro ⟨i, hi⟩
    exact ⟨i, by simp [block i, hi]⟩

end PEqualNP.Research.DynamicCubicRank

#print axioms PEqualNP.Research.DynamicCubicRank.lexicographic_truthful
#print axioms PEqualNP.Research.DynamicCubicRank.existence_of_retained_block
