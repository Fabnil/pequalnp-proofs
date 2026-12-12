import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.SuffixMartingale

def signBit (b : Bool) : ℝ := if b then -1 else 1

def flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)

private theorem flip_flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip]
  · simp [flip, Function.update_of_ne h]

/-- A sign depending on the suffix after a coordinate, multiplied by the
centered independent coordinate sign, is orthogonal to all later terms. -/
theorem suffix_terms_orthogonal {n : ℕ} (σ : Fin n → (Fin n → Bool) → ℝ)
    (suffix : ∀ i x y, (∀ j, i < j → x j = y j) → σ i x = σ i y)
    (i j : Fin n) (order : i < j) :
    (∑ x : Fin n → Bool, (σ i x * signBit (x i)) * (σ j x * signBit (x j))) = 0 := by
  let flipEquiv : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨flip i, flip i, flip_flip i, flip_flip i⟩
  let H : (Fin n → Bool) → ℝ := fun x => (σ i x * signBit (x i)) * (σ j x * signBit (x j))
  change (∑ x, H x) = 0
  have invariant : ∀ x, H (flip i x) = - H x := by
    intro x
    have si : σ i (flip i x) = σ i x := by
      apply suffix
      intro k hk
      exact Function.update_of_ne (ne_of_gt hk) _ _
    have sj : σ j (flip i x) = σ j x := by
      apply suffix
      intro k hk
      exact Function.update_of_ne (ne_of_gt (order.trans hk)) _ _
    have atJ : flip i x j = x j := Function.update_of_ne (ne_of_gt order) _ _
    have atI : flip i x i = !x i := Function.update_self _ _ _
    have flipSign : signBit (!x i) = - signBit (x i) := by
      cases x i <;> simp [signBit]
    simp only [H, si, sj, atJ, atI, flipSign, mul_neg, neg_mul]
  have total : (∑ x, H x) = - ∑ x, H x := by
    calc
      (∑ x, H x) = ∑ x, H (flipEquiv x) := (Equiv.sum_comp flipEquiv H).symm
      _ = ∑ x, - H x := Finset.sum_congr rfl (fun x _ => invariant x)
      _ = - ∑ x, H x := Finset.sum_neg_distrib H
  linarith

end PEqualNP.Research.SuffixMartingale

#print axioms PEqualNP.Research.SuffixMartingale.suffix_terms_orthogonal
