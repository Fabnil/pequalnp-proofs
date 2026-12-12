import Mathlib
import BalancedGuardSupport

open scoped BigOperators

namespace PEqualNP.Research.FiniteSpectrumRowErasure

open BalancedGuardSupport (alternating_sum_zero_of_small_support sign)

variable {Row Test : Type*} [Fintype Row] [DecidableEq Row]

def mask (kept : Finset Row) (i : Row) : ℝ :=
  if i ∈ kept then 1 else 0

/-- A nonzero polynomial evaluation supported only on the full row mask has degree at
least the number of rows. The polynomial need not be multilinear. -/
theorem card_le_totalDegree_of_full_mask (p : MvPolynomial Row ℝ)
    (accept : MvPolynomial.eval (mask Finset.univ) p ≠ 0)
    (reject : ∀ kept, kept ≠ Finset.univ → MvPolynomial.eval (mask kept) p = 0) :
    Fintype.card Row ≤ p.totalDegree := by
  classical
  by_contra! small
  have expand (kept : Finset Row) : MvPolynomial.eval (mask kept) p =
      ∑ e ∈ p.support, MvPolynomial.eval (mask kept) (MvPolynomial.monomial e (p.coeff e)) := by
    rw [← map_sum, ← p.as_sum]
  have zero : ∑ kept : Finset Row, sign kept * MvPolynomial.eval (mask kept) p = 0 := by
    simp_rw [expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e he
    apply alternating_sum_zero_of_small_support e.support
    · calc
        e.support.card = ∑ _ ∈ e.support, 1 := by simp
        _ ≤ ∑ i ∈ e.support, e i :=
          Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
        _ ≤ p.totalDegree := MvPolynomial.le_totalDegree he
        _ < Fintype.card Row := small
    · intro x y agree
      simp only [MvPolynomial.eval_monomial]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp [mask, agree i hi]
  rw [Finset.sum_eq_single Finset.univ] at zero
  · exact (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) accept) zero
  · intro kept _ hkept
    simp [reject kept hkept]
  · simp

omit [Fintype Row] [DecidableEq Row] in
/-- Substitution of a multivariate score into a univariate polynomial. -/
theorem eval₂_totalDegree_le (p : MvPolynomial Row ℝ) (f : Polynomial ℝ) :
    (f.eval₂ MvPolynomial.C p).totalDegree ≤ f.natDegree * p.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  rw [Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
    Polynomial.eval₂_X]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  calc
    _ ≤ (MvPolynomial.C (f.coeff k) : MvPolynomial Row ℝ).totalDegree +
        (p ^ k).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ k * p.totalDegree := by
      simpa using MvPolynomial.totalDegree_pow p k
    _ ≤ f.natDegree * p.totalDegree :=
      Nat.mul_le_mul_right _ (Polynomial.le_natDegree_of_mem_supp k hk)

/-- The degree budget for a sound finite-spectrum conjunction on the cube of row erasures. -/
theorem card_le_sum_spectrum_degree (tests : Finset Test) (score : Test → MvPolynomial Row ℝ)
    (levels : Test → Finset ℝ) (pass : Test → ℝ → Bool) (d : ℕ) (h : Test → ℕ)
    (scoreDegree : ∀ t ∈ tests, (score t).totalDegree ≤ d)
    (levelCount : ∀ t ∈ tests, (levels t).card ≤ h t + 1)
    (levelComplete : ∀ t ∈ tests, ∀ kept,
      MvPolynomial.eval (mask kept) (score t) ∈ levels t)
    (accept : ∀ t ∈ tests, pass t (MvPolynomial.eval (mask Finset.univ) (score t)) = true)
    (reject : ∀ kept, kept ≠ Finset.univ → ∃ t ∈ tests,
      pass t (MvPolynomial.eval (mask kept) (score t)) = false) :
    Fintype.card Row ≤ ∑ t ∈ tests, h t * d := by
  classical
  let flag (t : Test) (v : ℝ) : ℝ := if pass t v then 1 else 0
  let interpolate (t : Test) := Lagrange.interpolate (levels t) id (flag t)
  let indicator (t : Test) := (interpolate t).eval₂ MvPolynomial.C (score t)
  have evaluate (t) (ht : t ∈ tests) (kept) :
      MvPolynomial.eval (mask kept) (indicator t) =
        flag t (MvPolynomial.eval (mask kept) (score t)) := by
    unfold indicator
    rw [Polynomial.hom_eval₂]
    have identity : (MvPolynomial.eval (mask kept)).comp MvPolynomial.C = RingHom.id ℝ := by
      ext a
      simp
    rw [identity, Polynomial.eval₂_id]
    exact Lagrange.eval_interpolate_at_node (flag t)
      (show Set.InjOn (id : ℝ → ℝ) ↑(levels t) from fun _ _ _ _ he => he)
      (levelComplete t ht kept)
  have degree (t) (ht : t ∈ tests) : (indicator t).totalDegree ≤ h t * d := by
    refine (eval₂_totalDegree_le _ _).trans (Nat.mul_le_mul ?_ (scoreDegree t ht))
    apply Polynomial.natDegree_le_iff_degree_le.mpr
    have hdegree := Lagrange.degree_interpolate_le (r := flag t)
      (show Set.InjOn (id : ℝ → ℝ) ↑(levels t) from fun _ _ _ _ he => he)
    have hnumber : (levels t).card - 1 ≤ h t := by
      have := levelCount t ht
      omega
    exact hdegree.trans (WithBot.coe_le_coe.mpr hnumber)
  refine (card_le_totalDegree_of_full_mask (∏ t ∈ tests, indicator t) ?_ ?_).trans ?_
  · rw [map_prod]
    have hfull : ∏ t ∈ tests, MvPolynomial.eval (mask Finset.univ) (indicator t) = 1 := by
      apply Finset.prod_eq_one
      intro t ht
      rw [evaluate t ht]
      simp [flag, accept t ht]
    rw [hfull]
    exact one_ne_zero
  · intro kept hkept
    obtain ⟨t, ht, hfalse⟩ := reject kept hkept
    rw [map_prod]
    apply Finset.prod_eq_zero ht
    rw [evaluate t ht]
    simp [flag, hfalse]
  · exact (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum degree)

/-- A nonzero polynomial witness can use only the rejected score levels. -/
theorem card_le_sum_rejected_degree (tests : Finset Test) (score : Test → MvPolynomial Row ℝ)
    (rejected : Test → Finset ℝ) (d : ℕ)
    (scoreDegree : ∀ t ∈ tests, (score t).totalDegree ≤ d)
    (accept : ∀ t ∈ tests, MvPolynomial.eval (mask Finset.univ) (score t) ∉ rejected t)
    (reject : ∀ kept, kept ≠ Finset.univ → ∃ t ∈ tests,
      MvPolynomial.eval (mask kept) (score t) ∈ rejected t) :
    Fintype.card Row ≤ ∑ t ∈ tests, (rejected t).card * d := by
  classical
  let survivor (t : Test) := ∏ v ∈ rejected t, (score t - MvPolynomial.C v)
  have evaluate (t) (kept) :
      MvPolynomial.eval (mask kept) (survivor t) =
        ∏ v ∈ rejected t, (MvPolynomial.eval (mask kept) (score t) - v) := by
    simp [survivor]
  have degree (t) (ht : t ∈ tests) : (survivor t).totalDegree ≤ (rejected t).card * d := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ rejected t, d := Finset.sum_le_sum fun v _ =>
        (MvPolynomial.totalDegree_sub_C_le _ _).trans (scoreDegree t ht)
      _ = _ := by simp [Nat.mul_comm]
  refine (card_le_totalDegree_of_full_mask (∏ t ∈ tests, survivor t) ?_ ?_).trans ?_
  · rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    rw [evaluate]
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    exact sub_ne_zero.mpr fun he => accept t ht (he.symm ▸ hv)
  · intro kept hkept
    obtain ⟨t, ht, hbad⟩ := reject kept hkept
    rw [map_prod]
    apply Finset.prod_eq_zero ht
    rw [evaluate]
    exact Finset.prod_eq_zero hbad (sub_self _)
  · exact (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum degree)

/-- The cardinality bound for a parity class in the interval of signed heights. -/
theorem signed_spectrum_card_le (levels : Finset ℤ) (defect : ℕ) (parity : ℤ)
    (bounded : ∀ z ∈ levels, -(defect : ℤ) ≤ z ∧ z ≤ defect)
    (sameParity : ∀ z ∈ levels, z % 2 = parity) :
    levels.card ≤ defect + 1 := by
  classical
  refine (Finset.card_le_card_of_injOn
    (t := Finset.range (defect + 1)) (fun z : ℤ => ((z + defect) / 2).toNat) ?_ ?_).trans_eq ?_
  · intro z hz
    have hz' := bounded z hz
    change ((z + (defect : ℤ)) / 2).toNat ∈ Finset.range (defect + 1)
    exact Finset.mem_range.mpr (by omega)
  · intro z hz w hw h
    have hz' := bounded z hz
    have hw' := bounded w hw
    have hparity := (sameParity z hz).trans (sameParity w hw).symm
    change ((z + (defect : ℤ)) / 2).toNat = ((w + (defect : ℤ)) / 2).toNat at h
    omega
  · simp

/-- The corresponding bound after restricting to the positive side of the interval. -/
theorem positive_spectrum_card_le (levels : Finset ℤ) (defect : ℕ) (parity : ℤ)
    (bounded : ∀ z ∈ levels, 1 ≤ z ∧ z ≤ defect)
    (sameParity : ∀ z ∈ levels, z % 2 = parity) :
    levels.card ≤ (defect + 1) / 2 := by
  classical
  refine (Finset.card_le_card_of_injOn
    (t := Finset.range ((defect + 1) / 2)) (fun z : ℤ => ((z - 1) / 2).toNat) ?_ ?_).trans_eq ?_
  · intro z hz
    have hz' := bounded z hz
    change ((z - 1) / 2).toNat ∈ Finset.range ((defect + 1) / 2)
    exact Finset.mem_range.mpr (by omega)
  · intro z hz w hw h
    have hz' := bounded z hz
    have hw' := bounded w hw
    have hparity := (sameParity z hz).trans (sameParity w hw).symm
    change ((z - 1) / 2).toNat = ((w - 1) / 2).toNat at h
    omega
  · simp

#print axioms card_le_totalDegree_of_full_mask
#print axioms card_le_sum_spectrum_degree
#print axioms card_le_sum_rejected_degree
#print axioms signed_spectrum_card_le
#print axioms positive_spectrum_card_le

end PEqualNP.Research.FiniteSpectrumRowErasure
