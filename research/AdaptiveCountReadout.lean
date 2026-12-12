import Mathlib

namespace PEqualNP.Research.AdaptiveCountReadout

open MvPolynomial

variable {σ : Type*}

/-- Lagrange basis polynomial for a possible count, composed with the
polynomial giving the queried count. -/
noncomputable def countIndicator (allowed : Finset ℚ) (answer : ℚ) (count : MvPolynomial σ ℚ) :
    MvPolynomial σ ℚ :=
  ∏ c ∈ allowed.erase answer, C (answer - c)⁻¹ * (count - C c)

theorem eval_countIndicator (allowed : Finset ℚ) (answer : ℚ) (count : MvPolynomial σ ℚ)
    (x : σ → ℚ) (valid : eval x count ∈ allowed) :
    eval x (countIndicator allowed answer count) = if eval x count = answer then 1 else 0 := by
  simp only [countIndicator, map_prod, map_mul, map_sub, eval_C]
  split_ifs with equal
  · apply Finset.prod_eq_one
    intro c hc
    rw [equal]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (Finset.mem_erase.mp hc).1.symm)
  · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨equal, valid⟩)
    simp

theorem degree_countIndicator (allowed : Finset ℚ) (answer : ℚ) (count : MvPolynomial σ ℚ)
    (member : answer ∈ allowed) :
    (countIndicator allowed answer count).totalDegree ≤ (allowed.card - 1) * count.totalDegree := by
  have factor (c : ℚ) : (C (answer - c)⁻¹ * (count - C c)).totalDegree ≤ count.totalDegree := by
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add, sub_eq_add_neg, ← map_neg]
    exact (totalDegree_add ..).trans (by simp)
  have sumBound :
      (∑ c ∈ allowed.erase answer, (C (answer - c)⁻¹ * (count - C c)).totalDegree) ≤
        ∑ _c ∈ allowed.erase answer, count.totalDegree := by
    apply Finset.sum_le_sum
    intro c _
    exact factor c
  calc
    _ ≤ ∑ c ∈ allowed.erase answer, (C (answer - c)⁻¹ * (count - C c)).totalDegree :=
      totalDegree_finsetProd ..
    _ ≤ ∑ _c ∈ allowed.erase answer, count.totalDegree := sumBound
    _ = _ := by simp [Finset.card_erase_of_mem member]

/-- A finite adaptive transcript tree, with a selector polynomial at each
possible outcome. The selector guarantee may fail off the reached path. -/
inductive Readout (σ X : Type*) where
  | leaf (answer : Bool)
  | test (arity : ℕ) (answer : X → Fin arity) (indicator : Fin arity → MvPolynomial σ ℚ)
      (next : Fin arity → Readout σ X)

namespace Readout

variable {X : Type*}

def evaluate (x : X) : Readout σ X → Bool
  | leaf b => b
  | test _ answer _ next => evaluate x (next (answer x))

def pathValid (x : X) (assignment : σ → ℚ) : Readout σ X → Prop
  | leaf _ => True
  | test _ answer indicator next =>
      (∀ i, eval assignment (indicator i) = if i = answer x then 1 else 0) ∧
      pathValid x assignment (next (answer x))

noncomputable def acceptancePolynomial : Readout σ X → MvPolynomial σ ℚ
  | leaf b => if b then 1 else 0
  | test _ _ indicator next => ∑ i, indicator i * acceptancePolynomial (next i)

def budget : Readout σ X → ℕ
  | leaf _ => 0
  | test _ _ indicator next => Finset.univ.sup fun i => (indicator i).totalDegree + budget (next i)

/-- Only the selectors on the genuine path need be valid. -/
theorem eval_acceptancePolynomial (x : X) (assignment : σ → ℚ) (tree : Readout σ X)
    (valid : tree.pathValid x assignment) :
    eval assignment tree.acceptancePolynomial = if tree.evaluate x then 1 else 0 := by
  induction tree with
  | leaf b => cases b <;> simp [acceptancePolynomial, evaluate]
  | test arity answer indicator next ih =>
    obtain ⟨selection, subvalid⟩ := valid
    simp only [acceptancePolynomial, map_sum, map_mul, selection, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, evaluate]
    exact ih (answer x) subvalid

/-- A maximum path budget bounds the total degree of the acceptance polynomial. -/
theorem degree_acceptancePolynomial (tree : Readout σ X) :
    tree.acceptancePolynomial.totalDegree ≤ tree.budget := by
  induction tree with
  | leaf b => cases b <;> simp [acceptancePolynomial, budget]
  | test arity _ indicator next ih =>
    change (∑ i, indicator i * (next i).acceptancePolynomial).totalDegree ≤
      Finset.univ.sup (fun i : Fin arity => (indicator i).totalDegree + (next i).budget)
    apply totalDegree_finsetSum_le
    intro i hi
    exact (totalDegree_mul ..).trans
      ((Nat.add_le_add_left (ih i) _).trans
        (Finset.le_sup (f := fun j : Fin arity => (indicator j).totalDegree + (next j).budget) hi))

end Readout

end PEqualNP.Research.AdaptiveCountReadout

#print axioms PEqualNP.Research.AdaptiveCountReadout.eval_countIndicator
#print axioms PEqualNP.Research.AdaptiveCountReadout.degree_countIndicator
#print axioms PEqualNP.Research.AdaptiveCountReadout.Readout.eval_acceptancePolynomial
#print axioms PEqualNP.Research.AdaptiveCountReadout.Readout.degree_acceptancePolynomial
