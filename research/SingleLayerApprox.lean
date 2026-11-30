import CriticalScoreCompiler
import CriticalParityBoundary

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb cmp_counter cnt)

variable {n r g : ℕ}
variable {f : (Fin n → Bool) → Bool}

/-- On the designated layer, force disagreement with parity. Keep every other value. -/
def eraseParityLayer (f : (Fin n → Bool) → Bool) (k : Fin (n+1)) (X : Fin n → Bool) : Bool :=
  if hammingWeight X = k.val then !(decide (k.val % 2 = 0)) else f X

theorem eraseParityLayer_ne_iff (f : (Fin n → Bool) → Bool) (k : Fin (n+1)) (X : Fin n → Bool) :
    eraseParityLayer f k X ≠ f X ↔ hammingWeight X = k.val ∧ OnParity f X := by
  by_cases atLayer : hammingWeight X = k.val
  · rw [eraseParityLayer,ite_eq_left atLayer,and_iff_right atLayer,OnParity,atLayer]
    cases f X <;> cases decide (k.val % 2 = 0) <;> decide
  · simp [eraseParityLayer,atLayer]

theorem eraseParityLayer_offParity (f : (Fin n → Bool) → Bool) (k : Fin (n+1))
    {X : Fin n → Bool} (atLayer : hammingWeight X = k.val) : ¬ OnParity (eraseParityLayer f k) X := by
  rw [OnParity,eraseParityLayer,ite_eq_left atLayer,atLayer]
  cases decide (k.val % 2 = 0) <;> decide

/-- Every input is changed by exactly one sampled layer if it agrees with parity. -/
theorem eraseParityLayer_error_card (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) :
    (Finset.univ.filter (fun k : Fin (n+1) => eraseParityLayer f k X ≠ f X)).card =
      if OnParity f X then 1 else 0 := by
  let errors : Finset (Fin (n+1)) := Finset.univ.filter fun k => eraseParityLayer f k X ≠ f X
  have range : hammingWeight X ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
  let weight : Fin (n+1) := ⟨hammingWeight X, Nat.lt_succ_of_le range⟩
  change errors.card = _
  by_cases parity : OnParity f X
  · have singleton : errors = {weight} := by
      ext k
      simp only [errors,Finset.mem_filter,Finset.mem_univ,true_and,eraseParityLayer_ne_iff,parity,
        and_true,Finset.mem_singleton]
      change weight.val = k.val ↔ k = weight
      exact ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩
    simp [singleton,parity]
  · have empty : errors = ∅ := by
      ext k
      simp [errors,eraseParityLayer_ne_iff,parity]
    simp [empty,parity]

theorem eraseParityLayer_cut (positive : 0 < n) (f : (Fin n → Bool) → Bool) (k : Fin (n+1)) :
    CriticalCut (eraseParityLayer f k) (weightBoundaryCut (min k.val (n-1))) := by
  by_cases below : k.val < n
  · rw [min_eq_left (show k.val ≤ n-1 by omega)]
    apply criticalCut_of_excluded_boundary below
    intro X Y _ left _ parityX _
    exact eraseParityLayer_offParity f k left parityX
  · have last : k.val = n := by have := k.isLt; omega
    rw [min_eq_right (show n-1 ≤ k.val by omega)]
    apply criticalCut_of_excluded_boundary (by omega)
    intro X Y _ _ right _ parityY
    exact eraseParityLayer_offParity f k (by omega) parityY

private theorem cb_weight_eq (k : Fin (n+1)) :
    Cb (Fin n) ((n+1)*((n+1)*6)) (fun X => decide (hammingWeight X = k.val)) := by
  apply Cb.congr (Cb.comp (cmp_counter n n) (Cb.var (Fin.last n,k)))
  intro X
  have weight : cnt X n = hammingWeight X := by
    unfold cnt hammingWeight
    congr 1
    ext i
    simp
  change decide (cnt X n = k.val) = _
  rw [weight]

def eraseParityLayerCircuitBudget (n g : ℕ) : ℕ := g+(n+1)*((n+1)*6)+2

theorem cb_eraseParityLayer (source : Cb (Fin n) g f) (k : Fin (n+1)) :
    Cb (Fin n) (eraseParityLayerCircuitBudget n g) (eraseParityLayer f k) := by
  have test := cb_weight_eq k
  cases value : (!(decide (k.val % 2 = 0)))
  · apply Cb.congr ((test.not.and source).mono (by unfold eraseParityLayerCircuitBudget; omega))
    intro X
    by_cases atLayer : hammingWeight X = k.val <;> simp [eraseParityLayer,atLayer,value]
  · apply Cb.congr ((test.or source).mono (by unfold eraseParityLayerCircuitBudget; omega))
    intro X
    by_cases atLayer : hammingWeight X = k.val <;> simp [eraseParityLayer,atLayer,value]

def singleLayerApproxGateBudget (n g : ℕ) : ℕ :=
  criticalScorePolynomialBound n (eraseParityLayerCircuitBudget n g) (hammingWeightThresholdBudget n+1)

/-- Each sampled layer gives a polynomial-size circuit using at most `r` NOT gates. -/
theorem negation_compiles_eraseParityLayer (shape : n+1 = 2*2^r)
    (source : Cb (Fin n) g f) (k : Fin (n+1)) :
    NegationComputes (singleLayerApproxGateBudget n g) r (eraseParityLayer f k) := by
  have positive : 0 < n := by
    have count : 0 < (2 : ℕ)^r := pow_pos (by decide) _
    omega
  obtain ⟨C,fit,nots,correct⟩ := negation_compiles_of_criticalCut_width_one shape le_rfl
    (eraseParityLayer_cut positive f k) (cb_eraseParityLayer source k)
    (cb_weightBoundaryCut n (min k.val (n-1)))
  have budget : criticalScoreNegationBudget n (2^r) (eraseParityLayerCircuitBudget n g)
      (hammingWeightThresholdBudget n+1) ≤ singleLayerApproxGateBudget n g :=
    criticalScoreNegationBudget_le_polynomial shape
  exact ⟨C,⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.trans budget⟩,nots,correct⟩

end PEqualNP.ResolutionCover.SliceComparator
