import EndpointScoreTransfer

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {n : ℕ} {I : Type*} [Fintype I]

noncomputable def endpointError (f : (Fin n → Bool) → Bool)
    (F : I → (Fin n → Bool) → Bool) (mass : I → ℝ) (X : Fin n → Bool) : ℝ :=
  ∑ i, if F i X = f X then 0 else mass i

theorem expectedVoteRankSpan_le_budgets {a : ℕ}
    (f : (Fin n → Bool) → Bool) (F : I → (Fin n → Bool) → Bool)
    (R : I → (Fin n → Bool) → ℕ) (nots : I → ℕ)
    (bounded : ∀ i X, R i X < 2^(nots i))
    (guards : ∀ i k, MonotoneComputes a (rankGuard (R i) (F i) k))
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1)
    {lo hi : Fin n → Bool} (order : lo ≤ hi) (loTrue : f lo = true) (hiFalse : f hi = false) :
    expectedVoteRankSpan F R mass lo hi ≤
      (∑ i, mass i*((2^(nots i)-1 : ℕ) : ℝ))-1+
        endpointError f F mass lo+endpointError f F mass hi := by
  have levelOrder (i : I) : R i lo+(F i lo).toNat ≤ R i hi+(F i hi).toNat :=
    voteRank_mono_of_guards (F i) (R i) (guards i) order
  have step (i : I) : (voteRankSpan (F i) (R i) lo hi : ℝ) ≤
      ((2^(nots i)-1 : ℕ) : ℝ) + (if F i lo = true then 0 else 1) +
        (if F i hi = false then 0 else 1)-1 := by
    rw [voteRankSpan,Nat.cast_sub (levelOrder i)]
    push_cast
    have rankCap : R i hi ≤ 2^(nots i)-1 := by have := bounded i hi; omega
    have realCap : (R i hi : ℝ) ≤ ((2^(nots i)-1 : ℕ) : ℝ) := by exact_mod_cast rankCap
    have rankNonneg : 0 ≤ (R i lo : ℝ) := Nat.cast_nonneg _
    cases F i lo <;> cases F i hi <;> simp only [Bool.toNat_true,
      Bool.toNat_false,Nat.cast_zero,Nat.cast_one,Bool.false_eq_true,Bool.true_eq_false,
      ite_true,ite_false] <;> linarith
  have termsLo (i : I) :
      mass i*(if F i lo = true then (0 : ℝ) else 1) = if F i lo = f lo then 0 else mass i := by
    by_cases one : F i lo = true <;> simp [loTrue,one]
  have termsHi (i : I) :
      mass i*(if F i hi = false then (0 : ℝ) else 1) = if F i hi = f hi then 0 else mass i := by
    by_cases zero : F i hi = false <;> simp [hiFalse,zero]
  calc
    _ ≤ ∑ i, mass i*(((2^(nots i)-1 : ℕ) : ℝ) + (if F i lo = true then 0 else 1) +
        (if F i hi = false then 0 else 1)-1) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (nonneg i)
    _ = _ := by
      simp only [mul_sub,mul_add,mul_one,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        termsLo,termsHi,total,endpointError]
      ring

/-- At the worst-case error boundary, a gain in either endpoint error
or a deficit in the average NOT capacity yields an exact completion. -/
theorem exact_completion_of_endpoint_budget {D s t r : ℕ}
    (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → Prop)
    (F : I → (Fin n → Bool) → Bool) (nots : I → ℕ) (notBound : ∀ i, nots i ≤ t)
    (compiled : ∀ i, NegationComputes s (nots i) (F i))
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1)
    (ε eLo eHi η : ℝ) (εNonneg : 0 ≤ ε) (improved : 0 < η)
    (error : ∀ X, P X → endpointError f F mass X ≤ ε)
    (lo hi : Fin n → Bool) (anchors : ∀ X, P X → lo ≤ X ∧ X ≤ hi)
    (loOn : P lo) (loTrue : f lo = true) (hiFalse : f hi = false)
    (errorLo : endpointError f F mass lo ≤ eLo) (errorHi : endpointError f F mass hi ≤ eHi)
    (deficit : (∑ i, mass i*((2^(nots i)-1 : ℕ) : ℝ))-1+eLo+eHi+η ≤ (D : ℝ)*(1-2*ε))
    (L : ℕ) (room : (n : ℝ)+1 < (L : ℝ)*(η/(4*((D : ℝ)+((2^t : ℕ) : ℝ))))^2/4)
    (power : D+1 ≤ 2^r) :
    ∃ f' : (Fin n → Bool) → Bool, (∀ X, P X → f' X = f X) ∧
      NegationComputes (pointwiseExactGateBudget D L s t) r f' := by
  choose R _ _ bounded thresholds guards using fun i => monotone_rank_guards_of_negationComputes (compiled i)
  have guardsCap (i : I) (k : ℕ) : MonotoneComputes (s+t) (rankGuard (R i) (F i) k) :=
    (guards i k).mono (Nat.add_le_add_left (notBound i) s)
  let σ := expectedVoteRankSpan F R mass lo hi
  have span := expectedVoteRankSpan_le_budgets f F R nots bounded guardsCap mass nonneg total
    (anchors lo loOn).2 loTrue hiFalse
  have spare : σ+η ≤ (D : ℝ)*(1-2*ε) := by
    change σ ≤ _ at span
    linarith
  have gap : σ < (D : ℝ)*(1-2*ε) := by linarith
  have kReal : 0 < ((2^t : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < (2 : ℕ)^t)
  have den : 0 < 4*((D : ℝ)+((2^t : ℕ) : ℝ)) := by positivity
  have enough : η/(4*((D : ℝ)+((2^t : ℕ) : ℝ))) ≤ endpointSamplingMargin D (2^t) ε σ :=
    div_le_div_of_nonneg_right (by linarith) den.le
  have enoughSq := pow_le_pow_left₀ (div_nonneg improved.le den.le) enough 2
  have room' := room.trans_le
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left enoughSq (Nat.cast_nonneg L)) (by positivity : (0 : ℝ) ≤ 4))
  obtain ⟨f',correct,S,_,cap,parity,tests⟩ := bounded_score_completion_of_endpoint_span f P F R
    (K := 2^t) (by positivity) (fun i X => (bounded i X).trans_le
      (Nat.pow_le_pow_right (by decide) (notBound i)))
    (fun i k => (thresholds i k).mono (Nat.add_le_add_left (notBound i) s))
    guardsCap mass nonneg total ε error εNonneg lo hi anchors loOn loTrue gap L room'
  exact ⟨f',correct,negation_compiles_bounded_parity_score S
    (fun X => (cap X).trans (by omega)) parity tests power⟩

end PEqualNP.ResolutionCover.SliceComparator
