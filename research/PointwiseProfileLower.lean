import RationalDropProfile
import EndpointBudgetTransfer

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {n s t : ℕ} {I : Type*} [Fintype I]

/-- The weighted drop constraints are necessary even for real-mass
distributions with arbitrary finite support and arbitrary circuit size. -/
theorem weighted_drops_of_pointwise_error
    (P : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool) (ε : (Fin n → Bool) → ℝ)
    (valid : ∀ X, P X → 0 ≤ ε X ∧ ε X ≤ 1)
    (F : I → (Fin n → Bool) → Bool) (compiled : ∀ i, NegationComputes s t (F i))
    (mass : I → ℝ) (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1)
    (error : ∀ X, P X → endpointError f F mass X ≤ ε X) :
    ∀ steps, OrderedProfileDrops (fun X => P X ∧ f X = true)
      (fun X => P X ∧ f X = false) steps →
      profileDropWeight (promisedErrorLower P f ε) (promisedErrorUpper P f ε) steps ≤
        ((2^t-1 : ℕ) : ℝ) := by
  classical
  choose R grow _ bounded _ guard using fun i => monotone_rank_guards_of_negationComputes (compiled i)
  let A (X : Fin n → Bool) : ℝ := ∑ i, mass i*(R i X : ℝ)
  let B (X : Fin n → Bool) : ℝ := ∑ i, mass i*((R i X + (F i X).toNat : ℕ) : ℝ)
  let votes (X : Fin n → Bool) : ℝ := ∑ i, mass i*((F i X).toNat : ℝ)
  have aMono : Monotone A := fun _ _ order =>
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast grow i order) (nonneg i)
  have bMono : Monotone B := fun _ _ order =>
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast voteRank_mono_of_guards (F i) (R i) (guard i) order) (nonneg i)
  have aRange (X : Fin n → Bool) : 0 ≤ A X ∧ A X ≤ ((2^t-1 : ℕ) : ℝ) := by
    refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (nonneg i) (Nat.cast_nonneg _)),?_⟩
    calc
      _ ≤ ∑ i, mass i*((2^t-1 : ℕ) : ℝ) := Finset.sum_le_sum fun i _ => by
        have cap : R i X ≤ 2^t-1 := by have := bounded i X; omega
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap) (nonneg i)
      _ = _ := by rw [← Finset.sum_mul,total,one_mul]
  have bGap (X : Fin n → Bool) : B X-A X = votes X := by
    unfold B A votes
    simp only [Nat.cast_add,mul_add,Finset.sum_add_distrib]
    ring
  have vRange (X : Fin n → Bool) : 0 ≤ votes X ∧ votes X ≤ 1 := by
    refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (nonneg i) (Nat.cast_nonneg _)),?_⟩
    calc
      _ ≤ ∑ i, mass i := Finset.sum_le_sum fun i _ => by
        cases bit : F i X
        · simpa [bit] using nonneg i
        · simp
      _ = _ := total
  have trueError (X : Fin n → Bool) (yes : f X = true) : endpointError f F mass X = 1-votes X := by
    unfold endpointError votes
    rw [← total,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases F i X <;> simp [yes]
  have falseError (X : Fin n → Bool) (no : f X = false) : endpointError f F mass X = votes X := by
    unfold endpointError votes
    apply Finset.sum_congr rfl
    intro i _
    cases F i X <;> simp [no]
  apply (monotone_error_envelope_iff P f ε valid (2^t-1)).mp
  refine ⟨A,B,aMono,bMono,aRange,fun X => ?_⟩
  rw [bGap]
  constructor
  · unfold promisedErrorLower
    split
    next yes =>
      have err := error X yes.1
      rw [trueError X yes.2] at err
      linarith
    next => exact (vRange X).1
  · unfold promisedErrorUpper
    split
    next no =>
      have err := error X no.1
      rw [falseError X no.2] at err
      exact err
    next => exact (vRange X).2

/-- For rational error bounds on the promise, the weighted inequalities
are sufficient with uniform weights and necessary even with arbitrary weights. -/
theorem rational_pointwise_error_iff_weighted_drops {Q : ℕ}
    (P : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool) (e : (Fin n → Bool) → ℕ)
    (positive : 0 < Q) (valid : ∀ X, P X → e X ≤ Q) (t : ℕ) :
    (∃ k s : ℕ, ∃ (F : Fin k → (Fin n → Bool) → Bool) (mass : Fin k → ℝ),
      (∀ j, NegationComputes s t (F j)) ∧ (∀ j, 0 ≤ mass j) ∧ (∑ j, mass j) = 1 ∧
      ∀ X, P X → endpointError f F mass X ≤ rationalProfileError Q e X) ↔
    ∀ steps, OrderedProfileDrops (fun X => P X ∧ f X = true) (fun X => P X ∧ f X = false) steps →
      profileDropWeight (promisedErrorLower P f (rationalProfileError Q e))
        (promisedErrorUpper P f (rationalProfileError Q e)) steps ≤ ((2^t-1 : ℕ) : ℝ) := by
  have QPosReal : 0 < (Q : ℝ) := by exact_mod_cast positive
  constructor
  · rintro ⟨k,s,F,mass,compiled,nonneg,total,error⟩
    refine weighted_drops_of_pointwise_error P f _ (fun X promised => ?_)
      F compiled mass nonneg total error
    exact ⟨div_nonneg (Nat.cast_nonneg _) QPosReal.le,
      (div_le_one₀ QPosReal).mpr (by exact_mod_cast valid X promised)⟩
  · intro weighted
    obtain ⟨F,fit,accuracy⟩ := rational_drop_profile_sufficient (t := t) P f e positive valid weighted
    refine ⟨Q,_,F,fun _ => 1/(Q : ℝ),fit,fun _ => by positivity,?_,?_⟩
    · simp [nsmul_eq_mul,QPosReal.ne']
    · exact fun X promised => (accuracy X promised).2

end PEqualNP.ResolutionCover.SliceComparator
