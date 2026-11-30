import CheckpointWitnessChain

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open scoped BigOperators

variable {m p M s t : ℕ} {V W : PairVerifier m} {I : Type*} [Fintype I]

/-- Perfect accuracy at the bottom and error at most one third on the
promise require a rank budget of at least one third of M. -/
theorem triple_budget_lower (positive : 0 < m) (shape : 6*m+p+1 = 2*M)
    (F : I → (Fin (6*m+p) → Bool) → Bool) (compiled : ∀ j, NegationComputes s t (F j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (error : ∀ X, CheckpointPromise p V W X → checkpointPointError V W F mass X ≤ 1/3)
    (bottom : checkpointPointError V W F mass (fun _ => false) = 0) :
    M ≤ 3*(2^t-1) := by
  by_contra! tooLarge
  let K : ℕ := 2^t-1
  have realM : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have tooLargeReal : (3 : ℝ)*(K : ℝ) < (M : ℝ) := by exact_mod_cast tooLarge
  have rate : (K : ℝ)/(M : ℝ) < 1/3 := by
    apply (div_lt_iff₀ realM).mpr
    linarith
  have halfRate : (K : ℝ)/(2*(M : ℝ)) = ((K : ℝ)/(M : ℝ))/2 := by
    field_simp [ne_of_gt realM]
  have universal : (1/3 : ℝ) ≤ 1/2-(K : ℝ)/(2*(M : ℝ)) := by
    rw [halfRate]
    linarith
  have endpoint := checkpoint_endpoint_improvement_le positive shape F compiled mass nonneg total
    (fun X legal => (error X legal).trans universal)
  have topPromise : CheckpointPromise p V W (fun _ => true) := by
    apply Or.inl
    simp [hammingWeight,show 6*m+p ≠ 2*m by omega,show 6*m+p ≠ 4*m by omega]
  have topError := error (fun _ => true) topPromise
  change
    ((1/2-(K : ℝ)/(2*(M : ℝ)))-checkpointPointError V W F mass (fun _ => false)) +
      ((1/2-(K : ℝ)/(2*(M : ℝ)))-checkpointPointError V W F mass (fun _ => true)) ≤
        (K : ℝ)/(M : ℝ) at endpoint
  rw [halfRate,bottom] at endpoint
  linarith

/-- A sample heavier than one third would have to be exact. The
unconditional drop chain rules this out at the optimal NOT cap. -/
theorem checkpoint_third_sample_mass_le (positive : 0 < m)
    (shape : 6*m+p+1 = 6*(2^t-1))
    (F : I → (Fin (6*m+p) → Bool) → Bool) (compiled : ∀ j, NegationComputes s t (F j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j)
    (error : ∀ X, CheckpointPromise p V W X → checkpointPointError V W F mass X ≤ 1/3)
    (j : I) : mass j ≤ 1/3 := by
  classical
  by_contra! heavy
  have agrees (X : Fin (6*m+p) → Bool) (legal : CheckpointPromise p V W X) :
      F j X = pairParity p V W X := by
    by_contra different
    have sum := Finset.single_le_sum (f := fun i => if F i X = pairParity p V W X then 0 else mass i)
      (fun i _ => by split <;> simp [nonneg i]) (Finset.mem_univ j)
    rw [ite_eq_right different] at sum
    exact (not_le_of_gt heavy) (sum.trans (error X legal))
  let K := 2^t-1
  let M := 3*K
  have shape' : 6*m+p+1 = 2*M := by omega
  obtain ⟨C⟩ := checkpoint_unconditional_pairs (V:=V) (W:=W) positive shape'
  obtain ⟨R,mono,rises,cap,_,_⟩ := monotone_rank_guards_of_negationComputes (compiled j)
  have bounded (X : Fin (6*m+p) → Bool) : R X ≤ K := by have := cap X; omega
  have lower := C.summed_errors_ge (fun _ : Unit => F j) (fun _ : Unit => R) K
    (fun _ => mono) (fun _ => rises) (fun _ => bounded) (fun _ => 1)
    (by intro; norm_num) (by simp)
  have left (i : Fin (M-1)) :
      checkpointPointError V W (fun _ : Unit => F j) (fun _ => 1) (C.left i) = 0 := by
    simp [checkpointPointError,agrees _ (C.promised_left i)]
  have right (i : Fin (M-1)) :
      checkpointPointError V W (fun _ : Unit => F j) (fun _ => 1) (C.right i) = 0 := by
    simp [checkpointPointError,agrees _ (C.promised_right i)]
  simp only [left,right,Finset.sum_const_zero,add_zero] at lower
  have le : M-1 ≤ K := by
    exact_mod_cast (sub_nonpos.mp lower)
  omega

/-- Three positive-mass samples are necessary at one-third error. -/
theorem checkpoint_third_support_lower (positive : 0 < m)
    (shape : 6*m+p+1 = 6*(2^t-1))
    (F : I → (Fin (6*m+p) → Bool) → Bool) (compiled : ∀ j, NegationComputes s t (F j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (error : ∀ X, CheckpointPromise p V W X → checkpointPointError V W F mass X ≤ 1/3) :
    3 ≤ (Finset.univ.filter (fun j => 0 < mass j)).card := by
  let live := Finset.univ.filter (fun j => 0 < mass j)
  have sum : (∑ j ∈ live, mass j) = 1 := by
    rw [show live = Finset.univ.filter _ from rfl,Finset.sum_filter,← total]
    apply Finset.sum_congr rfl
    intro j _
    by_cases active : 0 < mass j
    · rw [ite_eq_left active]
    · have zero := (not_lt.mp active).antisymm (nonneg j)
      rw [ite_eq_right active,zero]
  have cap := Finset.sum_le_sum (s:=live)
    (fun j _ => checkpoint_third_sample_mass_le positive shape F compiled mass nonneg error j)
  rw [sum,Finset.sum_const,nsmul_eq_mul] at cap
  have count : (3 : ℝ) ≤ live.card := by linarith
  exact_mod_cast count

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
