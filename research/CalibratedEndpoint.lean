import EndpointPivotMean
import CheckpointSaturation

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open scoped BigOperators

variable {m p M : ℕ} {V W : PairVerifier m} {I : Type*} [Fintype I]

noncomputable def intactSampleMass (C : CheckpointWitnessPairs p V W M)
    (F : I → PivotInput m p → Bool) (mass : I → ℝ) (i : Fin (M-1)) : ℝ :=
  ∑ j, if C.Intact (F j) i then mass j else 0

/-- At maximal endpoint improvement, the first pair has survival
mass 2/M and each remaining pair has survival mass 1/M. -/
theorem checkpoint_pair_mass_at_optimal_endpoint
    (C : CheckpointWitnessPairs p V W M) (large : 2 ≤ M)
    (F : I → PivotInput m p → Bool) (R : I → PivotInput m p → ℕ)
    (mono : ∀ j, Monotone (R j))
    (drops : ∀ j ⦃X Y⦄, X ≤ Y → F j X = true → F j Y = false → R j X < R j Y)
    (bounded : ∀ j X, R j X ≤ 1)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (error : ∀ X, CheckpointPromise p V W X →
      checkpointPointError V W F mass X ≤ endpointRoundBoundaryError M)
    (improved : checkpointPointError V W F mass (fun _ => false) ≤
      endpointRoundBoundaryError M-1/(M : ℝ)) :
    C.Saturation F R 1 mass ∧ ∀ i : Fin (M-1),
      intactSampleMass C F mass i = 1/(M : ℝ)+(if i.val=0 then 1/(M : ℝ) else 0) := by
  classical
  let ε := endpointRoundBoundaryError M
  let γ : ℝ := 1/(M : ℝ)
  let gain (i : Fin (M-1)) : ℝ := if i.val=0 then γ else 0
  have bias : 1-2*ε = γ := endpoint_boundary_bias (by omega)
  have realM : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have full : (M : ℝ)*γ = 1 := by dsimp [γ]; field_simp
  have leftCap (i : Fin (M-1)) : checkpointPointError V W F mass (C.left i) ≤ ε-gain i := by
    by_cases first : i.val=0
    · simpa only [gain,first,ite_true,C.first i first] using improved
    · simpa only [gain,first,ite_false,sub_zero] using error _ (C.promised_left i)
  have rightCap (i : Fin (M-1)) : checkpointPointError V W F mass (C.right i) ≤ ε :=
    error _ (C.promised_right i)
  have gainTotal : (∑ i, gain i) = γ := sum_gain_at_first (by omega) γ
  have leftTotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ => leftCap i)
  have rightTotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ => rightCap i)
  simp only [Finset.sum_sub_distrib,gainTotal,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at leftTotal rightTotal
  have dCast : ((M-1 : ℕ) : ℝ) = (M : ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ M),Nat.cast_one]
  have arithmetic : 2*((M-1 : ℕ) : ℝ)*ε-γ = ((M-1 : ℕ) : ℝ)-1 := by
    rw [dCast]
    nlinarith [bias,full]
  have tight :
      (∑ i, checkpointPointError V W F mass (C.left i)) +
        (∑ i, checkpointPointError V W F mass (C.right i)) ≤ ((M-1 : ℕ) : ℝ)-(1 : ℝ) := by
    rw [← arithmetic]
    linarith
  have sat := C.saturation_of_summed_errors_le F R 1 mono (fun j => drops j) bounded mass nonneg total
    (by exact tight)
  refine ⟨sat,?_⟩
  have lower (i : Fin (M-1)) : γ+gain i ≤ intactSampleMass C F mass i := by
    unfold intactSampleMass
    rw [sat.intact_mass]
    linarith [leftCap i,rightCap i]
  let last : Fin (M-1) := ⟨M-2,by omega⟩
  have topMean : meanProbeRank R mass (fun _ => true) = 1 := by
    rw [meanProbeRank,← total]
    apply Finset.sum_congr rfl
    intro j _
    by_cases live : 0 < mass j
    · simp [(sat.sample live).endpoint_ranks large |>.2]
    · simp [(not_lt.mp live).antisymm (nonneg j)]
  have all : (Finset.univ.filter (· ≤ last)) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    change i.val ≤ M-2
    have := i.isLt
    omega
  have allMass : (∑ i, intactSampleMass C F mass i) = 1 := by
    have right := sat.mean_right_rank_eq_sum_intact_le last
    rw [C.last last (by dsimp [last]; omega),all] at right
    exact right.symm.trans topMean
  have targetMass : (∑ i, (γ+gain i)) = 1 := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,gainTotal,dCast]
    linarith [full]
  have slack : (∑ i, (intactSampleMass C F mass i-(γ+gain i))) = 0 := by
    rw [Finset.sum_sub_distrib,allMass,targetMass,sub_self]
  intro i
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (lower j))).mp slack i
    (Finset.mem_univ i)
  exact sub_eq_zero.mp zero

/-- The exact means on the two sides of any noninitial pair. -/
theorem checkpoint_pair_mean_calibration (C : CheckpointWitnessPairs p V W M)
    (F : I → PivotInput m p → Bool) (R : I → PivotInput m p → ℕ) (mass : I → ℝ)
    (sat : C.Saturation F R 1 mass)
    (intact : ∀ i : Fin (M-1), intactSampleMass C F mass i =
      1/(M : ℝ)+(if i.val=0 then 1/(M : ℝ) else 0))
    (i : Fin (M-1)) (nonfirst : 0 < i.val) :
    meanProbeRank R mass (C.left i) = ((i.val : ℝ)+1)/(M : ℝ) ∧
      meanProbeRank R mass (C.right i) = ((i.val : ℝ)+2)/(M : ℝ) := by
  classical
  let γ : ℝ := 1/(M : ℝ)
  let first : Fin (M-1) := ⟨0,by have := i.isLt; omega⟩
  have lower : first < i := nonfirst
  have leftCard : (Finset.univ.filter (· < i)).card = i.val := by
    change (Finset.univ.filter (fun j : Fin (M-1) => j.val < i.val)).card = i.val
    rw [Fin.card_filter_val_lt,min_eq_right i.isLt.le]
  have rightCard : (Finset.univ.filter (· ≤ i)).card = i.val+1 := by
    have same : (Finset.univ.filter (· ≤ i)) =
        Finset.univ.filter (fun j : Fin (M-1) => j.val < i.val+1) := by ext j; simp
    rw [same,Fin.card_filter_val_lt,min_eq_right i.isLt]
  have gainSum (S : Finset (Fin (M-1))) (present : first ∈ S) :
      (∑ j ∈ S, if j.val=0 then γ else 0) = γ := by
    rw [Finset.sum_eq_single first]
    · simp [first]
    · intro j _ different
      exact ite_eq_right (fun zero => different (Fin.ext zero))
    · exact (fun missing => False.elim (missing present))
  constructor
  · unfold meanProbeRank
    rw [sat.mean_left_rank_eq_sum_intact_lt]
    change (∑ j ∈ Finset.univ.filter (· < i), intactSampleMass C F mass j) = _
    simp_rw [intact]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,leftCard,nsmul_eq_mul]
    rw [gainSum _ (by simpa using lower)]
    dsimp [γ]
    ring
  · unfold meanProbeRank
    rw [sat.mean_right_rank_eq_sum_intact_le]
    change (∑ j ∈ Finset.univ.filter (· ≤ i), intactSampleMass C F mass j) = _
    simp_rw [intact]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,rightCard,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [gainSum _ (by simpa using lower.le)]
    dsimp [γ]
    ring

private theorem rank_agrees_on_live_sample {A B : I → ℕ} (mass : I → ℝ)
    (nonneg : ∀ i, 0 ≤ mass i) (below : ∀ i, 0 < mass i → A i ≤ B i)
    (equal : (∑ i, mass i*(A i : ℝ)) = ∑ i, mass i*(B i : ℝ))
    {j : I} (live : 0 < mass j) : A j = B j := by
  have each (i : I) : 0 ≤ mass i*((B i : ℝ)-(A i : ℝ)) := by
    by_cases active : 0 < mass i
    · exact mul_nonneg active.le (sub_nonneg.mpr (by exact_mod_cast below i active))
    · simp [(not_lt.mp active).antisymm (nonneg i)]
  have zero : (∑ i, mass i*((B i : ℝ)-(A i : ℝ))) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← equal,sub_self]
  have product := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => each i)).mp zero j (Finset.mem_univ j)
  have real : (B j : ℝ) = (A j : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left live.ne')
  exact_mod_cast real.symm

/-- If the pivot lies between calibrated sample ranks, the live samples
that cross the calibrated pair compute the correct branch. -/
theorem checkpoint_separator_of_calibrated_sample
    (C : CheckpointWitnessPairs p V W M) (i : Fin (M-1)) (index : i.val+1=(3*m+1)/2)
    (F : I → PivotInput m p → Bool) (R : I → PivotInput m p → ℕ)
    (mass : I → ℝ) (sat : C.Saturation F R 1 mass)
    (intact : ∀ i : Fin (M-1), intactSampleMass C F mass i =
      1/(M : ℝ)+(if i.val=0 then 1/(M : ℝ) else 0))
    (nonfirst : 0 < i.val)
    (around : ∀ j, 0 < mass j → ∀ z, R j (C.left i) ≤ R j (pivotWord p z) ∧
      R j (pivotWord p z) ≤ R j (C.right i))
    (bounded : ∀ j X, R j X ≤ 1)
    (positiveMean : ∀ z, ConflictFree V W z → (∃ u, V z u = true) →
      ((((3*m+1)/2 : ℕ) : ℝ)+1)/(M : ℝ) ≤ meanProbeRank R mass (pivotWord p z))
    (negativeMean : ∀ z, ConflictFree V W z → (∃ v, W z v = true) →
      meanProbeRank R mass (pivotWord p z) ≤ (((3*m+1)/2 : ℕ) : ℝ)/(M : ℝ))
    {sample : I} (live : 0 < mass sample) (crosses : R sample (C.left i) < R sample (C.right i)) :
    SeparatesConflictFree V W (fun z => decide (1 ≤ R sample (pivotWord p z))) := by
  obtain ⟨lower,upper⟩ := checkpoint_pair_mean_calibration C F R mass sat intact i nonfirst
  have atLo : R sample (C.left i) = 0 := by have := bounded sample (C.right i); omega
  have atHi : R sample (C.right i) = 1 := by have := bounded sample (C.right i); omega
  have mean_le {A B : PivotInput m p} (bound : ∀ j, 0 < mass j → R j A ≤ R j B) :
      meanProbeRank R mass A ≤ meanProbeRank R mass B := by
    apply Finset.sum_le_sum
    intro j _
    by_cases active : 0 < mass j
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound j active) active.le
    · simp [(not_lt.mp active).antisymm (sat.mass_nonneg j)]
  constructor
  · intro z u free accepted
    have bound j active := (around j active z).2
    have le := mean_le bound
    have ge := positiveMean z free ⟨u,accepted⟩
    have iCast : (((3*m+1)/2 : ℕ) : ℝ) = (i.val : ℝ)+1 := by exact_mod_cast index.symm
    rw [upper] at le
    rw [iCast] at ge
    have exactMean : meanProbeRank R mass (pivotWord p z) = meanProbeRank R mass (C.right i) := by
      rw [upper]
      exact le_antisymm le (by simpa only [add_assoc,one_add_one_eq_two] using ge)
    have hit := rank_agrees_on_live_sample mass sat.mass_nonneg bound exactMean live
    simp [hit,atHi]
  · intro z v free accepted
    have bound j active := (around j active z).1
    have le := mean_le bound
    have ge := negativeMean z free ⟨v,accepted⟩
    have iCast : (((3*m+1)/2 : ℕ) : ℝ) = (i.val : ℝ)+1 := by exact_mod_cast index.symm
    rw [lower] at le
    rw [iCast] at ge
    have exactMean : meanProbeRank R mass (C.left i) = meanProbeRank R mass (pivotWord p z) := by
      rw [lower]
      exact le_antisymm le ge
    have hit := rank_agrees_on_live_sample mass sat.mass_nonneg bound exactMean live
    simp [← hit,atLo]

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
