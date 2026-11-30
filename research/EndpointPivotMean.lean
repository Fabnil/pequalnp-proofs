import CheckpointRankAverage
import EndpointCheckpoint
import CheckpointWitnessChain

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

/-- A separate budget at each endpoint gives the sum of the
survival lower bounds, with no uniform-error assumption. -/
theorem averaged_rank_gap_of_heterogeneous_drops {α I : Type*} [Preorder α] [Fintype I] {k : ℕ}
    (A B : α) (endpoints : A ≤ B) (left right : Fin k → α)
    (initial : ∀ i, A ≤ left i) (up : ∀ i, left i ≤ right i)
    (final : ∀ i, right i ≤ B) (ordered : ∀ ⦃i j⦄, i < j → right i ≤ left j)
    (F : I → α → Bool) (R : I → α → ℕ) (mono : ∀ j, Monotone (R j))
    (drops : ∀ j ⦃X Y⦄, X ≤ Y → F j X = true → F j Y = false → R j X < R j Y)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (leftCap rightCap : Fin k → ℝ)
    (leftError : ∀ i, (∑ j, if F j (left i) = true then 0 else mass j) ≤ leftCap i)
    (rightError : ∀ i, (∑ j, if F j (right i) = false then 0 else mass j) ≤ rightCap i) :
    (∑ i : Fin k, (1 - leftCap i - rightCap i)) ≤ ∑ j, mass j*((R j B : ℝ)-(R j A : ℝ)) := by
  classical
  let intact (i : Fin k) (j : I) : Prop := F j (left i) = true ∧ F j (right i) = false
  have point (i : Fin k) : 1-leftCap i-rightCap i ≤ ∑ j, if intact i j then mass j else 0 := by
    have union : (∑ j, mass j) ≤ (∑ j, if intact i j then mass j else 0) +
        (∑ j, if F j (left i) = true then 0 else mass j) + (∑ j, if F j (right i) = false then 0 else mass j) := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases yes : F j (left i) = true <;> by_cases no : F j (right i) = false <;>
        simp [intact,yes,no,nonneg j]
    linarith [leftError i,rightError i]
  calc
    _ ≤ ∑ i, ∑ j, if intact i j then mass j else 0 := Finset.sum_le_sum fun i _ => point i
    _ = ∑ j, mass j*(∑ i : Fin k, if intact i j then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases used : intact i j <;> simp [used]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (intact_drops_le_rank_gap A B endpoints left right initial up final ordered
        (F j) (R j) (mono j) (drops j)) (nonneg j)

namespace CriticalPair

variable {m p M : ℕ} {V W : PairVerifier m} {I : Type*} [Fintype I]

abbrev PivotInput (m p : ℕ) := Fin (6*m+p) → Bool

noncomputable def meanProbeRank (R : I → PivotInput m p → ℕ) (mass : I → ℝ)
    (X : PivotInput m p) : ℝ := ∑ j, mass j*(R j X : ℝ)

theorem endpoint_boundary_bias (MPos : 0 < M) :
    1-2*endpointRoundBoundaryError M = 1/(M : ℝ) := by
  have realPos : 0 < (M : ℝ) := by exact_mod_cast MPos
  unfold endpointRoundBoundaryError
  field_simp
  ring

theorem sum_gain_at_first {k : ℕ} (positive : 0 < k) (gain : ℝ) :
    (∑ i : Fin k, if i.val = 0 then gain else 0) = gain := by
  let first : Fin k := ⟨0,positive⟩
  rw [Finset.sum_eq_single first]
  · simp [first]
  · intro i _ different
    exact ite_eq_right (fun zero => different (Fin.ext zero))
  · simp

/-- An optimal improvement at the bottom raises the positive mean
rank by one full unit of pair survival mass for either parity of m. -/
theorem checkpoint_capacity_mean_bounds (K : ℕ) (positive : 0 < m) (shape : 6*m+p+1 = 2*M)
    (F : I → PivotInput m p → Bool) (R : I → PivotInput m p → ℕ)
    (mono : ∀ j, Monotone (R j))
    (drops : ∀ j ⦃X Y⦄, X ≤ Y → F j X = true → F j Y = false → R j X < R j Y)
    (bounded : ∀ j X, R j X ≤ K)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (ε : ℝ) (bias : 1-2*ε = (K : ℝ)/(M : ℝ))
    (error : ∀ X, CheckpointPromise p V W X →
      checkpointPointError V W F mass X ≤ ε)
    (improved : checkpointPointError V W F mass (fun _ => false) ≤
      ε-(K : ℝ)/(M : ℝ)) :
    let q := (3*m+1)/2
    (∀ z, ConflictFree V W z → (∃ u, V z u = true) →
      ((q : ℝ)+1)*((K : ℝ)/(M : ℝ)) ≤ meanProbeRank R mass (pivotWord p z)) ∧
    (∀ z, ConflictFree V W z → (∃ v, W z v = true) →
      meanProbeRank R mass (pivotWord p z) ≤ (q : ℝ)*((K : ℝ)/(M : ℝ))) := by
  let q := (3*m+1)/2
  let γ : ℝ := (K : ℝ)/(M : ℝ)
  let low : PivotInput m p := fun _ => false
  let high : PivotInput m p := fun _ => true
  have lowWeight : hammingWeight low = 0 := by simp [low,hammingWeight]
  have highWeight : hammingWeight high = 6*m+p := by simp [high,hammingWeight]
  have qpos : 0 < q := by dsimp [q]; omega
  have qle : q ≤ M := by dsimp [q]; omega
  have phase : 1-2*ε = γ := bias
  constructor
  · intro z free witness
    let P := pivotWord p z
    have weight : hammingWeight P = 3*m := pivotWord_weight p z
    have reach : ParityReach (pairParity p V W) low P :=
      (pairParity_prefix_iff p V W z positive).mpr witness
    obtain ⟨T,grows,starts,ends,tracks⟩ :=
      reach.exists_weightTrack (pairParity_bottom p V W positive)
    rw [lowWeight] at starts tracks
    rw [weight] at ends tracks
    let left (i : Fin q) := T (2*i.val)
    let right (i : Fin q) := T (2*i.val+1)
    have room (i : Fin q) : 2*i.val+1 ≤ 3*m := by have := i.isLt; dsimp [q] at *; omega
    have before (i : Fin q) : left i ≤ P := by
      rw [← ends]
      exact grows (show 2*i.val ≤ 3*m by have := room i; omega)
    have after (i : Fin q) : right i ≤ P := by
      rw [← ends]
      exact grows (room i)
    have leftLabels (i : Fin q) :
        pairParity p V W (left i) = true ∧ CheckpointPromise p V W (left i) := by
      obtain ⟨w,bit⟩ := tracks (2*i.val) (by omega) (by have := room i; omega)
      refine ⟨?_,prefixParity_promised free (before i) bit⟩
      simpa only [OnParity,w,Nat.mul_mod_right,decide_true] using bit
    have rightLabels (i : Fin q) :
        pairParity p V W (right i) = false ∧ CheckpointPromise p V W (right i) := by
      obtain ⟨w,bit⟩ := tracks (2*i.val+1) (by omega) (room i)
      refine ⟨?_,prefixParity_promised free (after i) bit⟩
      have odd : (2*i.val+1)%2 ≠ 0 := by omega
      simpa only [OnParity,w,odd,decide_false] using bit
    have gap := averaged_rank_gap_of_heterogeneous_drops low P reach.le left right
      (fun _ _ => Bool.false_le _) (fun i => grows (by omega : 2*i.val ≤ 2*i.val+1)) after
      (fun {i j} order => grows (by change i.val < j.val at order; omega : 2*i.val+1 ≤ 2*j.val))
      F R mono (fun j => drops j) mass nonneg total
      (fun i => ε-(if i.val=0 then γ else 0)) (fun _ => ε)
      (by
        intro i
        rw [← (leftLabels i).1]
        change checkpointPointError V W F mass (left i) ≤ _
        by_cases first : i.val = 0
        · simpa only [left,first,Nat.mul_zero,starts,ite_true] using improved
        · simpa only [first,ite_false,sub_zero] using error _ (leftLabels i).2)
      (by
        intro i
        rw [← (rightLabels i).1]
        exact error _ (rightLabels i).2)
    have sum : (∑ i : Fin q, (1 - (ε - (if i.val=0 then γ else 0)) - ε)) =
        ((q : ℝ)+1)*γ := by
      calc
        _ = ∑ i : Fin q, ((1-2*ε)+(if i.val=0 then γ else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = (q : ℝ)*(1-2*ε)+γ := by
          rw [Finset.sum_add_distrib,sum_gain_at_first qpos]
          simp [nsmul_eq_mul]
          ring
        _ = _ := by rw [phase]; ring
    rw [sum] at gap
    apply gap.trans
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (sub_le_self _ (Nat.cast_nonneg _)) (nonneg j)
  · intro z free witness
    let P := pivotWord p z
    have weight : hammingWeight P = 3*m := pivotWord_weight p z
    have reach : ParityReach (pairParity p V W) P high :=
      (pairParity_suffix_iff p V W z positive).mpr witness
    obtain ⟨T,grows,starts,ends,tracks⟩ :=
      reach.exists_weightTrack (pairParity_pivot p V W z positive)
    rw [weight] at starts tracks
    rw [highWeight] at ends tracks
    let left (i : Fin (M-q)) := T (2*(q+i.val))
    let right (i : Fin (M-q)) := T (2*(q+i.val)+1)
    have loRoom (i : Fin (M-q)) : 3*m ≤ 2*(q+i.val) := by dsimp [q]; omega
    have hiRoom (i : Fin (M-q)) : 2*(q+i.val)+1 ≤ 6*m+p := by have := i.isLt; omega
    have before (i : Fin (M-q)) : P ≤ left i := by
      rw [← starts]
      exact grows (loRoom i)
    have alsoBefore (i : Fin (M-q)) : P ≤ right i := by
      rw [← starts]
      exact grows (by have := loRoom i; omega : 3*m ≤ 2*(q+i.val)+1)
    have leftLabels (i : Fin (M-q)) :
        pairParity p V W (left i) = true ∧ CheckpointPromise p V W (left i) := by
      obtain ⟨w,bit⟩ := tracks (2*(q+i.val)) (loRoom i) (by have := hiRoom i; omega)
      refine ⟨?_,suffixParity_promised free (before i) bit⟩
      simpa only [OnParity,w,Nat.mul_mod_right,decide_true] using bit
    have rightLabels (i : Fin (M-q)) :
        pairParity p V W (right i) = false ∧ CheckpointPromise p V W (right i) := by
      obtain ⟨w,bit⟩ := tracks (2*(q+i.val)+1) (by have := loRoom i; omega) (hiRoom i)
      refine ⟨?_,suffixParity_promised free (alsoBefore i) bit⟩
      have odd : (2*(q+i.val)+1)%2 ≠ 0 := by omega
      simpa only [OnParity,w,odd,decide_false] using bit
    have gap := averaged_rank_gap_of_heterogeneous_drops P high reach.le left right before
      (fun i => grows (by omega : 2*(q+i.val) ≤ 2*(q+i.val)+1))
      (fun i => by rw [← ends]; exact grows (hiRoom i))
      (fun {i j} order => grows (by change i.val < j.val at order; omega : 2*(q+i.val)+1 ≤ 2*(q+j.val)))
      F R mono (fun j => drops j) mass nonneg total (fun _ => ε) (fun _ => ε)
      (fun i => by rw [← (leftLabels i).1]; exact error _ (leftLabels i).2)
      (fun i => by rw [← (rightLabels i).1]; exact error _ (rightLabels i).2)
    have capped : (∑ j, mass j*((R j high : ℝ)-(R j P : ℝ))) ≤ (K : ℝ)-meanProbeRank R mass P := calc
      _ ≤ ∑ j, mass j*((K : ℝ)-(R j P : ℝ)) := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (sub_le_sub_right (by exact_mod_cast bounded j high) _) (nonneg j)
      _ = _ := by
        rw [meanProbeRank]
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total,one_mul]
    have sum : (∑ _ : Fin (M-q), (1 - ε - ε)) = ((M : ℝ)-(q : ℝ))*γ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub qle]
      rw [show 1-ε-ε = γ by linarith]
    rw [sum] at gap
    change meanProbeRank R mass P ≤ _
    have Mne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have full : (M : ℝ)*γ = (K : ℝ) := by
      dsimp [γ]
      field_simp
    have cancel : ((M : ℝ)-(q : ℝ))*γ = (K : ℝ)-(q : ℝ)*γ := by
      rw [sub_mul,full]
    linarith [gap.trans capped,cancel]

theorem checkpoint_endpoint_mean_bounds (positive : 0 < m) (shape : 6*m+p+1 = 2*M)
    (F : I → PivotInput m p → Bool) (R : I → PivotInput m p → ℕ)
    (mono : ∀ j, Monotone (R j))
    (drops : ∀ j ⦃X Y⦄, X ≤ Y → F j X = true → F j Y = false → R j X < R j Y)
    (bounded : ∀ j X, R j X ≤ 1)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (error : ∀ X, CheckpointPromise p V W X →
      checkpointPointError V W F mass X ≤ endpointRoundBoundaryError M)
    (improved : checkpointPointError V W F mass (fun _ => false) ≤
      endpointRoundBoundaryError M-1/(M : ℝ)) :
    let q := (3*m+1)/2
    (∀ z, ConflictFree V W z → (∃ u, V z u = true) →
      ((q : ℝ)+1)/(M : ℝ) ≤ meanProbeRank R mass (pivotWord p z)) ∧
    (∀ z, ConflictFree V W z → (∃ v, W z v = true) →
      meanProbeRank R mass (pivotWord p z) ≤ (q : ℝ)/(M : ℝ)) := by
  simpa only [Nat.cast_one,div_eq_mul_inv,one_mul] using
    checkpoint_capacity_mean_bounds 1 positive shape F R mono (fun j => drops j) bounded
      mass nonneg total (endpointRoundBoundaryError M) (by
        simpa only [Nat.cast_one] using endpoint_boundary_bias (M:=M) (by omega))
      error (by simpa only [Nat.cast_one] using improved)

end CriticalPair
end PEqualNP.ResolutionCover.SliceComparator
