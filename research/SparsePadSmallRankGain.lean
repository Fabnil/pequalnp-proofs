import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

namespace PEqualNP.Research.SparsePadSmallRankGain

open scoped BigOperators

variable {R C K : Type*} [Fintype R] [Fintype C] [Field K] [DecidableEq K]

def rowSupport (v : C → K) : Finset C :=
  Finset.univ.filter fun j => v j ≠ 0

def rowHits (target : R → C → Bool) (Z : Matrix R C K) (i : R) : Finset C :=
  Finset.univ.filter fun j => target i j = true ∧ Z i j ≠ 0

def rowScore (target : R → C → Bool) (Z : Matrix R C K) (i : R) : ℤ :=
  2 * ((rowHits target Z i).card : ℤ) - (rowSupport (Z i)).card

private theorem int_card_filter {X : Type*} (s : Finset X) (f : X → Prop)
    [DecidablePred f] : ((s.filter f).card : ℤ) = ∑ x ∈ s, if f x then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp

theorem total_support_score_le
    (target : R → C → Bool) (Z : Matrix R C K) (degree s : ℕ)
    (rows : ∀ i, (Finset.univ.filter fun j => target i j = true).card ≤ degree)
    (cols : ∀ j, (Finset.univ.filter fun i => target i j = true).card ≤ degree)
    (rank : Z.rank ≤ s) :
    (∑ i, rowScore target Z i) ≤ (degree * (2 * degree - 1) * s : ℕ) := by
  classical
  let positive := Finset.univ.filter fun i => 0 < rowScore target Z i
  let chosenRows : Set (C → K) := Z.row '' (positive : Set R)
  obtain ⟨basis, basisMem, basisRank, basisSpan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K chosenRows
  let columns := basis.biUnion rowSupport
  have basisSize : basis.card ≤ s := by
    rw [basisRank]
    have rankSpan : Module.finrank K (Submodule.span K (Set.range Z.row)) ≤ s := by
      rwa [← Z.rank_eq_finrank_span_row]
    exact (Submodule.finrank_mono (Submodule.span_mono (by
      rintro _ ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩))).trans rankSpan
  have supportSize (i : R) (hi : i ∈ positive) :
      (rowSupport (Z i)).card ≤ 2 * degree - 1 := by
    have hitsSize : (rowHits target Z i).card ≤ degree := by
      refine (Finset.card_le_card ?_).trans (rows i)
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
    have hpos : 0 < rowScore target Z i := (Finset.mem_filter.mp hi).2
    unfold rowScore at hpos
    omega
  have columnSize : columns.card ≤ s * (2 * degree - 1) := by
    refine (Finset.card_biUnion_le_card_mul basis rowSupport _ ?_).trans
      (Nat.mul_le_mul_right _ basisSize)
    intro u hu
    obtain ⟨i, hi, rfl⟩ := basisMem hu
    exact supportSize i hi
  have supportInside (i : R) (hi : i ∈ positive) : rowSupport (Z i) ⊆ columns := by
    intro j hj
    by_contra hout
    let e : (C → K) →ₗ[K] K := LinearMap.proj j
    have hspan : Submodule.span K (basis : Set (C → K)) ≤ LinearMap.ker e := by
      apply Submodule.span_le.mpr
      intro u hu
      change u j = 0
      by_contra hne
      exact hout (Finset.mem_biUnion.mpr ⟨u, hu,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
    rw [basisSpan] at hspan
    have hzero := hspan (Submodule.subset_span (R := K) (⟨i, hi, rfl⟩ : Z i ∈ chosenRows))
    change Z i j = 0 at hzero
    exact (Finset.mem_filter.mp hj).2 hzero
  have scoreBound : (∑ i, rowScore target Z i) ≤
      ∑ i ∈ positive, ((rowHits target Z i).card : ℤ) := by
    change _ ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 < rowScore target Z i), _
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hp
    · have hcard : (rowHits target Z i).card ≤ (rowSupport (Z i)).card := by
        apply Finset.card_le_card
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
      unfold rowScore
      omega
    · exact le_of_not_gt hp
  calc
    _ ≤ ∑ i ∈ positive, ((rowHits target Z i).card : ℤ) := scoreBound
    _ = ∑ i ∈ positive, ∑ j ∈ columns, if target i j = true ∧ Z i j ≠ 0 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← int_card_filter]
      congr 2
      ext j
      constructor
      · intro hj
        have h := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨supportInside i hi
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2⟩), h.2⟩
      · intro hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    _ = ∑ j ∈ columns, ∑ i ∈ positive, if target i j = true ∧ Z i j ≠ 0 then 1 else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _ ∈ columns, (degree : ℤ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← int_card_filter]
      exact_mod_cast (Finset.card_le_card (show (positive.filter
          (fun i => target i j = true ∧ Z i j ≠ 0)) ⊆
            Finset.univ.filter (fun i => target i j = true) from by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩)).trans
          (cols j)
    _ ≤ (degree * (2 * degree - 1) * s : ℕ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have prod := Nat.mul_le_mul_left degree columnSize
      simpa only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using (show
        ((degree * columns.card : ℕ) : ℤ) ≤ (degree * (s * (2 * degree - 1)) : ℕ) from by
          exact_mod_cast prod)

def hammingRowGain (target : R → C → Bool) (Z : Matrix R C K) (i : R) : ℤ :=
  ((Finset.univ.filter fun j => target i j = true).card : ℤ) -
    (Finset.univ.filter fun j => Z i j ≠ if target i j then 1 else 0).card

omit [Fintype R] in
theorem hamming_row_gain_le_score (target : R → C → Bool) (Z : Matrix R C K) (i : R) :
    hammingRowGain target Z i ≤ rowScore target Z i := by
  unfold hammingRowGain rowScore rowHits rowSupport
  simp only [int_card_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  cases target i j
  · by_cases h : Z i j = 0 <;> simp [h]
  · by_cases h : Z i j = 0
    · simp [h]
    · by_cases h₁ : Z i j = 1 <;> simp [h, h₁]

theorem total_hamming_gain_le
    (target : R → C → Bool) (Z : Matrix R C K) (degree s : ℕ)
    (rows : ∀ i, (Finset.univ.filter fun j => target i j = true).card ≤ degree)
    (cols : ∀ j, (Finset.univ.filter fun i => target i j = true).card ≤ degree)
    (rank : Z.rank ≤ s) :
    (∑ i, hammingRowGain target Z i) ≤ (degree * (2 * degree - 1) * s : ℕ) :=
  (Finset.sum_le_sum fun i _ => hamming_row_gain_le_score target Z i).trans
    (total_support_score_le target Z degree s rows cols rank)

end PEqualNP.Research.SparsePadSmallRankGain

#print axioms PEqualNP.Research.SparsePadSmallRankGain.total_support_score_le
#print axioms PEqualNP.Research.SparsePadSmallRankGain.total_hamming_gain_le
