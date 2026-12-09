import Mathlib

namespace PEqualNP.Research.SyndromeRigidityCertificate

variable {Row Column Check : Type*}
variable [Fintype Row] [Fintype Column]

def weight (x : Row → ZMod 2) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

def smallSyndromes (syndrome : (Row → ZMod 2) →ₗ[ZMod 2] (Check → ZMod 2))
    (radius : ℕ) : Set (Check → ZMod 2) :=
  syndrome '' {x | weight x < radius}

theorem near_column_has_small_syndrome
    (syndrome : (Row → ZMod 2) →ₗ[ZMod 2] (Check → ZMod 2))
    (x y : Row → ZMod 2) (radius : ℕ)
    (kernel : syndrome y = 0) (few : weight (x - y) < radius) :
    syndrome x ∈ smallSyndromes syndrome radius := by
  refine ⟨x - y, few, ?_⟩
  rw [map_sub, kernel, sub_zero]

noncomputable def farColumns
    (syndrome : (Row → ZMod 2) →ₗ[ZMod 2] (Check → ZMod 2))
    (x : Column → Row → ZMod 2) (radius : ℕ) : Finset Column := by
  classical
  exact Finset.univ.filter fun j => syndrome (x j) ∉ smallSyndromes syndrome radius

/-- If at least `quota` columns avoid all small syndromes, every correction
with zero syndrome in each column pays at least `quota * radius` entries. -/
theorem cost_of_large_syndromes
    (syndrome : (Row → ZMod 2) →ₗ[ZMod 2] (Check → ZMod 2))
    (x y : Column → Row → ZMod 2) (radius quota : ℕ)
    (kernel : ∀ j, syndrome (y j) = 0)
    (many : quota ≤ (farColumns syndrome x radius).card) :
    quota * radius ≤ ∑ j, weight (x j - y j) := by
  classical
  let far := farColumns syndrome x radius
  have pointwise (j : Column) (member : j ∈ far) : radius ≤ weight (x j - y j) := by
    by_contra! small
    have notSmall : syndrome (x j) ∉ smallSyndromes syndrome radius := by
      simpa [far, farColumns] using member
    exact notSmall
      (near_column_has_small_syndrome syndrome (x j) (y j) radius (kernel j) small)
  calc
    quota * radius ≤ far.card * radius := Nat.mul_le_mul_right radius many
    _ = ∑ _j ∈ far, radius := by simp
    _ ≤ ∑ j ∈ far, weight (x j - y j) := Finset.sum_le_sum pointwise
    _ ≤ ∑ j, weight (x j - y j) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- A single rectangle offers at most its area divided by `4*r` when its
only certified correction cost is its positive rank excess. -/
theorem rectangle_rank_excess_bound (rows cols rank r : ℝ)
    (rankNonneg : 0 ≤ rank) (left : rank ≤ rows) (right : rank ≤ cols) :
    4 * r * max 0 (rank - r) ≤ rows * cols := by
  rcases le_total rank r with small | large
  · rw [max_eq_left (sub_nonpos.mpr small), mul_zero]
    exact mul_nonneg (rankNonneg.trans left) (rankNonneg.trans right)
  · rw [max_eq_right (sub_nonneg.mpr large)]
    calc
      4 * r * (rank - r) ≤ rank * rank := by nlinarith [sq_nonneg (rank - 2 * r)]
      _ ≤ rows * cols := mul_le_mul left right rankNonneg (rankNonneg.trans left)

variable {Probe Cell : Type*} [Fintype Probe] [Fintype Cell] [DecidableEq Cell]

/-- A fractional packing of rank-excess rectangle probes has total cost
at most the number of cells divided by `4*r`. -/
theorem fractional_rank_excess_bound (cells : Probe → Finset Cell)
    (cost load : Probe → ℝ) (r : ℝ)
    (positive : ∀ i, 0 ≤ load i)
    (localBound : ∀ i, 4 * r * cost i ≤ (cells i).card)
    (capacity : ∀ x : Cell, (∑ i, if x ∈ cells i then load i else 0) ≤ 1) :
    4 * r * (∑ i, load i * cost i) ≤ Fintype.card Cell := by
  classical
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, load i * ((cells i).card : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        4 * r * (load i * cost i) = load i * (4 * r * cost i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (localBound i) (positive i)
    _ = ∑ i : Probe, ∑ x : Cell, if x ∈ cells i then load i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp [mul_comm]
    _ = ∑ x : Cell, ∑ i : Probe, if x ∈ cells i then load i else 0 := Finset.sum_comm
    _ ≤ ∑ _x : Cell, (1 : ℝ) := Finset.sum_le_sum fun x _ => capacity x
    _ = _ := by simp

end PEqualNP.Research.SyndromeRigidityCertificate

#print axioms PEqualNP.Research.SyndromeRigidityCertificate.near_column_has_small_syndrome
#print axioms PEqualNP.Research.SyndromeRigidityCertificate.cost_of_large_syndromes
#print axioms PEqualNP.Research.SyndromeRigidityCertificate.rectangle_rank_excess_bound
#print axioms PEqualNP.Research.SyndromeRigidityCertificate.fractional_rank_excess_bound
