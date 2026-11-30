import PerfectCoverPolytopes

namespace PEqualNP.ResolutionCover.Polytope

open CorrelationTrace (Pair)
open scoped BigOperators

/-- Keep only the marked coordinates whose index lies in the given block. -/
def blockMask {n k : ℕ} (part : Fin n → Fin k) (b : Fin k)
    (a : Fin n → Bool) : Fin n → Bool :=
  fun i => a i && decide (part i = b)

private def marked {n : ℕ} (a : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i = true)

private theorem slack_sum {n : ℕ} (a : Fin n → Bool) (x : Pair n → ℝ) :
    slack a x = 1-2*(∑ i ∈ marked a, x (i,i)) +
      ∑ i ∈ marked a, ∑ j ∈ marked a, x (i,j) :=
  rfl

theorem slack_congr_on_marked {n : ℕ} (a : Fin n → Bool) {x y : Pair n → ℝ}
    (eqs : ∀ i j, a i = true → a j = true → x (i,j) = y (i,j)) :
    slack a x = slack a y := by
  have diag : (∑ i ∈ marked a, x (i,i)) = ∑ i ∈ marked a, y (i,i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have active := (Finset.mem_filter.mp hi).2
    exact eqs i i active active
  have entries :
      (∑ i ∈ marked a, ∑ j ∈ marked a, x (i,j)) =
        ∑ i ∈ marked a, ∑ j ∈ marked a, y (i,j) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact eqs i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  rw [slack_sum, slack_sum, diag, entries]

private theorem marked_block {n k : ℕ} (part : Fin n → Fin k) (b : Fin k)
    (a : Fin n → Bool) :
    marked (blockMask part b a) = (marked a).filter (fun i => part i = b) := by
  ext i
  simp [marked, blockMask, Bool.and_eq_true]

/-- The full slack is the sum of local slacks plus the cross-block terms,
with one unit of constant slack counted once rather than once per block. -/
theorem slack_block_decomposition {n k : ℕ} (part : Fin n → Fin k)
    (a : Fin n → Bool) (x : Pair n → ℝ) :
    slack a x = (1-(k:ℝ)) + (∑ b : Fin k, slack (blockMask part b a) x) +
      ∑ i ∈ marked a, ∑ j ∈ (marked a).filter (fun j => part j ≠ part i), x (i,j) := by
  let A := marked a
  have diag :
      (∑ b : Fin k, ∑ i ∈ A.filter (fun i => part i = b), x (i,i)) =
        ∑ i ∈ A, x (i,i) :=
    Finset.sum_fiberwise A part (fun i => x (i,i))
  have entries :
      (∑ b : Fin k, ∑ i ∈ A.filter (fun i => part i = b),
        ∑ j ∈ A.filter (fun j => part j = b), x (i,j)) =
      ∑ i ∈ A, ∑ j ∈ A.filter (fun j => part j = part i), x (i,j) := by
    calc
      _ = ∑ b : Fin k, ∑ i ∈ A.filter (fun i => part i = b),
          ∑ j ∈ A.filter (fun j => part j = part i), x (i,j) := by
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := Finset.sum_fiberwise A part (fun i =>
        ∑ j ∈ A.filter (fun j => part j = part i), x (i,j))
  have totals :
      (∑ i ∈ A, ∑ j ∈ A, x (i,j)) =
        (∑ i ∈ A, ∑ j ∈ A.filter (fun j => part j = part i), x (i,j)) +
        (∑ i ∈ A, ∑ j ∈ A.filter (fun j => part j ≠ part i), x (i,j)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_filter_add_sum_filter_not A (fun j => part j = part i)
      (fun j => x (i,j))).symm
  have localSum :
      (∑ b : Fin k, slack (blockMask part b a) x) =
        (k:ℝ)-2*(∑ i ∈ A, x (i,i)) +
          ∑ i ∈ A, ∑ j ∈ A.filter (fun j => part j = part i), x (i,j) := by
    simp_rw [slack_sum, marked_block]
    change (∑ b : Fin k, (1-2*(∑ i ∈ A.filter (fun i => part i = b), x (i,i)) +
      ∑ i ∈ A.filter (fun i => part i = b),
        ∑ j ∈ A.filter (fun j => part j = b), x (i,j))) = _
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, diag, entries]
    simp
  rw [slack_sum, localSum]
  change 1-2*(∑ i ∈ A, x (i,i)) + (∑ i ∈ A, ∑ j ∈ A, x (i,j)) =
    (1-(k:ℝ)) + ((k:ℝ)-2*(∑ i ∈ A, x (i,i)) +
      (∑ i ∈ A, ∑ j ∈ A.filter (fun j => part j = part i), x (i,j))) +
      (∑ i ∈ A, ∑ j ∈ A.filter (fun j => part j ≠ part i), x (i,j))
  rw [totals]
  ring

theorem slack_lower_of_blocks {n k : ℕ} (part : Fin n → Fin k)
    (a : Fin n → Bool) (x : Pair n → ℝ)
    (nonneg : ∀ i j, part i ≠ part j → 0 ≤ x (i,j))
    (localSlack : ∀ b, 0 ≤ slack (blockMask part b a) x) :
    -((k:ℝ)-1) ≤ slack a x := by
  rw [slack_block_decomposition part]
  have localTotal : 0 ≤ ∑ b : Fin k, slack (blockMask part b a) x :=
    Finset.sum_nonneg fun b _ => localSlack b
  have crossTotal :
      0 ≤ ∑ i ∈ marked a, ∑ j ∈ (marked a).filter (fun j => part j ≠ part i), x (i,j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
      nonneg i j (Ne.symm (Finset.mem_filter.mp hj).2)
  linarith only [localTotal, crossTotal]

end PEqualNP.ResolutionCover.Polytope
