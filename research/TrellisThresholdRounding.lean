import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

open scoped BigOperators

namespace PEqualNP.ResolutionCover.SliceComparator.TrellisThresholdRounding

/-- Round an integer distance potential to a cut. The distance gain of each
arc is bounded by its length. Averaging over the thresholds bounds the number
of crossing arcs. -/
theorem exists_sparse_threshold {Vertex Arc : Type*} (arcs : Finset Arc)
    (tail head : Arc → Vertex) (distance : Vertex → ℕ) (length : Arc → ℕ)
    (scale : ℕ) (positive : 0 < scale)
    (triangle : ∀ e ∈ arcs, distance (head e) ≤ distance (tail e) + length e) :
    ∃ t < scale, scale * (arcs.filter
      (fun e => distance (tail e) ≤ t ∧ t < distance (head e))).card ≤
      ∑ e ∈ arcs, length e := by
  let cutCount := fun t => (arcs.filter
    (fun e => distance (tail e) ≤ t ∧ t < distance (head e))).card
  have total : ∑ t ∈ Finset.range scale, cutCount t ≤ ∑ e ∈ arcs, length e := by
    calc
      ∑ t ∈ Finset.range scale, cutCount t =
          ∑ e ∈ arcs, ((Finset.range scale).filter
            (fun t => distance (tail e) ≤ t ∧ t < distance (head e))).card := by
        simp only [cutCount, Finset.card_filter]
        exact Finset.sum_comm
      _ ≤ ∑ e ∈ arcs, length e := by
        apply Finset.sum_le_sum
        intro e he
        have subset : (Finset.range scale).filter
            (fun t => distance (tail e) ≤ t ∧ t < distance (head e)) ⊆
            Finset.Ico (distance (tail e)) (distance (head e)) := by
          intro t ht
          exact Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2
        refine (Finset.card_le_card subset).trans ?_
        rw [Nat.card_Ico]
        have bound := triangle e he
        omega
  have nonempty : (Finset.range scale).Nonempty := ⟨0, Finset.mem_range.mpr positive⟩
  obtain ⟨t, ht, smallest⟩ := (Finset.range scale).exists_min_image cutCount nonempty
  refine ⟨t, Finset.mem_range.mp ht, ?_⟩
  have compare : (∑ _ ∈ Finset.range scale, cutCount t) ≤
      ∑ u ∈ Finset.range scale, cutCount u := Finset.sum_le_sum smallest
  simpa [Finset.sum_const, nsmul_eq_mul, cutCount] using compare.trans total

/-- A path from below the threshold to above it has a crossing step. -/
theorem first_crossing (distance : ℕ → ℕ) (last t : ℕ)
    (at_start : distance 0 ≤ t) (at_end : t < distance last) :
    ∃ i < last, distance i ≤ t ∧ t < distance (i + 1) := by
  induction last with
  | zero => omega
  | succ last ih =>
    by_cases lower : distance last ≤ t
    · exact ⟨last, Nat.lt_succ_self last, lower, at_end⟩
    · obtain ⟨i, hi, step⟩ := ih (by omega)
      exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self last), step⟩

end PEqualNP.ResolutionCover.SliceComparator.TrellisThresholdRounding
