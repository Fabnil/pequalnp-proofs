import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SymmDiff

namespace PEqualNP.CircuitLowerBounds.ErasedCodeSupports

open scoped BigOperators symmDiff

variable {I : Type*} [DecidableEq I]

private theorem half_support (code : Finset (Finset I))
    (closed : ∀ a ∈ code, ∀ b ∈ code, a ∆ b ∈ code)
    (i : I) (w : Finset I) (hw : w ∈ code) (iw : i ∈ w) :
    2 * (code.filter (fun a => i ∈ a)).card = code.card := by
  have inv : Function.Involutive (fun a : Finset I => a ∆ w) :=
    fun a => symmDiff_symmDiff_cancel_right w a
  have preserv (a : Finset I) : a ∆ w ∈ code ↔ a ∈ code := by
    constructor
    · intro h
      simpa only [inv a] using closed (a ∆ w) h w hw
    · exact fun h => closed a h w hw
  have halves : (code.filter (fun a => i ∈ a)).card =
      (code.filter (fun a => i ∉ a)).card := by
    refine Finset.card_bijective (fun a => a ∆ w) inv.bijective ?_
    intro a
    simp only [Finset.mem_filter, preserv, Finset.mem_symmDiff, iw, not_true_eq_false,
      and_false, true_and, false_or, not_not]
  have total := Finset.card_filter_add_card_filter_not (s := code) (fun a => i ∈ a)
  omega

/-- A finite nonempty binary linear family of words of weight at most `t`
    involves at most `2*t` active coordinates. -/
theorem active_support_card_le (code : Finset (Finset I)) (nonempty : code.Nonempty)
    (closed : ∀ a ∈ code, ∀ b ∈ code, a ∆ b ∈ code)
    (t : ℕ) (bounded : ∀ s ∈ code, s.card ≤ t) :
    (code.biUnion id).card ≤ 2*t := by
  let active := code.biUnion id
  have count (i : I) (hi : i ∈ active) :
      2 * (code.filter (fun a => i ∈ a)).card = code.card := by
    obtain ⟨w, hw, iw⟩ := Finset.mem_biUnion.mp hi
    exact half_support code closed i w hw iw
  have exchange : (∑ i ∈ active, (code.filter (fun a => i ∈ a)).card) =
      ∑ a ∈ code, a.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    have hfilter : active.filter (fun i => i ∈ s) = s := by
      ext i
      rw [Finset.mem_filter]
      exact ⟨And.right, fun hi => ⟨Finset.mem_biUnion.mpr ⟨s, hs, hi⟩, hi⟩⟩
    rw [← Finset.card_filter, hfilter]
  apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr nonempty)
  change active.card * code.card ≤ (2*t) * code.card
  calc
    active.card * code.card = ∑ _ ∈ active, code.card := by simp
    _ = ∑ i ∈ active, 2 * (code.filter (fun a => i ∈ a)).card :=
      Finset.sum_congr rfl (fun i hi => (count i hi).symm)
    _ = 2 * (∑ a ∈ code, a.card) := by rw [← exchange, Finset.mul_sum]
    _ ≤ 2 * (∑ _ ∈ code, t) := Nat.mul_le_mul_left _ (Finset.sum_le_sum bounded)
    _ = (2*t) * code.card := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ac_rfl

/-- A weight gap makes the low-weight words a linear family and localizes all
    of their supports to at most twice the low-weight bound. -/
theorem low_weight_active_support_card_le (code : Finset (Finset I))
    (zero : ∅ ∈ code)
    (closed : ∀ a ∈ code, ∀ b ∈ code, a ∆ b ∈ code)
    (t d : ℕ) (gap_size : 2*t ≤ d) (gap : ∀ a ∈ code, a.card ≤ d → a.card ≤ t) :
    ((code.filter (fun a => a.card ≤ t)).biUnion id).card ≤ 2*t := by
  apply active_support_card_le
  · exact ⟨∅, Finset.mem_filter.mpr ⟨zero, by simp⟩⟩
  · intro a ha b hb
    obtain ⟨ha, hta⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, htb⟩ := Finset.mem_filter.mp hb
    have hcode := closed a ha b hb
    have hcard : (a ∆ b).card ≤ d :=
      ((Finset.card_le_card Finset.symmDiff_subset_union).trans
        (Finset.card_union_le a b)).trans (by omega)
    exact Finset.mem_filter.mpr ⟨hcode, gap _ hcode hcard⟩
  · exact fun a ha => (Finset.mem_filter.mp ha).2

end PEqualNP.CircuitLowerBounds.ErasedCodeSupports
