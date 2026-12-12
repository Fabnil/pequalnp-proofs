import Mathlib

namespace BinaryOrderedCut

def run (steps : List (Bool → Bool)) (q : Bool) : Bool :=
  steps.foldl (fun state update => update state) q

def thresholdLabel (cutoff t : ℕ) (q : Bool) : Bool :=
  !q || decide (t < cutoff)

def Coherent (steps : List (Bool → Bool)) (label : ℕ → Bool → Bool) : Prop :=
  label 0 false = true ∧ label steps.length true = false ∧
  ∀ (i : Fin steps.length) q, label i.val q ≤ label (i.val + 1) (steps[i.val] q)

theorem monotone_update :
    ∀ f : Bool → Bool, Monotone f → f = id ∨ ∃ b, f = (fun _ => b) := by
  unfold Monotone
  decide

/-- The last reset gives a cutoff that suffices for an ordinary coherent cut
in every safe ordered two-state word. -/
theorem threshold_cut_exists (steps : List (Bool → Bool)) :
    (∀ f ∈ steps, Monotone f) → run steps false = false →
      ∃ cutoff ≤ steps.length, Coherent steps (thresholdLabel cutoff) := by
  refine List.reverseRecOn steps ?_ ?_
  · intro _ _
    exact ⟨0, Nat.zero_le _, by simp [Coherent, thresholdLabel]⟩
  · intro before update ih ordered safe
    have before_ordered : ∀ f ∈ before, Monotone f :=
      fun f hf => ordered f (List.mem_append_left _ hf)
    have update_ordered : Monotone update := ordered update (by simp)
    rcases monotone_update update update_ordered with idle | ⟨value, reset⟩
    · have before_safe : run before false = false := by
        simpa [run, List.foldl_append, idle] using safe
      obtain ⟨cutoff, bound, starts, ends, edges⟩ := ih before_ordered before_safe
      refine ⟨cutoff, by simpa using Nat.le_trans bound (Nat.le_succ before.length),
        starts, ?_, ?_⟩
      · have atEnd : ¬ (before ++ [update]).length < cutoff := by
          simp only [List.length_append, List.length_singleton]
          omega
        unfold thresholdLabel
        rw [decide_eq_false atEnd]
        decide
      · intro i q
        by_cases earlier : i.val < before.length
        · simpa [List.getElem_append_left earlier] using edges ⟨i.val, earlier⟩ q
        · have last : i.val = before.length := by
            have finite := i.isLt
            simp at finite
            omega
          have same : (before ++ [update])[i.val] = id := by
            rw [List.getElem_append_right (by omega)]
            simpa [last] using idle
          rw [same, id_eq]
          have left : ¬ i.val < cutoff := by omega
          have right : ¬ i.val + 1 < cutoff := by omega
          simp [thresholdLabel, left, right]
    · have zero : value = false := by simpa [run, List.foldl_append, reset] using safe
      refine ⟨(before ++ [update]).length, le_rfl, by simp [thresholdLabel],
        by simp [thresholdLabel], ?_⟩
      intro i q
      by_cases earlier : i.val + 1 < (before ++ [update]).length
      · have rightLabel : thresholdLabel (before ++ [update]).length
            (i.val + 1) ((before ++ [update])[i.val] q) = true := by
          unfold thresholdLabel
          rw [decide_eq_true earlier]
          simp
        rw [rightLabel]
        exact Bool.le_true _
      · have last : i.val = before.length := by
          have finite := i.isLt
          simp at finite earlier
          omega
        have same : (before ++ [update])[i.val] = (fun _ => false) := by
          rw [List.getElem_append_right (by omega)]
          simpa [last, zero] using reset
        simp [thresholdLabel, same]

/-- A binary address whose bits are literals satisfies this affine sum.
Its threshold cannot equal XOR on the four input words. -/
theorem threshold_does_not_read_xor (address : Bool → Bool → ℕ) (cutoff : ℕ)
    (affineSum :
      address true false + address false true = address false false + address true true) :
    ¬ ∀ x y, decide (address x y < cutoff) = (x ^^ y) := by
  intro reads
  have atTen : address true false < cutoff := of_decide_eq_true (reads true false)
  have atOne : address false true < cutoff := of_decide_eq_true (reads false true)
  have atZero : ¬ address false false < cutoff := of_decide_eq_false (reads false false)
  have atEleven : ¬ address true true < cutoff := of_decide_eq_false (reads true true)
  omega

end BinaryOrderedCut
