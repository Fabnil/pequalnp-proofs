import ExactClockTarget
import PerTargetBridge

namespace PEqualNP.ResolutionCover.SliceComparator.ExactClock

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

variable {n K r s : ℕ} {h : (Fin n → Bool) → Bool}

/-- The clock at any data word labelled false uses at least K units of rank. -/
theorem rank_clock_gap (R : Word n (2*K-1) → ℕ) (mono : Monotone R)
    (drops : ∀ ⦃X Y⦄, X ≤ Y → target h X = true → target h Y = false → R X < R Y)
    (x : Fin n → Bool) (bit : h x = false) :
    R (pack x (fun _ => false)) + K ≤ R (pack x (fun _ => true)) := by
  let chain (w : ℕ) : Word n (2*K-1) := pack x (fun i => decide (i.val < w))
  have chain_mono : Monotone chain := by
    intro u v order
    apply pack_order le_rfl
    intro i
    exact Bool.le_iff_imp.mpr fun yes => decide_eq_true ((of_decide_eq_true yes).trans_le order)
  have chain_value {w : ℕ} (within : w ≤ 2*K-1) :
      target h (chain w) = decide (w % 2 = 0) := by
    have weight : hammingWeight (fun i : Fin (2*K-1) => decide (i.val < w)) = w := by
      simp only [hammingWeight, decide_eq_true_eq, Fin.card_filter_val_lt, Nat.min_eq_right within]
    change target h (pack x _) = _
    rw [target_pack, weight, bit]
    rcases Nat.mod_two_eq_zero_or_one w with even | odd
    · simp [even]
    · simp [odd]
  have count (i : ℕ) (within : i ≤ K) : R (chain 0) + i ≤ R (chain (2*i)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have before := ih (by omega : i ≤ K)
      have rise := drops (chain_mono (by omega : 2*i ≤ 2*i+1))
        ((chain_value (by omega : 2*i ≤ 2*K-1)).trans (decide_eq_true (by omega)))
        ((chain_value (by omega : 2*i+1 ≤ 2*K-1)).trans (decide_eq_false (by omega)))
      have next := mono (chain_mono (by omega : 2*i+1 ≤ 2*(i+1)))
      omega
  have base : chain 0 = pack x (fun _ => false) := by simp [chain]
  have full : chain (2*K) = pack x (fun _ => true) := by
    apply congrArg (pack x)
    funext i
    exact decide_eq_true (by have inside := i.isLt; omega)
  simpa only [base, full] using count K le_rfl

theorem rank_probe_positive_iff (h : (Fin n → Bool) → Bool) (bottom : h (fun _ => false) = false)
    (R : Word n (2*K-1) → ℕ) (mono : Monotone R) (cap : ∀ X, R X ≤ K)
    (drops : ∀ ⦃X Y⦄, X ≤ Y → target h X = true → target h Y = false → R X < R Y)
    (x : Fin n → Bool) :
    0 < R (pack x (fun _ => false)) ↔ h x = true := by
  cases bit : h x
  · have gap := rank_clock_gap R mono drops x bit
    have top : R (pack x (fun _ => true)) ≤ K := cap _
    have zero : R (pack x (fun _ => false)) = 0 := by omega
    simp [zero]
  · have order : pack (fun _ : Fin n => false) (fun _ : Fin (2*K-1) => false) ≤
        pack x (fun _ => false) :=
      pack_order (fun _ => Bool.false_le _) le_rfl
    have rise := drops order
      (by rw [target_pack]; simp [bottom, hammingWeight])
      (by rw [target_pack]; simp [bit, hammingWeight])
    exact ⟨fun _ => rfl, fun _ => (Nat.zero_le _).trans_lt rise⟩

theorem notTranscriptRank_probe_positive_iff (bottom : h (fun _ => false) = false)
    (C : Circuit) (fit : Admissible (n+(2*(2^r-1)-1)) s C) (limit : notCount C ≤ r)
    (correct : ∀ X : Word n (2*(2^r-1)-1), C.eval (input X) = target h X)
    (x : Fin n → Bool) :
    0 < notTranscriptRank (n+(2*(2^r-1)-1)) C (pack x (fun _ => false)) ↔ h x = true := by
  obtain ⟨mono,drops⟩ := notTranscriptRank_order C fit
  refine rank_probe_positive_iff h bottom _ mono (fun X => ?_) (fun X Y order one zero => ?_) x
  · have cap := (notTranscriptRank_lt C X).trans_le (Nat.pow_le_pow_right (by decide) limit)
    omega
  · exact drops order ((correct X).trans one) ((correct Y).trans zero)

/-- Even with an unrestricted size budget, the clock target requires at least r NOT gates. -/
theorem notCount_ge_of_exact_clock (bottom : h (fun _ => false) = false)
    (C : Circuit) (fit : Admissible (n+(2*(2^r-1)-1)) s C)
    (correct : ∀ X : Word n (2*(2^r-1)-1), C.eval (input X) = target h X) :
    r ≤ notCount C := by
  let x : Fin n → Bool := fun _ => false
  let R := notTranscriptRank (n+(2*(2^r-1)-1)) C
  obtain ⟨mono,drops⟩ := notTranscriptRank_order C fit
  have gap := rank_clock_gap (K := 2^r-1) R mono
    (fun X Y order one zero => drops order ((correct X).trans one) ((correct Y).trans zero))
    x bottom
  have cap : R (pack x (fun _ => true)) < 2^notCount C := notTranscriptRank_lt C _
  have positive : 0 < (2 : ℕ)^r := by positivity
  have enough : (2 : ℕ)^r ≤ 2^notCount C := by omega
  by_contra! smaller
  exact (not_lt_of_ge enough) (Nat.pow_lt_pow_right (by decide) smaller)

/-- An exact r-NOT circuit for the clock target projects to a monotone circuit for h. -/
theorem monotone_of_exact_clock (bottom : h (fun _ => false) = false)
    (compiled : NegationComputes s r (fun X : Word n (2*(2^r-1)-1) => target h X)) :
    MonotoneComputes (s+r) h := by
  obtain ⟨C,fit,limit,correct⟩ := compiled
  let ports : Fin (n+(2*(2^r-1)-1)) → Bool ⊕ Fin n :=
    Fin.addCases Sum.inr (fun _ => Sum.inl false)
  have agrees (x : Fin n → Bool) :
      rankProbePivot ports x = pack x (fun _ => false) := by
    funext i
    induction i using Fin.addCases <;> simp [rankProbePivot, ports, pack]
  have test := (rank_tests C fit 0).1.mono (Nat.add_le_add_left limit s)
  apply (test.rankProbe ports).congr
  intro x
  rw [agrees]
  apply Bool.eq_iff_iff.mpr
  change decide (0 < notTranscriptRank _ C (pack x (fun _ => false))) = true ↔ h x = true
  rw [decide_eq_true_eq]
  exact notTranscriptRank_probe_positive_iff bottom C fit limit correct x

end PEqualNP.ResolutionCover.SliceComparator.ExactClock
