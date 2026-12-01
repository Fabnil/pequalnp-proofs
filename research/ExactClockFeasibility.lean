import ExactClockTarget
import CompressedHeightCompiler

namespace PEqualNP.ResolutionCover.SliceComparator.ExactClock

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {n L r g : ℕ} {h : (Fin n → Bool) → Bool}

private def exactScore (h : (Fin n → Bool) → Bool) (X : Word n L) : ℕ :=
  hammingWeight (clock X) + 1 + (h (data X)).toNat

private theorem exactScore_parity (X : Word n L) :
    exactScore h X % 2 = (target h X).toNat := by
  rcases Nat.mod_two_eq_zero_or_one (hammingWeight (clock X)) with weight | weight <;>
    cases label : h (data X) <;> simp [target, exactScore, weight,label] <;> omega

private theorem exactScore_mono (hs : Monotone h) : Monotone (exactScore (L:=L) h) := by
  intro X Y order
  have clockLe := hammingWeight_mono (show clock X ≤ clock Y from fun i => order _)
  have labelLe := hs (show data X ≤ data Y from fun i => order _)
  have bits (a b : Bool) (le : a ≤ b) : a.toNat ≤ b.toNat := by
    cases a <;> cases b <;> simp_all [Bool.le_iff_imp]
  exact Nat.add_le_add (Nat.add_le_add_right clockLe 1) (bits _ _ labelLe)

private theorem weight_le {w : ℕ} (X : Fin w → Bool) : hammingWeight X ≤ w :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

private def thresholdBudget (L g : ℕ) : ℕ := 2*hammingWeightThresholdBudget L+g+2

private theorem cb_exactScore_threshold (source : Cb (Fin n) g h) (k : ℕ) :
    Cb (Fin (n+L)) (thresholdBudget L g) (fun X => decide (k ≤ exactScore h X)) := by
  have read : Cb (Fin (n+L)) g (fun X => h (data X)) :=
    Cmp.sel (fun i : Fin n => i.castAdd L) source
  have weight (j : ℕ) : Cb (Fin (n+L)) (hammingWeightThresholdBudget L)
      (fun X => decide (j ≤ hammingWeight (clock X))) :=
    Cmp.sel (fun i : Fin L => i.natAdd n) (cb_hammingWeight_threshold L j)
  have built := (weight (k-1)).or (read.and (weight (k-2)))
  apply (built.mono (by unfold thresholdBudget; omega)).congr
  intro X
  apply Bool.eq_iff_iff.mpr
  cases value : h (data X) <;> simp [exactScore,value]
  omega

/-- Exact computation at the asserted NOT budget is feasible. The
monotone compiler here uses the entire cube as its Hamming band. -/
theorem exact_clock_feasible (positive : 0 < r) (hs : Monotone h) (source : Cb (Fin n) g h) :
    ∃ s, NegationComputes s r (target (n:=n) (L:=2*(2^r-1)-1) h) := by
  let L := 2*(2^r-1)-1
  let S := exactScore (L:=L) h
  have range (X : Word n L) : S X < 2*2^r := by
    have powGe := Nat.pow_le_pow_right (by decide : 1 ≤ 2) positive
    have w := weight_le (clock X)
    have bit : (h (data X)).toNat ≤ 1 := by cases h (data X) <;> decide
    change hammingWeight (clock X) + 1 + (h (data X)).toNat < 2*2^r
    dsimp [L] at w
    omega
  have compiled (k : ℕ) : MonotoneComputes (bandGateBudget (n+L) (n+L) (thresholdBudget L g))
      (fun X : Word n L => decide (k ≤ S X)) := by
    apply monotone_compiles_padded_band (q:=0) (d:=n+L) (cb_exactScore_threshold (L:=L) source k)
    · intro X Y order
      apply Bool.le_iff_imp.mpr
      simp only [decide_eq_true_eq]
      exact fun yes => yes.trans (exactScore_mono hs order)
    · funext X
      have inside : OnHammingBand 0 (n+L) X := by
        exact ⟨Nat.zero_le _, by simpa using weight_le X⟩
      exact (bandExtension_eq_of_inside (f:=fun Y : Word n L => decide (k ≤ S Y)) inside).symm
  exact ⟨_,negation_compiles_of_score_thresholds S exactScore_parity range (by positivity)
    le_rfl (fun k _ _ => compiled k)⟩

end PEqualNP.ResolutionCover.SliceComparator.ExactClock
