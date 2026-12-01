import NearFischerCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

variable {n a b d g : ℕ}

/-- The two weight bounds determine the score comparison outside the band. -/
theorem scoreThreshold_eq_bandExtension (S : (Fin n → Bool) → ℕ)
    (lower : ∀ X, hammingWeight X-b ≤ S X) (upper : ∀ X, S X ≤ hammingWeight X+a)
    (k : ℕ) (width : a+b-1 ≤ d) :
    (fun X => decide (k ≤ S X)) = bandExtension (k-a) d (fun X => decide (k ≤ S X)) := by
  funext X
  have lo := lower X
  have hi := upper X
  by_cases below : hammingWeight X < k-a
  · rw [bandExtension_eq_of_below below]
    exact decide_eq_false (by omega)
  · by_cases above : k-a+d < hammingWeight X
    · rw [bandExtension_eq_of_above above]
      exact decide_eq_true (by omega)
    · rw [bandExtension_eq_of_inside ⟨by omega,by omega⟩]

theorem monotone_score_threshold_of_window_of_le (S : (Fin n → Bool) → ℕ)
    (mono : Monotone S) (lower : ∀ X, hammingWeight X-b ≤ S X)
    (upper : ∀ X, S X ≤ hammingWeight X+a) (k : ℕ) (width : a+b-1 ≤ d)
    (source : Cb (Fin n) g (fun X => decide (k ≤ S X))) :
    MonotoneComputes (bandGateBudget n d g) (fun X => decide (k ≤ S X)) := by
  apply monotone_compiles_padded_band source ?_ (scoreThreshold_eq_bandExtension S lower upper k width)
  intro X Y ordered
  apply Bool.le_iff_imp.mpr
  simp only [decide_eq_true_eq]
  exact fun yes => yes.trans (mono ordered)

/-- Width zero is allowed when both offsets vanish. -/
theorem monotone_score_threshold_of_window_sharp (S : (Fin n → Bool) → ℕ)
    (mono : Monotone S) (lower : ∀ X, hammingWeight X-b ≤ S X)
    (upper : ∀ X, S X ≤ hammingWeight X+a) (k : ℕ)
    (source : Cb (Fin n) g (fun X => decide (k ≤ S X))) :
    MonotoneComputes (bandGateBudget n (a+b-1) g) (fun X => decide (k ≤ S X)) :=
  monotone_score_threshold_of_window_of_le S mono lower upper k le_rfl source

theorem monotone_score_threshold_of_window (S : (Fin n → Bool) → ℕ)
    (mono : Monotone S) (lower : ∀ X, hammingWeight X-b ≤ S X)
    (upper : ∀ X, S X ≤ hammingWeight X+a) (k : ℕ)
    (source : Cb (Fin n) g (fun X => decide (k ≤ S X))) :
    MonotoneComputes (bandGateBudget n (a+b) g) (fun X => decide (k ≤ S X)) :=
  monotone_score_threshold_of_window_of_le S mono lower upper k (Nat.sub_le _ _) source

end PEqualNP.ResolutionCover.SliceComparator
