import ParityLayerCut
import CalibratedTripleCut

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators

variable {n s t g : ℕ} {f : (Fin n → Bool) → Bool}

/-- At the critical arity, a calibrated triple supplies an ordinary
critical cut with a polynomial budget in the arity and sample size. -/
theorem criticalCut_of_promisedThirdTriple_total (shape : n+1 = 6*(2^t-1))
    (bottom : f (fun _ => false) = true) (approx : PromisedThirdTriple (fun _ => True) f s t) :
    ∃ c, CriticalCut f c ∧
      Cb (Fin n) (calibratedTripleCutBudget n s+hammingWeightThresholdBudget n+1) c := by
  classical
  obtain ⟨F,compiled,error,perfect⟩ := approx
  choose D fit limit correct using compiled
  have same (X : Fin n → Bool) :
      (∑ j, if (D j).eval (input X) = f X then 0 else (1/3 : ℝ)) =
        endpointError f F (fun _ => (1/3 : ℝ)) X := by
    unfold endpointError
    simp_rw [correct]
  exact exists_criticalCut_of_calibrated_uniform_third f D fit limit shape bottom
    (fun X => (same X).trans_le (error X trivial)) ((same _).trans perfect)

/-- The extraction and width-one compilation hold on all total
targets at the critical arity. -/
theorem promisedThirdTriple_total_iff_criticalCut (shape : n+1 = 6*(2^t-1))
    (bottom : f (fun _ => false) = true) (source : Cb (Fin n) g f) :
    (∃ s, PromisedThirdTriple (fun _ => True) f s t) ↔
      ∃ h c, CriticalCut f c ∧ Cb (Fin n) h c := by
  constructor
  · rintro ⟨s,triple⟩
    obtain ⟨c,valid,compiled⟩ := criticalCut_of_promisedThirdTriple_total shape bottom triple
    exact ⟨_,c,valid,compiled⟩
  · rintro ⟨h,c,valid,compiled⟩
    have positive : 0 < 2^t-1 := by omega
    have limit : 2^t-1+1 ≤ 2^t := by omega
    exact ⟨_,promisedThirdTriple_of_criticalCut positive limit shape bottom valid source compiled⟩

end PEqualNP.ResolutionCover.SliceComparator
