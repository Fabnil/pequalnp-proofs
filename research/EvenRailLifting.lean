import EvenParityCut
import EvenRailStep
import LayeredRailCutCircuits
import ParityLayerCut

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

variable {m L p t g a : ℕ} {G : LayeredCutGraph m L}
variable {f : LayerRailWord m L p → Bool}
variable {c : Fin (L+1) → LayeredWord m → Bool}

/-- Any graph cut extends to the parity graph of a target whose true
vertices obey the rail checks. -/
theorem criticalCut_of_even_layeredGraphCut (positive : 0 < m) (even : m%2 = 0)
    (oddArity : (2*m*(L+1)+p)%2 = 1)
    (legal : ∀ X, f X = true → layerRailLegal G X) (cut : LayeredGraphCut G c) :
    CriticalCut f (evenCutExtension f (layerRailCut c)) := by
  have rail : CriticalCut (layerRailTarget (p:=p) G) (layerRailCut c) :=
    criticalCut_of_layeredGraphCut positive cut
  apply evenCutExtension_valid oddArity rail.bottom
  · intro X predecessor _
    have evenCore : (2*m*(L+1))%2 = 0 := by
      rw [mul_assoc]
      omega
    have padding : 0 < p := by omega
    have coreEnd : railStateWeight m L < 2*m*(L+1) := railStateWeight_lt_next_bank positive
    have first : m ≤ railStateWeight m L := by unfold railStateWeight; omega
    have after : railStateWeight m L < hammingWeight X := by omega
    have notBefore : ¬hammingWeight X < m := by omega
    simp [layerRailCut,notBefore,after]
  · intro X Y ordered gap evenX labelX labelY
    exact layerRailCut_step_two positive even cut ordered gap evenX (legal X labelX) (legal Y labelY)

def evenRailCutGateBudget (m L p g a : ℕ) : ℕ :=
  evenCutExtensionBudget (2*m*(L+1)+p) g (layerRailCutGateBudget m L p a)

theorem cb_evenRailCut (positive : 0 < m) (source : Cb (Fin (2*m*(L+1)+p)) g f)
    (fits : ∀ i, Cb (Fin m) a (c i)) :
    Cb (Fin (2*m*(L+1)+p)) (evenRailCutGateBudget m L p g a)
      (evenCutExtension f (layerRailCut c)) :=
  cb_evenCutExtension source (cb_layerRailCut p positive fits)

/-- The ordinary graph cut compiles to a calibrated triple on the entire cube. -/
theorem evenRailTriple_of_layeredGraphCut (positive : 0 < m) (even : m%2 = 0)
    (shape : 2*m*(L+1)+p+1 = 6*(2^t-1)) (bottom : f (fun _ => false) = true)
    (legal : ∀ X, f X = true → layerRailLegal G X)
    (source : Cb (Fin (2*m*(L+1)+p)) g f) (cut : LayeredGraphCut G c)
    (fits : ∀ i, Cb (Fin m) a (c i)) :
    PromisedThirdTriple (fun _ => True) f
      (criticalCutThirdBudget (2*m*(L+1)+p) (2^t-1) g (evenRailCutGateBudget m L p g a)) t := by
  have odd : (2*m*(L+1)+p)%2 = 1 := by omega
  have nonzero : 0 < 2^t-1 := by omega
  have limit : 2^t-1+1 ≤ 2^t := by omega
  exact promisedThirdTriple_of_criticalCut nonzero limit shape bottom
    (criticalCut_of_even_layeredGraphCut positive even odd legal cut) source
    (cb_evenRailCut positive source fits)

end PEqualNP.ResolutionCover.SliceComparator
