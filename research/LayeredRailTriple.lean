import LayeredRailCutCircuits
import LayeredRailTargetCircuits
import ParityCutEquivalence

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

variable {m L p t a g h e s : ℕ} {G : LayeredCutGraph m L}

/-- A polynomial-size inductive invariant compiles to the calibrated
triple at the critical arity. -/
theorem layerRailTriple_of_layeredGraphCut (positive : 0 < m)
    (shape : 2*m*(L+1)+p+1 = 6*(2^t-1))
    (start : Cb (Fin m) g G.start) (finish : Cb (Fin m) h G.finish)
    (edges : ∀ i : Fin L, Cb (Fin m ⊕ Fin m) e
      (fun X => G.edge i (X ∘ Sum.inl) (X ∘ Sum.inr)))
    {c : Fin (L+1) → LayeredWord m → Bool} (cut : LayeredGraphCut G c)
    (fits : ∀ i, Cb (Fin m) a (c i)) :
    PromisedThirdTriple (fun _ => True) (layerRailTarget (p:=p) G)
      (criticalCutThirdBudget (2*m*(L+1)+p) (2^t-1)
        (layerRailTargetBudget m L p g h e) (layerRailCutGateBudget m L p a)) t := by
  have nonzero : 0 < 2^t-1 := by omega
  have enough : 2^t-1+1 ≤ 2^t := by omega
  exact promisedThirdTriple_of_criticalCut nonzero enough shape (layerRailTarget_bottom G positive)
    (criticalCut_of_layeredGraphCut positive cut) (cb_layerRailTarget G start finish edges)
    (cb_layerRailCut p positive fits)

/-- Restrict any calibrated triple's extracted cut to obtain small
ordinary circuits for the graph invariant. -/
theorem layeredGraphCut_of_layerRailTriple (positive : 0 < m) (depth : 0 < L)
    (shape : 2*m*(L+1)+p+1 = 6*(2^t-1))
    (start : Cb (Fin m) g G.start) (finish : Cb (Fin m) h G.finish)
    (compiled : PromisedThirdTriple (fun _ => True) (layerRailTarget (p:=p) G) s t) :
    ∃ c, LayeredGraphCut G c ∧ ∀ i, Cb (Fin m)
      (m+2+(calibratedTripleCutBudget (2*m*(L+1)+p) s+
        hammingWeightThresholdBudget (2*m*(L+1)+p)+1)+g+h+2) (c i) := by
  obtain ⟨d,valid,fits⟩ := criticalCut_of_promisedThirdTriple_total shape
    (layerRailTarget_bottom G positive) compiled
  exact ⟨_,layeredGraphCut_of_criticalCut positive depth valid,
    cb_graphCutOfLayerRail G p fits start finish⟩

end PEqualNP.ResolutionCover.SliceComparator
