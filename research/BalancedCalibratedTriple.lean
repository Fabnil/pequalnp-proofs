import BalancedLayeredCut
import VerifierCutComplexity
import EvenRailLifting
import EvenRailTargetCircuits

namespace PEqualNP.ResolutionCover.SliceComparator.LayeredCutGraph

open PEqualNP.Outside.L_lib_823 (Cb)

variable {m L p t e g : ℕ} (G : LayeredCutGraph m L)

def balancedTripleBudget (bound : ℕ → ℕ) (m L p t e g : ℕ) : ℕ :=
  let inputBudget := evenRailTargetBudget m L p g g e
  let layerBudget := iteratedIntervalBudget bound m L e (roundsForDepth L) g+1
  criticalCutThirdBudget (2*m*(L+1)+p) (2^t-1) inputBudget
    (evenRailCutGateBudget m L p inputBudget layerBudget)

/-- A separator budget for arbitrary disjoint verifier pairs bounds the
calibrated circuits for each safe even-rail target by midpoint induction. -/
theorem balancedEvenRailTriple_of_verifierBudget (bound : ℕ → ℕ)
    (oracle : HasVerifierSeparatorBudget bound) (positive : 0 < m) (even : m%2 = 0)
    (shape : 2*m*(L+1)+p+1 = 6*(2^t-1))
    (first : Cb (Fin m) g G.start) (last : Cb (Fin m) g G.finish)
    (edges : ∀ i : Fin L, Cb (Fin m ⊕ Fin m) e
      (fun X => G.edge i (X ∘ Sum.inl) (X ∘ Sum.inr))) (safe : ¬ G.HasFullPath) :
    PromisedThirdTriple (fun _ => True) (evenRailTarget (p:=p) G)
      (balancedTripleBudget bound m L p t e g) t := by
  obtain ⟨c,cut,compiled⟩ := G.layeredGraphCut_of_verifierBudget bound oracle first last edges safe
  exact evenRailTriple_of_layeredGraphCut positive even shape (evenRailTarget_bottom G positive)
    (fun _ => legal_of_evenRailTarget_true G) (cb_evenRailTarget G first last edges) cut compiled

theorem layeredGraphCut_of_twoEdgeBudget {bound : ℕ → ℕ} (mono : Monotone bound)
    (oracle : HasLayeredGraphCutBudget 2 bound)
    (first : Cb (Fin m) g G.start) (last : Cb (Fin m) g G.finish)
    (edges : ∀ i : Fin L, Cb (Fin m ⊕ Fin m) e
      (fun X => G.edge i (X ∘ Sum.inl) (X ∘ Sum.inr))) (safe : ¬ G.HasFullPath) :
    ∃ c, LayeredGraphCut G c ∧
      ∀ i, Cb (Fin m)
        (iteratedIntervalBudget (fun u => bound (13*u+6)+1) m L e (roundsForDepth L) g+1) (c i) :=
  G.layeredGraphCut_of_verifierBudget _
    (hasVerifierSeparatorBudget_of_twoEdgeCutBudget mono oracle) first last edges safe

end PEqualNP.ResolutionCover.SliceComparator.LayeredCutGraph
