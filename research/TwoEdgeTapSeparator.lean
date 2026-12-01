import TwoEdgeVerifierCut
import EvenRailEmbedding
import WeightedThresholdTap

namespace PEqualNP.ResolutionCover.SliceComparator.TwoEdgeVerifierCut

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

variable {n a b p s t : ℕ} (U : FiniteVerifier n a) (V : FiniteVerifier n b)

private theorem middle_weight_even (even : width n a b % 2 = 0) :
    railStateWeight (width n a b) 1 % 2 = 0 := by
  rw [railStateWeight_form, Nat.mul_mod, even, Nat.mul_zero]

private theorem middle_probe_true (positive : 0 < width n a b) (even : width n a b % 2 = 0)
    (z : State n a b) :
    evenRailTarget (graph U V) (layerRailWord p (1 : Fin 3) z) = true := by
  let X := layerRailWord p (1 : Fin 3) z
  let i : Fin 2 := 1
  let stop : RailStop (width n a b) 2 p := (.inr (.inl i), 0)
  have profile : railProfile X = railProfile (railTemplate stop) := by
    change railProfile (layerRailWord p i.castSucc z) =
      railProfile (railFill (layerRailWord p i.castSucc (fun _ => false))
        (layerBridgeWord p i (fun _ => false) (fun _ => false)) 0)
    rw [railFill_zero]
    exact railProfile_state_independent i.castSucc z _
  have legal : layerRailLegal (graph U V) X :=
    layerRailLegal_state (graph U V) p positive 1 z (fun _ => rfl) (fun _ => rfl)
  have agrees := onParity_evenRailTarget_of_template (graph U V) X stop profile legal
  have weight : hammingWeight X = railStateWeight (width n a b) 1 :=
    layerRailWord_at_stateWeight p (1 : Fin 3) z
  simpa only [OnParity, weight, middle_weight_even even, decide_true] using agrees

/-- The exact separator reads the actual NOT transcripts at a single fixed-wiring probe. -/
theorem calibratedTriple_tap_separator (positive : 0 < width n a b) (even : width n a b % 2 = 0)
    (D : Fin 3 → Circuit) (shape : 2 * width n a b * 3 + p + 1 = 6 * (2^t - 1))
    (fit : ∀ j, Admissible (2 * width n a b * 3 + p) s (D j))
    (limit : ∀ j, notCount (D j) ≤ t)
    (errors : ∀ X, tripleErrorCount (evenRailTarget (p := p) (graph U V)) D X ≤ 1)
    (perfect : ∀ j, (D j).eval (input (fun _ : Fin (2 * width n a b * 3 + p) => false)) = true) :
    VerifierSeparator U V (fun z =>
      decide (railStateWeight (width n a b) 1 / 2 + 1 ≤
        tripleTranscriptSum D (layerRailWord p (1 : Fin 3) (pivot a b z)))) := by
  let f := evenRailTarget (p := p) (graph U V)
  have bottom : f (fun _ => false) = true := evenRailTarget_bottom _ positive
  have top : f (fun _ => true) = false :=
    evenRailTarget_false_of_odd (graph U V) (by simp [hammingWeight]; omega)
  have cut := calibratedTripleCut_valid f D fit limit shape bottom top errors perfect
  have readout := layeredGraphCut_of_evenRailTarget positive (by decide : 0 < 2) cut
  have separates := separatorOfCut_valid U V readout
  have read (z : LayeredWord n) :
      separatorOfCut (graphCutOfLayerRail (graph U V) (calibratedTripleCut f D)) z =
        decide (railStateWeight (width n a b) 1 / 2 + 1 ≤
          tripleTranscriptSum D (layerRailWord p (1 : Fin 3) (pivot a b z))) := by
    change calibratedTripleCut f D (layerRailWord p (1 : Fin 3) (pivot a b z)) = _
    exact criticalCutOfRank_sub_one_even_threshold (tripleTranscriptSum D) _
      (layerRailWord_at_stateWeight p (1 : Fin 3) (pivot a b z))
      (by rw [railStateWeight_form]; omega) (middle_weight_even even)
      (middle_probe_true U V positive even (pivot a b z))
  rw [← funext read]
  exact separates

end PEqualNP.ResolutionCover.SliceComparator.TwoEdgeVerifierCut
