import EvenRailEmbedding
import EvenRailTargetCircuits
import ParityWitnessGraphCut
import WeightedThresholdTap

namespace PEqualNP.ResolutionCover.SliceComparator.ParityWitnessGraph

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

variable {b p s t : ℕ}

noncomputable abbrev target (b p : ℕ) : LayerRailWord (width b) 6 p → Bool := evenRailTarget (graph b)

def probe (p : ℕ) (i : Fin 7) (x : LayeredWord b) : LayerRailWord (width b) 6 p :=
  layerRailWord p i (dataWord x)

theorem probe_weight (p : ℕ) (i : Fin 7) (x : LayeredWord b) :
    hammingWeight (probe p i x) = railStateWeight (width b) i.val :=
  layerRailWord_at_stateWeight p i (dataWord x)

private theorem stateWeightFacts (b : ℕ) (i : Fin 7) :
    0 < railStateWeight (width b) i.val ∧ railStateWeight (width b) i.val % 2 = 0 := by
  rw [railStateWeight_form]
  constructor
  · exact Nat.mul_pos (by omega) (by rw [width_eq]; omega)
  · rw [Nat.mul_mod, width_eq]
    have even : (4*b+2)%2 = 0 := by omega
    simp [even]

theorem probe_label (i : Fin 6) (x : LayeredWord b) : target b p (probe p i.castSucc x) = true := by
  let X := probe p i.castSucc x
  let stop : RailStop (width b) 6 p := (.inr (.inl i),0)
  have same : railProfile X = railProfile (railTemplate stop) := by
    simp only [X, probe]
    change railProfile (layerRailWord p i.castSucc (dataWord x)) =
      railProfile (railFill (layerRailWord p i.castSucc (fun _ => false))
        (layerBridgeWord p i (fun _ => false) (fun _ => false)) 0)
    rw [railFill_zero]
    exact railProfile_state_independent i.castSucc _ _
  have legal : layerRailLegal (graph b) X :=
    layerRailLegal_state (graph b) p (by rw [width_eq]; omega) i.castSucc (dataWord x)
      (fun _ => rfl) (fun _ => rfl)
  have agrees := onParity_evenRailTarget_of_template (graph b) X stop same legal
  simpa only [OnParity, X, probe_weight, (stateWeightFacts b i.castSucc).2, decide_true] using agrees

theorem cut_even_on_raw_probe {d : LayerRailWord (width b) 6 p → Bool}
    (cut : CriticalCut (target b p) d) :
    ∃ i : Fin 7, (i = 2 ∨ i = 4) ∧ ∀ x : LayeredWord b, d (probe p i x) = even x := by
  have valid := layeredGraphCut_of_evenRailTarget (G:=graph b) (by rw [width_eq]; omega)
    (by decide : 0 < 6) cut
  obtain ⟨i,choice,read⟩ := cut_even_on_data_layer valid
  refine ⟨i,choice,?_⟩
  intro x
  rcases choice with rfl | rfl <;> simpa [graphCutOfLayerRail,probe] using read x

/-- Any calibrated triple supplies an exact parity threshold of the sum
of its actual NOT-input ranks on one of the two canonical probe layers. -/
theorem calibratedTriple_parity_threshold (D : Fin 3 → Circuit)
    (shape : 2*width b*7+p+1 = 6*(2^t-1))
    (fit : ∀ j, Admissible (2*width b*7+p) s (D j)) (limit : ∀ j, notCount (D j) ≤ t)
    (errors : ∀ X, tripleErrorCount (target b p) D X ≤ 1)
    (perfect : ∀ j, (D j).eval (input (fun _ : Fin (2*width b*7+p) => false)) = true) :
    ∃ i : Fin 7, (i = 2 ∨ i = 4) ∧ ∀ x : LayeredWord b,
      even x = decide (railStateWeight (width b) i.val / 2 + 1 ≤ tripleTranscriptSum D (probe p i x)) := by
  have bottom := evenRailTarget_bottom (p:=p) (graph b) (by rw [width_eq]; omega)
  have top : target b p (fun _ => true) = false :=
    evenRailTarget_false_of_odd (graph b) (by simp [hammingWeight]; omega)
  have cut := calibratedTripleCut_valid (target b p) D fit limit shape bottom top errors perfect
  obtain ⟨i,choice,read⟩ := cut_even_on_raw_probe cut
  refine ⟨i,choice,?_⟩
  intro x
  have label : target b p (probe p i x) = true := by
    rcases choice with rfl | rfl
    · exact probe_label (2 : Fin 6) x
    · exact probe_label (4 : Fin 6) x
  have facts := stateWeightFacts b i
  rw [← read x]
  exact criticalCutOfRank_sub_one_even_threshold (tripleTranscriptSum D) _
    (probe_weight p i x) facts.1 facts.2 label

def tripleBudget (b p t : ℕ) : ℕ :=
  let m := width b
  let g := evenRailTargetBudget m 6 p 1 1 (edgeGateBudget b)
  criticalCutThirdBudget (2*m*7+p) (2^t-1) g (evenRailCutGateBudget m 6 p g (4*b+2))

theorem evenTarget_has_calibrated_triple (shape : 2*width b*7+p+1 = 6*(2^t-1)) :
    PromisedThirdTriple (fun _ => True) (target b p) (tripleBudget b p t) t :=
  evenRailTriple_of_layeredGraphCut (G:=graph b) (by rw [width_eq]; omega) (by rw [width_eq]; omega)
    shape (evenRailTarget_bottom (graph b) (by rw [width_eq]; omega))
    (fun _ => legal_of_evenRailTarget_true (graph b)) (cb_evenTarget b p)
    (explicitCut_valid b) (cb_explicitCut b)

theorem exists_critical_evenTarget (b : ℕ) :
    ∃ p t, 2*width b*7+p+1 = 6*(2^t-1) ∧ 2*width b*7+p ≤ 4*width b*7+5 ∧
      PromisedThirdTriple (fun _ => True) (target b p) (tripleBudget b p t) t := by
  obtain ⟨p,t,shape,bound⟩ := exists_layerRail_critical_padding (width b) 6
  exact ⟨p,t,shape,bound,evenTarget_has_calibrated_triple shape⟩

end PEqualNP.ResolutionCover.SliceComparator.ParityWitnessGraph
