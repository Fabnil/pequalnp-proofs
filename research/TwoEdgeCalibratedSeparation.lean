import TwoEdgeVerifierCut
import LayeredRailTriple
import TripleEndpoint

namespace PEqualNP.ResolutionCover.SliceComparator.TwoEdgeVerifierCut

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {n a b p t g h s : ℕ}

abbrev railArity (n a b p : ℕ) : ℕ := 2 * width n a b * (2 + 1) + p

def targetBudget (n a b p g h : ℕ) : ℕ :=
  layerRailTargetBudget (width n a b) 2 p 1 1 (edgeBudget n g h)

def tripleBudget (n a b p t g h s : ℕ) : ℕ :=
  criticalCutThirdBudget (railArity n a b p) (2^t - 1) (targetBudget n a b p g h)
    (layerRailCutGateBudget (width n a b) 2 p (max s 1))

def separatorBudget (n a b p s : ℕ) : ℕ :=
  width n a b + calibratedTripleCutBudget (railArity n a b p) s +
    hammingWeightThresholdBudget (railArity n a b p) + 8

theorem exists_critical_arity (n a b : ℕ) :
    ∃ p t, railArity n a b p + 1 = 6 * (2^t - 1) ∧
      railArity n a b p ≤ 12 * width n a b + 5 ∧ 2^t ≤ 2 * (width n a b + 1) := by
  obtain ⟨p, t, shape, small⟩ := CriticalPair.exists_triple_endpoint_padding (width n a b)
  refine ⟨p, t, ?_, ?_, ?_⟩
  · unfold railArity
    omega
  · unfold railArity
    omega
  · omega

variable (U : FiniteVerifier n a) (V : FiniteVerifier n b)

theorem cb_calibratedTarget
    (left : Cb (Fin n ⊕ Fin a) g (verifierCircuit U))
    (right : Cb (Fin n ⊕ Fin b) h (verifierCircuit V)) :
    Cb (Fin (railArity n a b p)) (targetBudget n a b p g h)
      (layerRailTarget (p := p) (graph U V)) :=
  cb_layerRailTarget (graph U V) (cb_graph_start U V) (cb_graph_finish U V)
    (cb_graph_edge U V left right)

/-- A separator supplies the invariant for a calibrated triple of the two-edge target. -/
theorem calibratedTriple_of_separator (positive : 0 < width n a b)
    (shape : railArity n a b p + 1 = 6 * (2^t - 1))
    (left : Cb (Fin n ⊕ Fin a) g (verifierCircuit U))
    (right : Cb (Fin n ⊕ Fin b) h (verifierCircuit V))
    {d : LayeredWord n → Bool} (separates : VerifierSeparator U V d) (source : Cb (Fin n) s d) :
    PromisedThirdTriple (fun _ => True) (layerRailTarget (p := p) (graph U V))
      (tripleBudget n a b p t g h s) t := by
  obtain ⟨c, cut, fits⟩ := compiled_separator_into_cut U V separates source
  exact layerRailTriple_of_layeredGraphCut positive shape (cb_graph_start U V)
    (cb_graph_finish U V) (cb_graph_edge U V left right) cut fits

/-- A calibrated triple on the whole cube determines an ordinary verifier separator. -/
theorem separator_of_calibratedTriple (positive : 0 < width n a b)
    (shape : railArity n a b p + 1 = 6 * (2^t - 1))
    (compiled : PromisedThirdTriple (fun _ => True) (layerRailTarget (p := p) (graph U V)) s t) :
    ∃ d, VerifierSeparator U V d ∧ Cb (Fin n) (separatorBudget n a b p s) d := by
  obtain ⟨c, cut, fits⟩ := layeredGraphCut_of_layerRailTriple (G := graph U V) positive (by decide)
    shape (cb_graph_start U V) (cb_graph_finish U V) compiled
  obtain ⟨d, separates, source⟩ := compiled_cut_into_separator U V cut (fits 1)
  exact ⟨d, separates, source.mono (by unfold separatorBudget railArity; omega)⟩

/-- Keep the verifier behaviour while giving the layered graph a nonempty state space of bits. -/
def padLeftVerifier : FiniteVerifier n (a + 1) :=
  fun x u => U x (fun i => u i.castSucc)

theorem padLeftVerifier_separator_iff {d : LayeredWord n → Bool} :
    VerifierSeparator (padLeftVerifier U) V d ↔ VerifierSeparator U V d := by
  constructor
  · intro padded
    refine ⟨fun x u accept => ?_, padded.2⟩
    let lift : LayeredWord (a + 1) := Fin.addCases u (fun _ : Fin 1 => false)
    have reads : (fun i : Fin a => lift i.castSucc) = u := by
      funext i
      change lift (i.castAdd 1) = u i
      simp [lift]
    exact padded.1 x lift (by simpa [padLeftVerifier, reads] using accept)
  · intro original
    exact ⟨fun x u accept => original.1 x (fun i => u i.castSucc) accept, original.2⟩

/-- A uniformly padded critical target for an arbitrary pair of finite verifiers. -/
theorem exists_total_calibrated_translation
    (left : Cb (Fin n ⊕ Fin a) g (verifierCircuit U))
    (right : Cb (Fin n ⊕ Fin b) h (verifierCircuit V)) :
    ∃ p t, railArity n (a + 1) b p + 1 = 6 * (2^t - 1) ∧
      railArity n (a + 1) b p ≤ 12 * width n (a + 1) b + 5 ∧
      2^t ≤ 2 * (width n (a + 1) b + 1) ∧
      Cb (Fin (railArity n (a + 1) b p)) (targetBudget n (a + 1) b p g h)
        (layerRailTarget (p := p) (graph (padLeftVerifier U) V)) ∧
      (∀ {d : LayeredWord n → Bool} {s}, VerifierSeparator U V d → Cb (Fin n) s d →
        PromisedThirdTriple (fun _ => True) (layerRailTarget (p := p) (graph (padLeftVerifier U) V))
          (tripleBudget n (a + 1) b p t g h s) t) ∧
      ∀ s, PromisedThirdTriple (fun _ => True)
        (layerRailTarget (p := p) (graph (padLeftVerifier U) V)) s t →
        ∃ d, VerifierSeparator U V d ∧ Cb (Fin n) (separatorBudget n (a + 1) b p s) d := by
  have leftFit : Cb (Fin n ⊕ Fin (a + 1)) g (verifierCircuit (padLeftVerifier U)) :=
    Cmp.sel (Sum.map id Fin.castSucc) left
  have positive : 0 < width n (a + 1) b := by unfold width; omega
  obtain ⟨p, t, shape, small, power⟩ := exists_critical_arity n (a + 1) b
  refine ⟨p, t, shape, small, power, cb_calibratedTarget _ _ leftFit right, ?_, ?_⟩
  · intro d s separates source
    exact calibratedTriple_of_separator _ _ positive shape leftFit right
      ((padLeftVerifier_separator_iff U V).mpr separates) source
  · intro s compiled
    obtain ⟨d, separates, source⟩ := separator_of_calibratedTriple _ _ positive shape compiled
    exact ⟨d, (padLeftVerifier_separator_iff U V).mp separates, source⟩

end PEqualNP.ResolutionCover.SliceComparator.TwoEdgeVerifierCut
