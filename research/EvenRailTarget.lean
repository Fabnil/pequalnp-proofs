import EvenRailProfiles
import LayeredRailPaths

namespace PEqualNP.ResolutionCover.SliceComparator

variable {m L p : ℕ}

/-- The four kinds of rail segment are the prefix, suffix, activation
before an edge, and retirement after an edge. -/
abbrev RailStop (m L p : ℕ) :=
  (Bool ⊕ (Fin L ⊕ Fin L)) × Fin ((L+1)*m+p+1)

def railTemplate (s : RailStop m L p) : LayerRailWord m L p :=
  let zero : LayeredWord m := fun _ => false
  match s.1 with
  | .inl false => railFill (fun _ => false) (layerRailWord p 0 zero) s.2.val
  | .inl true => railFill (layerRailWord p (Fin.last L) zero) (fun _ => true) s.2.val
  | .inr (.inl i) =>
    railFill (layerRailWord p i.castSucc zero) (layerBridgeWord p i zero zero) s.2.val
  | .inr (.inr i) =>
    railFill (layerBridgeWord p i zero zero) (layerRailWord p i.succ zero) s.2.val

noncomputable def evenRailShapeBit (X : LayerRailWord m L p) : Bool := by
  classical
  exact decide (∃ s : RailStop m L p, hammingWeight (railTemplate s)%2 = 0 ∧
    railProfile X = railProfile (railTemplate s))

/-- Keep even, shaped vertices that pass the rail checks. All odd
vertices agree with the alternating parity bit. -/
noncomputable def evenRailTarget (G : LayeredCutGraph m L) (X : LayerRailWord m L p) : Bool :=
  evenRailShapeBit X && layerRailTarget G X

theorem evenRailShapeBit_true_iff (X : LayerRailWord m L p) :
    evenRailShapeBit X = true ↔ ∃ s : RailStop m L p, hammingWeight (railTemplate s)%2 = 0 ∧
      railProfile X = railProfile (railTemplate s) := by
  classical
  simp [evenRailShapeBit]

theorem evenRailShapeBit_even {X : LayerRailWord m L p} (shape : evenRailShapeBit X = true) :
    hammingWeight X % 2 = 0 := by
  obtain ⟨s, even, matchProfile⟩ := (evenRailShapeBit_true_iff X).mp shape
  rwa [weight_eq_of_railProfile_eq matchProfile]

theorem legal_of_evenRailTarget_true (G : LayeredCutGraph m L) {X : LayerRailWord m L p}
    (label : evenRailTarget G X = true) : layerRailLegal G X := by
  simp only [evenRailTarget, Bool.and_eq_true] at label
  obtain ⟨shape, base⟩ := label
  apply (onParity_layerRailTarget_iff G X).mp
  simpa [OnParity, evenRailShapeBit_even shape] using base

theorem evenRailTarget_false_of_odd (G : LayeredCutGraph m L) {X : LayerRailWord m L p}
    (odd : hammingWeight X % 2 ≠ 0) : evenRailTarget G X = false := by
  have noShape : evenRailShapeBit X = false :=
    Bool.eq_false_iff.mpr (fun shape => odd (evenRailShapeBit_even shape))
  simp [evenRailTarget,noShape]

theorem onParity_evenRailTarget_of_template (G : LayeredCutGraph m L) (X : LayerRailWord m L p)
    (s : RailStop m L p) (matchProfile : railProfile X = railProfile (railTemplate s))
    (legal : layerRailLegal G X) : OnParity (evenRailTarget G) X := by
  by_cases even : hammingWeight X % 2 = 0
  · have shape : evenRailShapeBit X = true :=
      (evenRailShapeBit_true_iff X).mpr
        ⟨s, by rwa [← weight_eq_of_railProfile_eq matchProfile], matchProfile⟩
    simpa [OnParity, evenRailTarget, shape] using (onParity_layerRailTarget_iff G X).mpr legal
  · simp [OnParity, even, evenRailTarget_false_of_odd G even]

theorem evenRailTarget_bottom (G : LayeredCutGraph m L) (positive : 0 < m) :
    evenRailTarget (p:=p) G (fun _ => false) = true := by
  have shape : evenRailShapeBit (fun _ => false : LayerRailWord m L p) = true := by
    apply (evenRailShapeBit_true_iff _).mpr
    refine ⟨(.inl false,0), ?_, ?_⟩ <;> simp [railTemplate,hammingWeight]
  simp [evenRailTarget,shape,layerRailTarget_bottom G positive]

end PEqualNP.ResolutionCover.SliceComparator
