import LayeredRailTarget

namespace PEqualNP.ResolutionCover.SliceComparator

variable {m L : ℕ}

private theorem first_state_index (positive : 0 < m) {i : ℕ}
    (first : railStateWeight m i = m) : i = 0 :=
  (railStateWeight_strict positive).injective (first.trans (railStateWeight_zero m).symm)

private theorem first_state_lt_last (positive : 0 < m) (depth : 0 < L) :
    m < railStateWeight m L := by
  simpa only [railStateWeight_zero] using railStateWeight_strict positive depth

theorem layerRailLegal_state (G : LayeredCutGraph m L) (p : ℕ) (positive : 0 < m)
    (i : Fin (L+1)) (z : LayeredWord m)
    (starts : i.val = 0 → G.start z = true) (finishes : i.val = L → G.finish z = true) :
    layerRailLegal G (layerRailWord p i z) := by
  simp only [layerRailLegal,layerRailWord_at_stateWeight]
  refine ⟨?_,?_,?_,?_⟩
  · intro weight
    have val := first_state_index positive weight
    have index : i = 0 := Fin.ext val
    rw [← index,layerDecode_railWord]
    exact starts val
  · intro weight
    have val := (railStateWeight_strict positive).injective weight
    have index : i = Fin.last L := Fin.ext val
    rw [← index,layerDecode_railWord]
    exact finishes val
  · intro j _ _ live
    have index : j = i := Fin.ext (railBankLive_at_state positive live)
    rw [index]
    exact layerRailWord_oneHot p i z
  · intro j edge
    exact False.elim (railEdgeWeight_ne_state positive edge.symm)

/-- The entire prefix interval ending at an allowed first state is legal. -/
theorem layerRailLegal_prefix (G : LayeredCutGraph m L) (p : ℕ) (positive : 0 < m) (depth : 0 < L)
    {x : LayeredWord m} (starts : G.start x = true) {X : LayerRailWord m L p}
    (order : X ≤ layerRailWord p 0 x) : layerRailLegal G X := by
  have base : hammingWeight (layerRailWord (L:=L) p 0 x) = m := by
    rw [layerRailWord_at_stateWeight]
    exact railStateWeight_zero m
  have cap := (hammingWeight_mono order).trans_eq base
  by_cases first : hammingWeight X = m
  · have equal := eq_of_le_of_hammingWeight_eq order (first.trans base.symm)
    rw [equal]
    exact layerRailLegal_state G p positive 0 x (fun _ => starts) (fun eq => by change 0 = L at eq; omega)
  · have below : hammingWeight X < m := by omega
    refine ⟨by omega,?_,fun _ lower => by omega,?_⟩
    · have more := first_state_lt_last positive depth
      omega
    · intro i edge
      have before := railStateWeight_lt_edge (i:=i.val) positive
      have zero := railStateWeight_mono m (Nat.zero_le i.val)
      rw [railStateWeight_zero] at zero
      omega

/-- Every word from zero to an accepted first state admits the parity bit. -/
theorem layerRail_prefix (G : LayeredCutGraph m L) (p : ℕ) (positive : 0 < m) (depth : 0 < L)
    {x : LayeredWord m} (starts : G.start x = true) :
    ParityReach (layerRailTarget (p:=p) G) (fun _ => false) (layerRailWord (L:=L) p 0 x) :=
  parityReach_of_interval (fun _ => Bool.false_le _) (fun X _ order =>
    (onParity_layerRailTarget_iff G X).mpr (layerRailLegal_prefix G p positive depth starts order))

/-- The entire suffix interval starting at an allowed last state is legal. -/
theorem layerRailLegal_suffix (G : LayeredCutGraph m L) (p : ℕ) (positive : 0 < m) (depth : 0 < L)
    {x : LayeredWord m} (finishes : G.finish x = true) {X : LayerRailWord m L p}
    (order : layerRailWord p (Fin.last L) x ≤ X) : layerRailLegal G X := by
  have last : hammingWeight (layerRailWord p (Fin.last L) x) = railStateWeight m L :=
    layerRailWord_at_stateWeight p (Fin.last L) x
  have floor := last.symm.trans_le (hammingWeight_mono order)
  by_cases equalWeight : hammingWeight X = railStateWeight m L
  · have equal := eq_of_le_of_hammingWeight_eq order (last.trans equalWeight.symm)
    rw [← equal]
    exact layerRailLegal_state G p positive (Fin.last L) x (fun eq => by change L = 0 at eq; omega) (fun _ => finishes)
  · have more := first_state_lt_last positive depth
    refine ⟨by omega,by omega,fun _ _ upper => by omega,?_⟩
    intro i edge
    have bound := railEdgeWeight_le_last (m:=m) i
    omega

/-- Every word from an accepted last state to the top admits the parity bit. -/
theorem layerRail_suffix (G : LayeredCutGraph m L) (p : ℕ) (positive : 0 < m) (depth : 0 < L)
    {x : LayeredWord m} (finishes : G.finish x = true) :
    ParityReach (layerRailTarget (p:=p) G) (layerRailWord p (Fin.last L) x) (fun _ => true) :=
  parityReach_of_interval (fun _ => Bool.le_true _) (fun X order _ =>
    (onParity_layerRailTarget_iff G X).mpr (layerRailLegal_suffix G p positive depth finishes order))

/-- The union of the two comparable intervals through the bridge is legal. -/
theorem layerRailLegal_between (G : LayeredCutGraph m L) (p : ℕ) (positive : 0 < m)
    (i : Fin L) {x y : LayeredWord m} (edge : G.edge i x y = true)
    (starts : i.val = 0 → G.start x = true) (finishes : i.val+1 = L → G.finish y = true)
    {X : LayerRailWord m L p}
    (lower : layerRailWord p i.castSucc x ≤ X) (upper : X ≤ layerRailWord p i.succ y)
    (along : X ≤ layerBridgeWord p i x y ∨ layerBridgeWord p i x y ≤ X) : layerRailLegal G X := by
  let a := layerRailWord p i.castSucc x
  let b := layerRailWord p i.succ y
  let bridge := layerBridgeWord p i x y
  have aWeight : hammingWeight a = railStateWeight m i.val := layerRailWord_at_stateWeight p i.castSucc x
  have bWeight : hammingWeight b = railStateWeight m (i.val+1) := layerRailWord_at_stateWeight p i.succ y
  have bridgeWeight : hammingWeight bridge = railEdgeWeight m i.val := layerBridgeWord_at_edgeWeight p i x y
  have floor := aWeight.symm.trans_le (hammingWeight_mono lower)
  have cap := (hammingWeight_mono upper).trans_eq bWeight
  have bridge_eq (atBridge : hammingWeight X = railEdgeWeight m i.val) : X = bridge := by
    rcases along with lo | hi
    · exact eq_of_le_of_hammingWeight_eq lo (atBridge.trans bridgeWeight.symm)
    · exact (eq_of_le_of_hammingWeight_eq hi (bridgeWeight.trans atBridge.symm)).symm
  refine ⟨?_,?_,?_,?_⟩
  · intro first
    have firstLower := railStateWeight_mono m (Nat.zero_le i.val)
    rw [railStateWeight_zero] at firstLower
    have firstState : railStateWeight m i.val = m := by omega
    have val := first_state_index positive firstState
    have index : i.castSucc = 0 := Fin.ext val
    have canon : a = X := eq_of_le_of_hammingWeight_eq lower (aWeight.trans (firstState.trans first.symm))
    rw [← canon,← index]
    simpa only [a,layerDecode_railWord] using starts val
  · intro last
    have lastUpper : railStateWeight m (i.val+1) ≤ railStateWeight m L :=
      railStateWeight_mono m (Nat.succ_le_of_lt i.isLt)
    have lastState : railStateWeight m (i.val+1) = railStateWeight m L := by omega
    have val := (railStateWeight_strict positive).injective lastState
    have index : i.succ = Fin.last L := Fin.ext val
    have canon : X = b := eq_of_le_of_hammingWeight_eq upper (last.trans (lastState.symm.trans bWeight.symm))
    rw [canon,← index]
    simpa only [b,layerDecode_railWord] using finishes val
  · intro j _ _ live
    rcases lt_trichotomy (hammingWeight X) (railEdgeWeight m i.val) with before | atBridge | after
    · have within : (2*m)*i.val < hammingWeight X := by
        unfold railStateWeight at floor
        omega
      have index : j = i.castSucc := Fin.ext (railBankLive_of_inside within before live)
      have lo : X ≤ bridge := along.resolve_right (fun hi => by
        have bound := hammingWeight_mono hi
        rw [bridgeWeight] at bound
        omega)
      rw [index]
      exact layerOneHot_of_between i.castSucc lower lo
        (layerRailWord_oneHot _ _ _) (layerBridgeWord_oneHot_left _ _ _ _)
    · have atEdge : railBankLive m j.val (railEdgeWeight m i.val) := by rwa [atBridge] at live
      rw [bridge_eq atBridge]
      rcases railBankLive_at_edge positive atEdge with left | right
      · rw [show j = i.castSucc from Fin.ext left]
        exact layerBridgeWord_oneHot_left _ _ _ _
      · rw [show j = i.succ from Fin.ext right]
        exact layerBridgeWord_oneHot_right _ _ _ _
    · have within : (2*m)*(i.val+1) < hammingWeight X := after
      have stop := railStateWeight_lt_edge (i:=i.val+1) positive
      have index : j = i.succ := Fin.ext (railBankLive_of_inside within (cap.trans_lt stop) live)
      have hi : bridge ≤ X := along.resolve_left (fun lo => by
        have bound := hammingWeight_mono lo
        rw [bridgeWeight] at bound
        omega)
      rw [index]
      exact layerOneHot_of_between i.succ hi upper
        (layerBridgeWord_oneHot_right _ _ _ _) (layerRailWord_oneHot _ _ _)
  · intro j atEdge
    have val : j.val = i.val := railEdgeWeight_index_of_between positive (by omega) (by omega)
    have index : j = i := Fin.ext val
    subst j
    rw [bridge_eq atEdge]
    simpa only [bridge,layerDecode_bridge_left,layerDecode_bridge_right] using edge

/-- An accepted graph edge gives a parity path between the two state words. -/
theorem layerRail_edge (G : LayeredCutGraph m L) (p : ℕ) (positive : 0 < m) (i : Fin L)
    {x y : LayeredWord m} (edge : G.edge i x y = true)
    (starts : i.val = 0 → G.start x = true) (finishes : i.val+1 = L → G.finish y = true) :
    ParityReach (layerRailTarget (p:=p) G) (layerRailWord p i.castSucc x) (layerRailWord p i.succ y) := by
  have left := layerRailWord_le_bridge p i x y
  have right := layerBridgeWord_le_railWord p i x y
  have leftPath := parityReach_of_interval (f:=layerRailTarget G) left (fun X lo hi =>
    (onParity_layerRailTarget_iff G X).mpr
      (layerRailLegal_between G p positive i edge starts finishes lo (hi.trans right) (Or.inl hi)))
  have rightPath := parityReach_of_interval (f:=layerRailTarget G) right (fun X lo hi =>
    (onParity_layerRailTarget_iff G X).mpr
      (layerRailLegal_between G p positive i edge starts finishes (left.trans lo) hi (Or.inr lo)))
  exact leftPath.trans rightPath

end PEqualNP.ResolutionCover.SliceComparator
