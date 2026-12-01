import EvenRailTarget

namespace PEqualNP.ResolutionCover.SliceComparator

variable {m L p : ℕ}

private theorem activate_adds_one (i : Fin L) (x y : LayeredWord m) (g : RailGroup m L p) :
    railProfile (layerBridgeWord p i x y) g ≤ railProfile (layerRailWord p i.castSucc x) g + 1 := by
  rcases g with ⟨j,k⟩ | j
  · simp only [railProfile_bridge_data,railProfile_state_data]
    split_ifs <;> omega
  · simp

private theorem retire_adds_one (i : Fin L) (x y : LayeredWord m) (g : RailGroup m L p) :
    railProfile (layerRailWord p i.succ y) g ≤ railProfile (layerBridgeWord p i x y) g + 1 := by
  rcases g with ⟨j,k⟩ | j
  · have next : i.castSucc < i.succ := by
      change i.val < i.val+1
      omega
    have noGap (lo : ¬ j < i.castSucc) (hi : j < i.succ) : j = i.castSucc := by
      apply Fin.ext
      change j.val = i.val
      change ¬ j.val < i.val at lo
      change j.val < i.val+1 at hi
      omega
    by_cases before : j < i.castSucc
    · simp [before,before.trans next]
    · by_cases same : j = i.castSucc
      · subst j
        simp [next]
      · have notBeforeNext : ¬ j < i.succ := fun h => same (noGap before h)
        simp [before,same,notBeforeNext]
  · simp

theorem evenRail_prefix (G : LayeredCutGraph m L) (p : ℕ) (positive : 0 < m) (depth : 0 < L)
    {x : LayeredWord m} (starts : G.start x = true) :
    ParityReach (evenRailTarget (p:=p) G) (fun _ => false) (layerRailWord (L:=L) p 0 x) := by
  have ordered : (fun _ => false) ≤ layerRailWord (L:=L) p 0 x := fun _ => Bool.false_le _
  apply parityReach_railFill ordered
  · rintro (⟨i,j⟩ | j)
    · simp; split <;> decide
    · simp
  · intro k within
    let s : RailStop m L p := (.inl false, ⟨k,Nat.lt_succ_of_le within⟩)
    apply onParity_evenRailTarget_of_template G _ s
    · exact railProfile_fill_congr rfl (railProfile_state_independent 0 x (fun _ => false)) k
    · exact layerRailLegal_prefix G p positive depth starts (railFill_upper ordered k)

theorem evenRail_suffix (G : LayeredCutGraph m L) (p : ℕ) (positive : 0 < m) (depth : 0 < L)
    {x : LayeredWord m} (finishes : G.finish x = true) :
    ParityReach (evenRailTarget (p:=p) G) (layerRailWord p (Fin.last L) x) (fun _ => true) := by
  have ordered : layerRailWord p (Fin.last L) x ≤ (fun _ => true) := fun _ => Bool.le_true _
  apply parityReach_railFill ordered
  · rintro (⟨i,j⟩ | j)
    · rcases lt_or_eq_of_le (Fin.le_last i) with earlier | last
      · simp [earlier]
      · simp [last]
    · simp
  · intro k within
    let s : RailStop m L p := (.inl true, ⟨k,Nat.lt_succ_of_le within⟩)
    apply onParity_evenRailTarget_of_template G _ s
    · exact railProfile_fill_congr (railProfile_state_independent _ x (fun _ => false)) rfl k
    · exact layerRailLegal_suffix G p positive depth finishes (railFill_lower ordered k)

theorem evenRail_edge (G : LayeredCutGraph m L) (p : ℕ) (positive : 0 < m) (i : Fin L)
    {x y : LayeredWord m} (edge : G.edge i x y = true)
    (starts : i.val = 0 → G.start x = true) (finishes : i.val+1 = L → G.finish y = true) :
    ParityReach (evenRailTarget (p:=p) G) (layerRailWord p i.castSucc x) (layerRailWord p i.succ y) := by
  have left := layerRailWord_le_bridge p i x y
  have right := layerBridgeWord_le_railWord p i x y
  have activate : ParityReach (evenRailTarget (p:=p) G)
      (layerRailWord p i.castSucc x) (layerBridgeWord p i x y) := by
    apply parityReach_railFill left (activate_adds_one i x y)
    intro k within
    let s : RailStop m L p := (.inr (.inl i), ⟨k,Nat.lt_succ_of_le within⟩)
    have lo := railFill_lower left k
    have hi := railFill_upper left k
    exact onParity_evenRailTarget_of_template G _ s
      (railProfile_fill_congr (railProfile_state_independent _ _ _) (railProfile_bridge_independent _ _ _ _ _) k)
      (layerRailLegal_between G p positive i edge starts finishes lo (hi.trans right) (Or.inl hi))
  have retire : ParityReach (evenRailTarget (p:=p) G)
      (layerBridgeWord p i x y) (layerRailWord p i.succ y) := by
    apply parityReach_railFill right (retire_adds_one i x y)
    intro k within
    let s : RailStop m L p := (.inr (.inr i), ⟨k,Nat.lt_succ_of_le within⟩)
    have lo := railFill_lower right k
    have hi := railFill_upper right k
    exact onParity_evenRailTarget_of_template G _ s
      (railProfile_fill_congr (railProfile_bridge_independent _ _ _ _ _) (railProfile_state_independent _ _ _) k)
      (layerRailLegal_between G p positive i edge starts finishes (left.trans lo) hi (Or.inr lo))
  exact activate.trans retire

end PEqualNP.ResolutionCover.SliceComparator
