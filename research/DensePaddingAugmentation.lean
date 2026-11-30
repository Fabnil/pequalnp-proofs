import SubboardCovers

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple boardEmbedding incident perfectCNF perfect_iff_unique)

/-- A simple incidence path between two labels, measured by the number of
rows traversed. -/
def LabelPath (B : Finset Triple) (n : ℕ) (p q : Label) : Prop :=
  ∃ (rows : Fin n → Triple) (labels : Fin (n + 1) → Label),
    Function.Injective rows ∧ Function.Injective labels ∧
    labels 0 = p ∧ labels (Fin.last n) = q ∧
    ∀ j, rows j ∈ B ∧ rows j (labels j.castSucc).1 = (labels j.castSucc).2 ∧
      rows j (labels j.succ).1 = (labels j.succ).2

/-- The labels of a proposed new row are at least `h` traversed rows apart. -/
def FarLabels (B : Finset Triple) (h : ℕ) (r : Triple) : Prop :=
  ∀ i j : Fin 3, i ≠ j → ∀ n, n < h → ¬ LabelPath B n (i, r i) (j, r j)

/-- Removing a row from a simple incidence cycle leaves a short path between
the two distinct labels used on that row. -/
theorem noShort_insert_of_farLabels {B : Finset Triple} {h : ℕ} {r : Triple}
    (long : NoShort h B) (newRow : r ∉ B) (far : FarLabels B h r) :
    NoShort h (insert r B) := by
  classical
  intro l cap obstruction
  obtain ⟨e, a, rows, labels, cycle⟩ := obstruction
  by_cases visits : ∃ j, e j = r
  · obtain ⟨start, atStart⟩ := visits
    obtain ⟨other, different⟩ := exists_ne start
    have otherNe : e other ≠ r := fun h => different (rows (h.trans atStart.symm))
    have someOld : ∃ j, e j ∈ B :=
      ⟨other, (Finset.mem_insert.mp (cycle other).1).resolve_left otherNe⟩
    have notOld : e start ∉ B := fun mem => newRow (atStart ▸ mem)
    obtain ⟨n, run, left, right, size, simpleRun, starts, ends, next, inside, before, after,
      distinct⟩ := PEqualNP.Outside.L_meta_61145.CycleRun.extract (fun j => e j ∈ B)
        someOld ⟨start, notOld⟩
    have leftEq : e left = r := (Finset.mem_insert.mp (cycle left).1).resolve_right before
    have rightEq : e right = r := (Finset.mem_insert.mp (cycle right).1).resolve_right after
    let last := run (Fin.last n)
    have leftLabel : r (a left).1 = (a left).2 := leftEq ▸ (cycle left).2.1
    have rightLabel : r (a last).1 = (a last).2 := by
      rw [← rightEq, ← ends]
      exact (cycle last).2.2
    have banks : (a left).1 ≠ (a last).1 := by
      intro same
      apply distinct
      apply labels
      apply Prod.ext same
      rw [← leftLabel, ← rightLabel, same]
    let tape : Fin (n + 2) → Label := Fin.cases (a left) (fun j => a (run j))
    have leftOff (j : Fin (n + 1)) : left ≠ run j := by
      intro same
      exact before (same.symm ▸ inside j)
    have simpleTape : Function.Injective tape := by
      intro u v
      refine Fin.cases ?_ (fun u => ?_) u
      · refine Fin.cases (fun _ => rfl) (fun v => ?_) v
        intro same
        exact (leftOff v (labels (show a left = a (run v) from same))).elim
      · refine Fin.cases ?_ (fun v => ?_) v
        · intro same
          exact (leftOff u (labels (show a (run u) = a left from same)).symm).elim
        · intro same
          exact congrArg Fin.succ (simpleRun (labels (show a (run u) = a (run v) from same)))
    refine far (a left).1 (a last).1 banks (n + 1) (by omega)
      ⟨fun j => e (run j), tape, rows.comp simpleRun, simpleTape, ?_, ?_, ?_⟩
    · exact Prod.ext rfl leftLabel.symm
    · change a last = ((a last).1, r (a last).1)
      exact Prod.ext rfl rightLabel.symm
    · intro j
      refine ⟨inside j, ?_, ?_⟩
      · refine Fin.cases ?_ (fun u => ?_) j
        · change e (run 0) (a left).1 = (a left).2
          rw [← starts]
          exact (cycle left).2.2
        · change e (run u.succ) (a (run u.castSucc)).1 = (a (run u.castSucc)).2
          rw [← next u]
          exact (cycle (run u.castSucc)).2.2
      · exact (cycle (run j)).2.1
  · apply long l cap
    refine ⟨e, a, rows, labels, fun j => ⟨?_, (cycle j).2⟩⟩
    exact (Finset.mem_insert.mp (cycle j).1).resolve_left (fun eq => visits ⟨j, eq⟩)

/-- Adding a row formed from existing labels leaves the set of labels intact. -/
theorem incident_insert_iff_of_present {B : Finset Triple} {r : Triple}
    (present : ∀ i, incident B (i, r i)) (p : Label) :
    incident (insert r B) p ↔ incident B p := by
  constructor
  · rintro ⟨t, ht, atLabel⟩
    rcases Finset.mem_insert.mp ht with same | old
    · subst t
      rcases p with ⟨i, j⟩
      change r i = j at atLabel
      rw [← atLabel]
      exact present i
    · exact ⟨t, old, atLabel⟩
  · rintro ⟨t, old, atLabel⟩
    exact ⟨t, Finset.mem_insert_of_mem old, atLabel⟩

theorem image_insert_eq_of_present {B : Finset Triple} {r : Triple}
    (present : ∀ i, incident B (i, r i)) (i : Fin 3) :
    (insert r B).image (fun t => t i) = B.image (fun t => t i) := by
  ext j
  simpa only [Finset.mem_image, incident] using incident_insert_iff_of_present present (i, j)

/-- An existing perfect cover extends with the inserted row unselected. -/
theorem exists_insert_cover {B : Finset Triple} {r : Triple} {flags : ↥B → Bool}
    (newRow : r ∉ B) (present : ∀ i, incident B (i, r i))
    (valid : Satisfies flags (perfectCNF B)) :
    ∃ expanded : ↥(insert r B) → Bool, Satisfies expanded (perfectCNF (insert r B)) ∧
      (∀ t : ↥B, expanded (boardEmbedding (Finset.subset_insert r B) t) = flags t) ∧
      expanded ⟨r, Finset.mem_insert_self _ _⟩ = false := by
  classical
  let expanded (t : ↥(insert r B)) : Bool :=
    if old : t.val ∈ B then flags ⟨t.val, old⟩ else false
  have agree (t : ↥B) : expanded (boardEmbedding (Finset.subset_insert r B) t) = flags t := by
    change (if old : t.val ∈ B then flags ⟨t.val, old⟩ else false) = flags t
    rw [dite_eq_left t.property]
  refine ⟨expanded, (perfect_iff_unique _ _).mpr ?_, agree, dite_eq_right newRow⟩
  intro i j found
  obtain ⟨t, selected, unique⟩ := (perfect_iff_unique B flags).mp valid i j
    ((incident_insert_iff_of_present present (i, j)).mp found)
  refine ⟨boardEmbedding (Finset.subset_insert r B) t, ⟨selected.1, (agree t).trans selected.2⟩, ?_⟩
  intro u chosen
  have old : u.val ∈ B := by
    by_contra absent
    have off : expanded u = false := dite_eq_right absent
    exact Bool.noConfusion (off.symm.trans chosen.2)
  let uOld : ↥B := ⟨u.val, old⟩
  have chosenOld : flags uOld = true := (agree uOld).symm.trans chosen.2
  exact Subtype.ext (congrArg (fun t : ↥B => t.val) (unique uOld ⟨chosen.1, chosenOld⟩))

/-- The added row raises the degree by one only at its three labels. -/
theorem degree_insert_le_three {B : Finset Triple} {r : Triple}
    (newRow : r ∉ B) (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (spare : ∀ i, (degreeFiber B i (r i)).card ≤ 2) :
    ∀ i j, (degreeFiber (insert r B) i j).card ≤ 3 := by
  classical
  intro i j
  by_cases onLabel : r i = j
  · subst j
    have fiber : degreeFiber (insert r B) i (r i) = insert r (degreeFiber B i (r i)) := by
      ext t
      simp only [mem_degreeFiber, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | old, coord⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨old, coord⟩
      · rintro (rfl | ⟨old, coord⟩)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr old, coord⟩
    have absent : r ∉ degreeFiber B i (r i) := fun mem => newRow (mem_degreeFiber.mp mem).1
    rw [fiber, Finset.card_insert_of_notMem absent]
    exact Nat.succ_le_succ (spare i)
  · have fiber : degreeFiber (insert r B) i j = degreeFiber B i j := by
      ext t
      simp only [mem_degreeFiber, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | old, coord⟩
        · exact (onLabel coord).elim
        · exact ⟨old, coord⟩
      · rintro ⟨old, coord⟩
        exact ⟨Or.inr old, coord⟩
    rw [fiber]
    exact degree i j

/-- The row-entry states reached after exactly `n` row transitions. -/
def augmentationFrontier {State : Type} [DecidableEq State] (step : State → Finset State)
    (seeds : Finset State) : ℕ → Finset State
  | 0 => seeds
  | n + 1 => (augmentationFrontier step seeds n).biUnion step

/-- Bounding pairs of transitions by nine gives a base-three growth bound
even when a single transition can have four successors. -/
theorem augmentationFrontier_card_le {State : Type} [DecidableEq State]
    (step : State → Finset State) (seeds : Finset State) (seedCap : seeds.card ≤ 3)
    (stepCap : ∀ z, (step z).card ≤ 4) (pairCap : ∀ z, ((step z).biUnion step).card ≤ 9) :
    ∀ n, (augmentationFrontier step seeds n).card ≤ 4 * 3 ^ n := by
  have flatten (states : Finset State) : (states.biUnion step).biUnion step =
      states.biUnion (fun z => (step z).biUnion step) := by
    ext u
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨v, ⟨z, hz, hv⟩, hu⟩
      exact ⟨z, hz, v, hv, hu⟩
    · rintro ⟨z, hz, v, hv, hu⟩
      exact ⟨v, ⟨z, hz, hv⟩, hu⟩
  refine Nat.twoStepInduction ?_ ?_ (fun n first _ => ?_)
  · simpa [augmentationFrontier] using seedCap.trans (by decide : 3 ≤ 4)
  · change (seeds.biUnion step).card ≤ 4 * 3 ^ 1
    have one := Finset.card_biUnion_le_card_mul seeds step 4 (fun z _ => stepCap z)
    omega
  · calc
      (augmentationFrontier step seeds (n + 2)).card =
          ((augmentationFrontier step seeds n).biUnion (fun z => (step z).biUnion step)).card :=
        congrArg Finset.card (flatten (augmentationFrontier step seeds n))
      _ ≤ (augmentationFrontier step seeds n).card * 9 :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun z _ => pairCap z)
      _ ≤ (4 * 3 ^ n) * 9 := Nat.mul_le_mul_right 9 first
      _ = 4 * 3 ^ (n + 2) := by simp only [pow_add, show (3 : ℕ) ^ 2 = 9 by decide, mul_assoc]

/-- Labels reached by crossing at most `radius` rows, with the labels at
which the path can exit a row given by `exits`. -/
def augmentationLabelBall {State : Type} [DecidableEq State] (step : State → Finset State)
    (seeds : Finset State) (exits : State → Finset Label) (origin : Label) (radius : ℕ) :
    Finset Label :=
  insert origin ((Finset.range radius).biUnion fun n => (augmentationFrontier step seeds n).biUnion exits)

theorem augmentationLabelBall_card_le {State : Type} [DecidableEq State]
    (step : State → Finset State) (seeds : Finset State) (exits : State → Finset Label)
    (seedCap : seeds.card ≤ 3) (stepCap : ∀ z, (step z).card ≤ 4)
    (pairCap : ∀ z, ((step z).biUnion step).card ≤ 9) (exitCap : ∀ z, (exits z).card ≤ 2)
    (origin : Label) (radius : ℕ) : (augmentationLabelBall step seeds exits origin radius).card ≤
      4 * 3 ^ radius := by
  let layer (n : ℕ) := (augmentationFrontier step seeds n).biUnion exits
  have layerCap (n : ℕ) : (layer n).card ≤ 8 * 3 ^ n := calc
    _ ≤ (augmentationFrontier step seeds n).card * 2 :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun z _ => exitCap z)
    _ ≤ (4 * 3 ^ n) * 2 :=
      Nat.mul_le_mul_right 2 (augmentationFrontier_card_le step seeds seedCap stepCap pairCap n)
    _ = _ := by omega
  have totalCap (n : ℕ) : ((Finset.range n).biUnion layer).card + 4 ≤ 4 * 3 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, pow_succ]
      have unionCap := Finset.card_union_le (layer n) ((Finset.range n).biUnion layer)
      have lastCap := layerCap n
      omega
  change (insert origin ((Finset.range radius).biUnion layer)).card ≤ 4 * 3 ^ radius
  have insertCap := Finset.card_insert_le origin ((Finset.range radius).biUnion layer)
  have combined := totalCap radius
  omega

/-- An entry state records a row and the label through which the walk entered. -/
abbrev LabelEntry := Label × Triple

def ValidLabelEntry (B : Finset Triple) (z : LabelEntry) : Prop :=
  z.2 ∈ B ∧ z.2 z.1.1 = z.1.2

noncomputable def labelEntrySeeds (B : Finset Triple) (p : Label) : Finset LabelEntry :=
  (degreeFiber B p.1 p.2).image fun t => (p, t)

noncomputable def labelEntryExits (z : LabelEntry) : Finset Label :=
  (Finset.univ.erase z.1.1).image fun i : Fin 3 => (i, z.2 i)

theorem mem_labelEntryExits {z : LabelEntry} {p : Label} :
    p ∈ labelEntryExits z ↔ p.1 ≠ z.1.1 ∧ z.2 p.1 = p.2 := by
  classical
  unfold labelEntryExits
  constructor
  · intro hit
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hit
    exact ⟨(Finset.mem_erase.mp hi).1, rfl⟩
  · rintro ⟨different, label⟩
    exact Finset.mem_image.mpr ⟨p.1, Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩,
      Prod.ext rfl label⟩

noncomputable def labelEntryStep (B : Finset Triple) (z : LabelEntry) : Finset LabelEntry := by
  classical
  exact if ValidLabelEntry B z then (labelEntryExits z).biUnion fun p =>
    ((degreeFiber B p.1 p.2).erase z.2).image fun t => (p, t) else ∅

theorem labelEntryStep_mem {B : Finset Triple} {z : LabelEntry} {p : Label} {t : Triple}
    (source : ValidLabelEntry B z) (exits : p ∈ labelEntryExits z)
    (target : ValidLabelEntry B (p, t)) (other : t ≠ z.2) :
    (p, t) ∈ labelEntryStep B z := by
  classical
  rw [labelEntryStep, ite_eq_left source]
  exact Finset.mem_biUnion.mpr ⟨p, exits, Finset.mem_image.mpr
    ⟨t, Finset.mem_erase.mpr ⟨other, mem_degreeFiber.mpr target⟩, rfl⟩⟩

theorem labelEntryExits_card_le (z : LabelEntry) : (labelEntryExits z).card ≤ 2 :=
  Finset.card_image_le.trans (by simp [Finset.card_erase_of_mem (Finset.mem_univ z.1.1)])

theorem labelEntrySeeds_card_le {B : Finset Triple} (p : Label)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) : (labelEntrySeeds B p).card ≤ 3 :=
  Finset.card_image_le.trans (degree p.1 p.2)

theorem labelEntryStep_card_le {B : Finset Triple}
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (z : LabelEntry) :
    (labelEntryStep B z).card ≤ 4 := by
  classical
  by_cases legal : ValidLabelEntry B z
  · rw [labelEntryStep, ite_eq_left legal]
    refine (Finset.card_biUnion_le_card_mul _ _ 2 (fun p hp => ?_)).trans
      (Nat.mul_le_mul_right _ (labelEntryExits_card_le z))
    apply Finset.card_image_le.trans
    have found : z.2 ∈ degreeFiber B p.1 p.2 :=
      mem_degreeFiber.mpr ⟨legal.1, (mem_labelEntryExits.mp hp).2⟩
    have count := Finset.card_erase_add_one found
    have cap := degree p.1 p.2
    omega
  · simp [labelEntryStep, legal]

private theorem exit_of_two_labels {z : LabelEntry} (entry : z.2 z.1.1 = z.1.2) {p : Label}
    (exit : z.2 p.1 = p.2) (distinct : p ≠ z.1) : p ∈ labelEntryExits z := by
  apply mem_labelEntryExits.mpr
  refine ⟨fun same => distinct (Prod.ext same ?_), exit⟩
  rw [← entry, ← exit, same]

/-- A simple incidence path is contained in the ball obtained by the
nonbacktracking row-entry transition. -/
theorem labelPath_mem_augmentationLabelBall {B : Finset Triple} {n radius : ℕ} {p q : Label}
    (path : LabelPath B n p q) (size : n ≤ radius) :
    q ∈ augmentationLabelBall (labelEntryStep B) (labelEntrySeeds B p) labelEntryExits p radius := by
  classical
  obtain ⟨rows, labels, rowInjective, labelInjective, first, last, edges⟩ := path
  cases n with
  | zero =>
    have same : q = p := last.symm.trans first
    rw [same]
    simp [augmentationLabelBall]
  | succ n =>
    let state (j : Fin (n + 1)) : LabelEntry := (labels j.castSucc, rows j)
    have valid (j : Fin (n + 1)) : ValidLabelEntry B (state j) := ⟨(edges j).1, (edges j).2.1⟩
    have exits (j : Fin (n + 1)) : labels j.succ ∈ labelEntryExits (state j) :=
      exit_of_two_labels (valid j).2 (edges j).2.2
        (fun eq => (show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne (labelInjective eq.symm))
    have onFront (j : Fin (n + 1)) : (state j) ∈
        augmentationFrontier (labelEntryStep B) (labelEntrySeeds B p) j.val := by
      induction j using Fin.induction with
      | zero =>
        change (labels 0, rows 0) ∈ labelEntrySeeds B p
        rw [first]
        exact Finset.mem_image.mpr ⟨rows 0, mem_degreeFiber.mpr
          ⟨(edges 0).1, first ▸ (edges 0).2.1⟩, rfl⟩
      | succ j earlier =>
        change state j.succ ∈
          (augmentationFrontier (labelEntryStep B) (labelEntrySeeds B p) j.val).biUnion (labelEntryStep B)
        apply Finset.mem_biUnion.mpr
        refine ⟨state j.castSucc, earlier, labelEntryStep_mem (valid j.castSucc) ?_ (valid j.succ) ?_⟩
        · exact exits j.castSucc
        · exact fun eq => (show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne (rowInjective eq.symm)
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨n, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr ?_⟩
    refine ⟨state (Fin.last n), onFront (Fin.last n), ?_⟩
    rw [← last]
    exact exits (Fin.last n)

end PEqualNP.ResolutionCover.ConnectedGap
