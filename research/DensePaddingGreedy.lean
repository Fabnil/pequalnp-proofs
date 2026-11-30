import DensePaddingBallGrowth

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple incident perfectCNF boardEmbedding)

theorem LabelPath.symm {B : Finset Triple} {n : ℕ} {p q : Label}
    (path : LabelPath B n p q) : LabelPath B n q p := by
  obtain ⟨rows, labels, rowsInj, labelsInj, first, last, atRow⟩ := path
  refine ⟨fun j => rows j.rev, fun j => labels j.rev, rowsInj.comp Fin.rev_injective,
    labelsInj.comp Fin.rev_injective, ?_, ?_, ?_⟩
  · simpa only [Fin.rev_zero] using last
  · simpa only [Fin.rev_last] using first
  · intro j
    refine ⟨(atRow j.rev).1, ?_, ?_⟩
    · simpa only [Fin.rev_castSucc] using (atRow j.rev).2.2
    · simpa only [Fin.rev_succ] using (atRow j.rev).2.1

private theorem labelPath_one_row {B : Finset Triple} {t : Triple} (mem : t ∈ B)
    {i j : Fin 3} (different : i ≠ j) : LabelPath B 1 (i, t i) (j, t j) := by
  let labels : Fin 2 → Label := ![(i, t i), (j, t j)]
  refine ⟨fun _ => t, labels, fun _ _ _ => Subsingleton.elim _ _, ?_, rfl, rfl, ?_⟩
  · intro a b same
    fin_cases a <;> fin_cases b
    · rfl
    · exact (different (congrArg Prod.fst same)).elim
    · exact (different (congrArg Prod.fst same).symm).elim
    · rfl
  · intro a
    fin_cases a
    exact ⟨mem, rfl, rfl⟩

private noncomputable def touchedRows (B D : Finset Triple) : Finset Triple := by
  classical
  exact (D \ B).biUnion fun t => Finset.univ.biUnion fun i : Fin 3 => degreeFiber B i (t i)

private theorem touchedRows_card_le {B D : Finset Triple}
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 2) :
    (touchedRows B D).card ≤ 6 * (D \ B).card := by
  classical
  unfold touchedRows
  rw [mul_comm]
  apply Finset.card_biUnion_le_card_mul
  intro t _
  calc
    _ ≤ (Finset.univ : Finset (Fin 3)).card * 2 :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => degree i (t i))
    _ = 6 := by simp

private theorem mem_touchedRows {B D : Finset Triple} {t : Triple} (old : t ∈ B)
    {i : Fin 3} (aug : AugmentedLabel B D (i, t i)) : t ∈ touchedRows B D := by
  classical
  obtain ⟨u, hit, added⟩ := aug
  obtain ⟨present, equal⟩ := mem_degreeFiber.mp hit
  unfold touchedRows
  exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_sdiff.mpr ⟨present, added⟩,
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, mem_degreeFiber.mpr ⟨old, equal.symm⟩⟩⟩

private noncomputable def paddingBall (D : Finset Triple) (r : ℕ) (p : Label) : Finset Label :=
  augmentationLabelBall (labelEntryStep D) (labelEntrySeeds D p) labelEntryExits p (2 * r)

private theorem choose_padding_label {B D : Finset Triple} {m r : ℕ}
    (layout : SparseLabelAugmentation B D) (degree : ∀ i j, (degreeFiber B i j).card ≤ 2)
    (added : (D \ B).card = m) (previous : Finset Label) (few : previous.card ≤ 2)
    (i : Fin 3) (pool : Finset ℕ) (room : 6 * m + 6 * 12 ^ r < pool.card) :
    ∃ j, j ∈ pool ∧
      (∀ t ∈ B, t i = j → ∀ k, ¬ AugmentedLabel B D (k, t k)) ∧
      ∀ p ∈ previous, (i, j) ∉ paddingBall D r p := by
  classical
  let touched := (touchedRows B D).image fun t => t i
  let near := previous.biUnion fun p => (paddingBall D r p).image Prod.snd
  have touchedCap : touched.card ≤ 6 * m := by
    rw [← added]
    exact Finset.card_image_le.trans (touchedRows_card_le degree)
  have nearCap : near.card ≤ 6 * 12 ^ r := calc
    _ ≤ previous.card * (3 * 12 ^ r) := Finset.card_biUnion_le_card_mul _ _ _
      (fun p _ => Finset.card_image_le.trans (augmentationLabelBall_even_card_le layout p r))
    _ ≤ 2 * (3 * 12 ^ r) := Nat.mul_le_mul_right _ few
    _ = _ := by omega
  have possible : ∃ j ∈ pool, j ∉ touched ∪ near := by
    by_contra missing
    have sub : pool ⊆ touched ∪ near := by
      intro j present
      by_contra outside
      exact missing ⟨j, present, outside⟩
    have small := (Finset.card_le_card sub).trans
      ((Finset.card_union_le touched near).trans (Nat.add_le_add touchedCap nearCap))
    exact (not_le_of_gt room) small
  obtain ⟨j, present, available⟩ := possible
  refine ⟨j, present, ?_, ?_⟩
  · intro t old equal k aug
    apply available
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, mem_touchedRows old aug, equal⟩)
  · intro p earlier nearby
    apply available
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, earlier,
      Finset.mem_image.mpr ⟨(i, j), nearby, rfl⟩⟩)

private theorem augmentedLabel_insert_iff {B D : Finset Triple} {t : Triple}
    (new : t ∉ B) (p : Label) :
    AugmentedLabel B (insert t D) p ↔ AugmentedLabel B D p ∨ t p.1 = p.2 := by
  classical
  constructor
  · rintro ⟨u, hit, outside⟩
    obtain ⟨present, label⟩ := mem_degreeFiber.mp hit
    rcases Finset.mem_insert.mp present with equal | prior
    · exact Or.inr (equal ▸ label)
    · exact Or.inl ⟨u, mem_degreeFiber.mpr ⟨prior, label⟩, outside⟩
  · rintro (⟨u, hit, outside⟩ | label)
    · obtain ⟨prior, equal⟩ := mem_degreeFiber.mp hit
      exact ⟨u, mem_degreeFiber.mpr ⟨Finset.mem_insert_of_mem prior, equal⟩, outside⟩
    · exact ⟨t, mem_degreeFiber.mpr ⟨Finset.mem_insert_self _ _, label⟩, new⟩

private theorem insert_layout {B D : Finset Triple} {t : Triple} (layout : SparseLabelAugmentation B D)
    (fresh : t ∉ D) (clear : ∀ i, ¬ AugmentedLabel B D (i, t i))
    (untouched : ∀ i u, u ∈ B → u i = t i → ∀ j, ¬ AugmentedLabel B D (j, u j))
    (oneLabel : ∀ u ∈ B, ∀ i j : Fin 3, u i = t i → u j = t j → i = j) :
    SparseLabelAugmentation B (insert t D) := by
  classical
  have new : t ∉ B := fun prior => fresh (layout.subset prior)
  refine ⟨layout.subset.trans (Finset.subset_insert _ _), degree_insert_le_three fresh layout.degree
    (fun i => layout.unaugmentedDegree i (t i) (clear i)), ?_, ?_, ?_⟩
  · intro u old i j hitI hitJ
    rcases (augmentedLabel_insert_iff new (i, u i)).mp hitI with beforeI | fromI
    · rcases (augmentedLabel_insert_iff new (j, u j)).mp hitJ with beforeJ | fromJ
      · exact layout.oldAugmented u old i j beforeI beforeJ
      · exact (untouched j u old fromJ.symm i beforeI).elim
    · rcases (augmentedLabel_insert_iff new (j, u j)).mp hitJ with beforeJ | fromJ
      · exact (untouched i u old fromI.symm j beforeJ).elim
      · exact oneLabel u old i j fromI.symm fromJ.symm
  · intro i j u v hitU hitV outsideU outsideV
    obtain ⟨memU, coordU⟩ := mem_degreeFiber.mp hitU
    obtain ⟨memV, coordV⟩ := mem_degreeFiber.mp hitV
    rcases Finset.mem_insert.mp memU with newU | priorU
    · subst u
      rcases Finset.mem_insert.mp memV with newV | priorV
      · exact newV.symm
      · exact (clear i ⟨v, mem_degreeFiber.mpr ⟨priorV, coordV.trans coordU.symm⟩, outsideV⟩).elim
    · rcases Finset.mem_insert.mp memV with newV | priorV
      · subst v
        exact (clear i ⟨u, mem_degreeFiber.mpr ⟨priorU, coordU.trans coordV.symm⟩, outsideU⟩).elim
      · exact layout.oneNew i j u v (mem_degreeFiber.mpr ⟨priorU, coordU⟩)
          (mem_degreeFiber.mpr ⟨priorV, coordV⟩) outsideU outsideV
  · intro i j absent
    have decideNew := augmentedLabel_insert_iff (D := D) new (i, j)
    have sub : degreeFiber (insert t D) i j ⊆ degreeFiber D i j := by
      intro u hit
      obtain ⟨mem, coord⟩ := mem_degreeFiber.mp hit
      rcases Finset.mem_insert.mp mem with equal | before
      · exact (absent (decideNew.mpr (Or.inr (equal ▸ coord)))).elim
      · exact mem_degreeFiber.mpr ⟨before, coord⟩
    exact (Finset.card_le_card sub).trans
      (layout.unaugmentedDegree i j (fun hit => absent (decideNew.mpr (Or.inl hit))))

private theorem exists_augmentation_row {B D : Finset Triple} {m r : ℕ} (positive : 0 < r)
    (layout : SparseLabelAugmentation B D) (degree : ∀ i j, (degreeFiber B i j).card ≤ 2)
    (added : (D \ B).card = m) (pool : Fin 3 → Finset ℕ)
    (sub : ∀ i, pool i ⊆ B.image (fun t => t i))
    (room : ∀ i, 6 * m + 6 * 12 ^ r < (pool i).card) :
    ∃ t, t ∉ D ∧ FarLabels D (2 * r) t ∧ (∀ i, incident D (i, t i)) ∧
      SparseLabelAugmentation B (insert t D) ∧ (∀ i, t i ∈ pool i) := by
  classical
  obtain ⟨a, first, firstClean, _⟩ := choose_padding_label layout degree added ∅
    (by simp) 0 (pool 0) (room 0)
  obtain ⟨b, second, secondClean, secondFar⟩ := choose_padding_label layout degree added {(0, a)}
    (by simp) 1 (pool 1) (room 1)
  obtain ⟨c, third, thirdClean, thirdFar⟩ := choose_padding_label layout degree added {(0, a), (1, b)}
    Finset.card_le_two 2 (pool 2) (room 2)
  let row : Triple := ![a, b, c]
  have inPool (i : Fin 3) : row i ∈ pool i := by
    fin_cases i
    · simpa [row] using first
    · simpa [row] using second
    · simpa [row] using third
  have carries (i : Fin 3) : row i ∈ B.image (fun t => t i) := sub i (inPool i)
  have clean (i : Fin 3) (u : Triple) (old : u ∈ B) (shared : u i = row i) :
      ∀ j, ¬ AugmentedLabel B D (j, u j) := by
    fin_cases i
    · exact firstClean u old (by simpa [row] using shared)
    · exact secondClean u old (by simpa [row] using shared)
    · exact thirdClean u old (by simpa [row] using shared)
  have clear (i : Fin 3) : ¬ AugmentedLabel B D (i, row i) := by
    obtain ⟨u, old, shared⟩ := Finset.mem_image.mp (carries i)
    rw [← shared]
    exact clean i u old shared i
  have away (i j : Fin 3) (ordered : i < j) : (j, row j) ∉ paddingBall D r (i, row i) := by
    fin_cases i <;> fin_cases j <;> try (exfalso; revert ordered; decide)
    · simpa [row] using secondFar (0, a) (by simp)
    · simpa [row] using thirdFar (0, a) (by simp)
    · simpa [row] using thirdFar (1, b) (by simp)
  have far : FarLabels D (2 * r) row := by
    intro i j different n small path
    rcases lt_or_gt_of_ne different with ordered | ordered
    · exact away i j ordered (labelPath_mem_augmentationLabelBall path small.le)
    · exact away j i ordered (labelPath_mem_augmentationLabelBall path.symm small.le)
  have atMostOne (u : Triple) (mem : u ∈ D) (i j : Fin 3) (onI : u i = row i)
      (onJ : u j = row j) : i = j := by
    by_contra different
    have path := labelPath_one_row mem different
    rw [onI, onJ] at path
    exact far i j different 1 (by omega) path
  have fresh : row ∉ D := fun mem => (by decide : (0 : Fin 3) ≠ 1) (atMostOne row mem 0 1 rfl rfl)
  refine ⟨row, fresh, far, ?_, insert_layout layout fresh clear clean ?_, inPool⟩
  · intro i
    obtain ⟨u, old, hit⟩ := Finset.mem_image.mp (carries i)
    exact ⟨u, layout.subset old, hit⟩
  · exact fun u old => atMostOne u (layout.subset old)

private theorem initial_layout (B : Finset Triple) (degree : ∀ i j, (degreeFiber B i j).card ≤ 2) :
    SparseLabelAugmentation B B := by
  have none (p : Label) : ¬ AugmentedLabel B B p := by
    rintro ⟨t, hit, outside⟩
    exact outside (mem_degreeFiber.mp hit).1
  refine ⟨fun _ mem => mem, fun i j => (degree i j).trans (by decide), ?_, ?_, fun i j _ => degree i j⟩
  · exact fun t _ i _ first _ => (none (i, t i) first).elim
  · exact fun i j t _ hit _ outside _ => (none (i, j) ⟨t, hit, outside⟩).elim

private theorem augmentation_hasSpareComponents {B D : Finset Triple} (layout : SparseLabelAugmentation B D)
    (labels : ∀ i : Fin 3, D.image (fun t => t i) = B.image (fun t => t i)) : HasSpareComponents D := by
  classical
  intro x hx
  have member : x 0 ∈ B.image (fun t => t 0) := by
    rw [← labels 0]
    exact Finset.mem_image_of_mem _ hx
  obtain ⟨t, old, shared⟩ := Finset.mem_image.mp member
  refine ⟨t, layout.subset old, rowReach_of_shared hx (layout.subset old) shared.symm, ?_⟩
  by_cases aug : AugmentedLabel B D (0, t 0)
  · refine ⟨1, layout.unaugmentedDegree 1 (t 1) ?_⟩
    exact fun other => (by decide : (0 : Fin 3) ≠ 1) (layout.oldAugmented t old 0 1 aug other)
  · exact ⟨0, layout.unaugmentedDegree 0 (t 0) aug⟩

/-- Add `m` rows using the prescribed labels on each shore while preserving
the original labels, a specified cover, and the cycle bound. -/
theorem exists_sparse_padding_augmentation_on {B : Finset Triple} {m r : ℕ} (positive : 0 < r)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 2) (girth : NoShort (2 * r) B)
    (pool : Fin 3 → Finset ℕ) (sub : ∀ i, pool i ⊆ B.image (fun t => t i))
    (room : ∀ i, 6 * m + 6 * 12 ^ r < (pool i).card)
    {flags : ↥B → Bool} (cover : Satisfies flags (perfectCNF B)) :
    ∃ (D : Finset Triple) (lift : ↥D → Bool), ∃ _ext : SparseLabelAugmentation B D,
      D.card = B.card + m ∧ NoShort (2 * r) D ∧
      (∀ i : Fin 3, D.image (fun t => t i) = B.image (fun t => t i)) ∧
      Satisfies lift (perfectCNF D) ∧
      (∀ t : ↥D, lift t = if h : t.val ∈ B then flags ⟨t.val, h⟩ else false) ∧
      HasSpareComponents D ∧ (∀ t ∈ D \ B, ∀ i, t i ∈ pool i) := by
  classical
  induction m with
  | zero =>
    have layout := initial_layout B degree
    refine ⟨B, flags, layout, by simp, girth, fun _ => rfl, cover, ?_,
      augmentation_hasSpareComponents layout (fun _ => rfl), ?_⟩
    · intro t
      rw [dite_eq_left t.property]
    · simp
  | succ m ih =>
    have smaller (i : Fin 3) : 6 * m + 6 * 12 ^ r < (pool i).card := by
      have larger := room i
      omega
    obtain ⟨D, lift, layout, size, long, same, valid, lifted, _, previousPool⟩ := ih smaller
    have count : (D \ B).card = m := by
      rw [Finset.card_sdiff_of_subset layout.subset, size]
      omega
    obtain ⟨t, new, far, present, next, inPool⟩ :=
      exists_augmentation_row positive layout degree count pool sub smaller
    obtain ⟨g, validG, agrees, off⟩ := exists_insert_cover new present valid
    have shores (i : Fin 3) : (insert t D).image (fun u => u i) = B.image (fun u => u i) :=
      (image_insert_eq_of_present present i).trans (same i)
    refine ⟨insert t D, g, next, ?_, noShort_insert_of_farLabels long new far, shores,
      validG, ?_, augmentation_hasSpareComponents next shores, ?_⟩
    · rw [Finset.card_insert_of_notMem new, size, Nat.add_assoc]
    · intro u
      by_cases prior : u.val ∈ D
      · exact (agrees ⟨u.val, prior⟩).trans (lifted ⟨u.val, prior⟩)
      · have equal : u = ⟨t, Finset.mem_insert_self _ _⟩ :=
          Subtype.ext ((Finset.mem_insert.mp u.property).resolve_right prior)
        rw [dite_eq_right (fun old => prior (layout.subset old)), equal]
        exact off
    · intro u mem i
      obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp mem
      rcases Finset.mem_insert.mp inside with rfl | old
      · exact inPool i
      · exact previousPool u (Finset.mem_sdiff.mpr ⟨old, outside⟩) i

/-- Add `m` rows while preserving one specified cover, all shore labels, and
the cycle bound. The old degree-two board supplies the unused labels. -/
theorem exists_sparse_padding_augmentation {B : Finset Triple} {m r : ℕ} (positive : 0 < r)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 2) (girth : NoShort (2 * r) B)
    (room : ∀ i : Fin 3, 6 * m + 6 * 12 ^ r < (B.image (fun t => t i)).card)
    {flags : ↥B → Bool} (cover : Satisfies flags (perfectCNF B)) :
    ∃ (D : Finset Triple) (lift : ↥D → Bool), ∃ _ext : SparseLabelAugmentation B D,
      D.card = B.card + m ∧ NoShort (2 * r) D ∧
      (∀ i : Fin 3, D.image (fun t => t i) = B.image (fun t => t i)) ∧
      Satisfies lift (perfectCNF D) ∧
      (∀ t : ↥D, lift t = if h : t.val ∈ B then flags ⟨t.val, h⟩ else false) ∧ HasSpareComponents D := by
  obtain ⟨D, lift, layout, size, long, shores, valid, lifted, spare, _⟩ :=
    exists_sparse_padding_augmentation_on positive degree girth (fun i => B.image (fun t => t i))
      (fun _ _ present => present) room cover
  exact ⟨D, lift, layout, size, long, shores, valid, lifted, spare⟩

end PEqualNP.ResolutionCover.ConnectedGap
