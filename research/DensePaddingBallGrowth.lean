import DensePaddingAugmentation

namespace PEqualNP.ResolutionCover.ConnectedGap

open PerfectCover (Triple)
open scoped BigOperators

/-- A label is augmented when it is incident to an added row. -/
def AugmentedLabel (B D : Finset Triple) (p : Label) : Prop :=
  ∃ t ∈ degreeFiber D p.1 p.2, t ∉ B

/-- The old board has at most one augmented label per row, and every label
has at most one added row. These conditions bound growth along incidence paths. -/
structure SparseLabelAugmentation (B D : Finset Triple) : Prop where
  subset : B ⊆ D
  degree : ∀ i j, (degreeFiber D i j).card ≤ 3
  oldAugmented : ∀ t ∈ B, ∀ i j : Fin 3,
    AugmentedLabel B D (i, t i) → AugmentedLabel B D (j, t j) → i = j
  oneNew : ∀ i j t u, t ∈ degreeFiber D i j → u ∈ degreeFiber D i j →
    t ∉ B → u ∉ B → t = u
  unaugmentedDegree : ∀ i j, ¬ AugmentedLabel B D (i, j) → (degreeFiber D i j).card ≤ 2

theorem labelEntryStep_card_le_of_old {B D : Finset Triple}
    (layout : SparseLabelAugmentation B D) (z : LabelEntry) (old : z.2 ∈ B) :
    (labelEntryStep D z).card ≤ 3 := by
  classical
  by_cases legal : ValidLabelEntry D z
  · let augmented := (labelEntryExits z).filter (AugmentedLabel B D)
    have onlyOne : augmented.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp q hq
      obtain ⟨hpExit, hpAug⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqExit, hqAug⟩ := Finset.mem_filter.mp hq
      have pCoord := (mem_labelEntryExits.mp hpExit).2
      have qCoord := (mem_labelEntryExits.mp hqExit).2
      have pHit : AugmentedLabel B D (p.1, z.2 p.1) := by
        rw [pCoord]
        exact hpAug
      have qHit : AugmentedLabel B D (q.1, z.2 q.1) := by
        rw [qCoord]
        exact hqAug
      have same := layout.oldAugmented z.2 old p.1 q.1 pHit qHit
      apply Prod.ext same
      rw [← pCoord, ← qCoord, same]
    rw [labelEntryStep, ite_eq_left legal]
    calc
      _ ≤ ∑ p ∈ labelEntryExits z,
          (((degreeFiber D p.1 p.2).erase z.2).image fun t => (p, t)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ p ∈ labelEntryExits z, (if AugmentedLabel B D p then 2 else 1) := by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.card_image_le.trans
        have found : z.2 ∈ degreeFiber D p.1 p.2 :=
          mem_degreeFiber.mpr ⟨legal.1, (mem_labelEntryExits.mp hp).2⟩
        have count := Finset.card_erase_add_one found
        by_cases aug : AugmentedLabel B D p
        · rw [ite_eq_left aug]
          have bound := layout.degree p.1 p.2
          omega
        · rw [ite_eq_right aug]
          have bound := layout.unaugmentedDegree p.1 p.2 aug
          omega
      _ = (labelEntryExits z).card + augmented.card := by
        have split (p : Label) : (if AugmentedLabel B D p then 2 else 1 : ℕ) =
            1 + (if AugmentedLabel B D p then 1 else 0) := by
          by_cases pAug : AugmentedLabel B D p <;> simp [pAug]
        simp only [split, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          Nat.cast_id, augmented, Finset.card_filter]
      _ ≤ 3 := by
        have exitsCap := labelEntryExits_card_le z
        omega
  · simp [labelEntryStep, legal]

theorem labelEntryStep_target_old {B D : Finset Triple} (layout : SparseLabelAugmentation B D)
    {z w : LabelEntry} (new : z.2 ∉ B) (next : w ∈ labelEntryStep D z) : w.2 ∈ B := by
  classical
  by_cases legal : ValidLabelEntry D z
  · rw [labelEntryStep, ite_eq_left legal] at next
    obtain ⟨p, hp, step⟩ := Finset.mem_biUnion.mp next
    obtain ⟨t, ht, eq⟩ := Finset.mem_image.mp step
    rw [← eq]
    change t ∈ B
    by_contra targetNew
    have source : z.2 ∈ degreeFiber D p.1 p.2 :=
      mem_degreeFiber.mpr ⟨legal.1, (mem_labelEntryExits.mp hp).2⟩
    obtain ⟨different, target⟩ := Finset.mem_erase.mp ht
    exact different (layout.oneNew p.1 p.2 t z.2 target source targetNew new)
  · simp [labelEntryStep, legal] at next

/-- Old rows have at most three successors. A new row has at most four and
every successor is old, so either kind has at most twelve two-step successors. -/
theorem labelEntryStep_two_card_le {B D : Finset Triple}
    (layout : SparseLabelAugmentation B D) (z : LabelEntry) :
    ((labelEntryStep D z).biUnion (labelEntryStep D)).card ≤ 12 := by
  classical
  by_cases old : z.2 ∈ B
  · calc
      _ ≤ (labelEntryStep D z).card * 4 :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun w _ => labelEntryStep_card_le layout.degree w)
      _ ≤ 12 := Nat.mul_le_mul_right 4 (labelEntryStep_card_le_of_old layout z old)
  · calc
      _ ≤ (labelEntryStep D z).card * 3 :=
        Finset.card_biUnion_le_card_mul _ _ _
          (fun w hw => labelEntryStep_card_le_of_old layout w (labelEntryStep_target_old layout old hw))
      _ ≤ 12 := Nat.mul_le_mul_right 3 (labelEntryStep_card_le layout.degree z)

private theorem frontier_even_card_le {B D : Finset Triple} (layout : SparseLabelAugmentation B D)
    (p : Label) (r : ℕ) :
    (augmentationFrontier (labelEntryStep D) (labelEntrySeeds D p) (2 * r)).card ≤ 3 * 12 ^ r := by
  classical
  let step := labelEntryStep D
  let seeds := labelEntrySeeds D p
  induction r with
  | zero => exact labelEntrySeeds_card_le p layout.degree
  | succ r ih =>
    change (augmentationFrontier step seeds (2 * (r + 1))).card ≤ 3 * 12 ^ (r + 1)
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega]
    change (((augmentationFrontier step seeds (2 * r)).biUnion step).biUnion step).card ≤ _
    rw [Finset.biUnion_biUnion]
    calc
      _ ≤ (augmentationFrontier step seeds (2 * r)).card * 12 :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun w _ => labelEntryStep_two_card_le layout w)
      _ ≤ (3 * 12 ^ r) * 12 := Nat.mul_le_mul_right 12 ih
      _ = 3 * 12 ^ (r + 1) := by rw [pow_succ, mul_assoc]

/-- The nonbacktracking label ball at an even radius has fewer than four
times `12^r` labels, using a geometric sum over paired layers. -/
theorem augmentationLabelBall_even_card_le {B D : Finset Triple}
    (layout : SparseLabelAugmentation B D) (p : Label) (r : ℕ) :
    (augmentationLabelBall (labelEntryStep D) (labelEntrySeeds D p) labelEntryExits p (2 * r)).card ≤
      3 * 12 ^ r := by
  classical
  let frontier := augmentationFrontier (labelEntryStep D) (labelEntrySeeds D p)
  let layer (n : ℕ) := (frontier n).biUnion labelEntryExits
  have exitCap (n : ℕ) : (layer n).card ≤ (frontier n).card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun z _ => labelEntryExits_card_le z)
  have oddCap (n : ℕ) : (frontier (n + 1)).card ≤ (frontier n).card * 4 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun z _ => labelEntryStep_card_le layout.degree z)
  have bound (r : ℕ) : ((Finset.range (2 * r)).biUnion layer).card + 3 ≤ 3 * 12 ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega,
        Finset.range_add_one, Finset.biUnion_insert, Finset.range_add_one, Finset.biUnion_insert,
        pow_succ]
      have first := Finset.card_union_le (layer (2 * r)) ((Finset.range (2 * r)).biUnion layer)
      have second := Finset.card_union_le (layer (2 * r + 1))
        (layer (2 * r) ∪ (Finset.range (2 * r)).biUnion layer)
      have evenSize : (frontier (2 * r)).card ≤ 3 * 12 ^ r := frontier_even_card_le layout p r
      have evenExits := exitCap (2 * r)
      have oddSize := oddCap (2 * r)
      have oddExits := exitCap (2 * r + 1)
      omega
  change (insert p ((Finset.range (2 * r)).biUnion layer)).card ≤ 3 * 12 ^ r
  have withOrigin := Finset.card_insert_le p ((Finset.range (2 * r)).biUnion layer)
  have total := bound r
  omega

end PEqualNP.ResolutionCover.ConnectedGap
