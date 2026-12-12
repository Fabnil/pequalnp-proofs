import Mathlib

namespace PEqualNP.Research.AffineThreeShiftMask

section Affine

variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V] [AddTorsor V P]

private theorem vadd_mem_iff_of_mem_direction {S : AffineSubspace F P} {w : V}
    (hw : w ∈ S.direction) (x : P) : w +ᵥ x ∈ S ↔ x ∈ S := by
  constructor
  · intro h
    have back := AffineSubspace.vadd_mem_of_mem_direction (S.direction.neg_mem hw) h
    simpa [← add_vadd] using back
  · exact AffineSubspace.vadd_mem_of_mem_direction hw

/-- If a covered affine space has a point exclusive to each cover member,
then among two of its directions and their difference at least one is a
direction of both cover members. -/
theorem common_direction_of_mixed_cover {A S T : AffineSubspace F P}
    (cover : ∀ x ∈ A, x ∈ S ∨ x ∈ T)
    (notLeft : ¬ A ≤ S) (notRight : ¬ A ≤ T)
    {u v : V} (hu : u ∈ A.direction) (hv : v ∈ A.direction) :
    u ∈ S.direction ⊓ T.direction ∨ v ∈ S.direction ⊓ T.direction ∨
      u - v ∈ S.direction ⊓ T.direction := by
  classical
  obtain ⟨a, ha, haT⟩ := Set.not_subset.mp (show ¬ (A : Set P) ⊆ T from notRight)
  obtain ⟨b, hb, hbS⟩ := Set.not_subset.mp (show ¬ (A : Set P) ⊆ S from notLeft)
  have haS := (cover a ha).resolve_right haT
  have hbT := (cover b hb).resolve_left hbS
  have directionIff {w : V} (hw : w ∈ A.direction) :
      w ∈ S.direction ↔ w ∈ T.direction := by
    constructor
    · intro hS
      have shiftedS : w +ᵥ b ∉ S := fun h => hbS ((vadd_mem_iff_of_mem_direction hS b).mp h)
      have shiftedT := (cover _ (AffineSubspace.vadd_mem_of_mem_direction hw hb)).resolve_left shiftedS
      exact (AffineSubspace.vadd_mem_iff_mem_direction w hbT).mp shiftedT
    · intro hT
      have shiftedT : w +ᵥ a ∉ T := fun h => haT ((vadd_mem_iff_of_mem_direction hT a).mp h)
      have shiftedS := (cover _ (AffineSubspace.vadd_mem_of_mem_direction hw ha)).resolve_right shiftedT
      exact (AffineSubspace.vadd_mem_iff_mem_direction w haS).mp shiftedS
  by_cases huS : u ∈ S.direction
  · exact Or.inl ⟨huS, (directionIff hu).mp huS⟩
  by_cases hvS : v ∈ S.direction
  · exact Or.inr (Or.inl ⟨hvS, (directionIff hv).mp hvS⟩)
  have shiftedRight {w : V} (hw : w ∈ A.direction) (hS : w ∉ S.direction) : w +ᵥ a ∈ T := by
    apply (cover _ (AffineSubspace.vadd_mem_of_mem_direction hw ha)).resolve_left
    exact fun hs => hS ((AffineSubspace.vadd_mem_iff_mem_direction w haS).mp hs)
  have hdT : u - v ∈ T.direction := by
    simpa only [vadd_vsub_vadd_cancel_right] using
      AffineSubspace.vsub_mem_direction (shiftedRight hu huS) (shiftedRight hv hvS)
  exact Or.inr (Or.inr ⟨(directionIff (A.direction.sub_mem hu hv)).mpr hdT, hdT⟩)

/-- The intersection with a translate recovers the component preserved by the
shift when the other component is disjoint from its translate. -/
theorem overlap_eq_of_mem_of_not_mem_direction (S T : AffineSubspace F P) (u : V)
    (huS : u ∈ S.direction) (huT : u ∉ T.direction) :
    {x | x ∈ (S : Set P) ∪ T ∧ u +ᵥ x ∈ (S : Set P) ∪ T} = (S : Set P) := by
  ext x
  constructor
  · rintro ⟨hx | hx, hnext | hnext⟩
    · exact hx
    · exact hx
    · exact (vadd_mem_iff_of_mem_direction huS x).mp hnext
    · exact (huT ((AffineSubspace.vadd_mem_iff_mem_direction u hx).mp hnext)).elim
  · intro hx
    exact ⟨Or.inl hx, Or.inl (AffineSubspace.vadd_mem_of_mem_direction huS hx)⟩

end Affine

section Binary

variable {V P : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddTorsor V P]

private theorem sub_eq_add_binary (u v : V) : u - v = u + v := by
  have h := add_smul (1 : ZMod 2) 1 v
  rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul, one_smul] at h
  rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr h.symm]

/-- Three negative shifts of a positive point certify that the trial affine
space lies wholly in one component of the covered set. -/
theorem le_or_le_of_three_shift_mask {A S T : AffineSubspace (ZMod 2) P}
    (cover : ∀ x ∈ A, x ∈ (S : Set P) ∪ T) {u v : V}
    (hu : u ∈ A.direction) (hv : v ∈ A.direction) {p : P}
    (hp : p ∈ (S : Set P) ∪ T)
    (missU : u +ᵥ p ∉ (S : Set P) ∪ T)
    (missV : v +ᵥ p ∉ (S : Set P) ∪ T)
    (missSum : (u + v) +ᵥ p ∉ (S : Set P) ∪ T) : A ≤ S ∨ A ≤ T := by
  classical
  by_contra h
  have common := common_direction_of_mixed_cover cover
    (fun leS => h (Or.inl leS)) (fun leT => h (Or.inr leT)) hu hv
  rw [sub_eq_add_binary] at common
  have hit {w : V} (hw : w ∈ S.direction ⊓ T.direction) : w +ᵥ p ∈ (S : Set P) ∪ T := by
    rcases hp with hpS | hpT
    · exact Or.inl (AffineSubspace.vadd_mem_of_mem_direction hw.1 hpS)
    · exact Or.inr (AffineSubspace.vadd_mem_of_mem_direction hw.2 hpT)
  rcases common with hu | hv | sum
  · exact missU (hit hu)
  · exact missV (hit hv)
  · exact missSum (hit sum)

/-- Under the mask, the first shift recovers a single actual component, and
the trial component is contained in the recovered one. -/
theorem overlap_recovers_component_of_three_shift_mask {A S T : AffineSubspace (ZMod 2) P}
    (cover : ∀ x ∈ A, x ∈ (S : Set P) ∪ T) {u v : V}
    (hu : u ∈ A.direction) (hv : v ∈ A.direction) {p : P}
    (hp : p ∈ (S : Set P) ∪ T)
    (missU : u +ᵥ p ∉ (S : Set P) ∪ T)
    (missV : v +ᵥ p ∉ (S : Set P) ∪ T)
    (missSum : (u + v) +ᵥ p ∉ (S : Set P) ∪ T) :
    let overlap := {x | x ∈ (S : Set P) ∪ T ∧ u +ᵥ x ∈ (S : Set P) ∪ T}
    (A ≤ S ∧ overlap = (S : Set P)) ∨ (A ≤ T ∧ overlap = (T : Set P)) := by
  have notShared : ¬ (u ∈ S.direction ∧ u ∈ T.direction) := by
    intro h
    apply missU
    rcases hp with hpS | hpT
    · exact Or.inl (AffineSubspace.vadd_mem_of_mem_direction h.1 hpS)
    · exact Or.inr (AffineSubspace.vadd_mem_of_mem_direction h.2 hpT)
  rcases le_or_le_of_three_shift_mask cover hu hv hp missU missV missSum with hS | hT
  · have uS := AffineSubspace.direction_le hS hu
    exact Or.inl ⟨hS, overlap_eq_of_mem_of_not_mem_direction S T u uS
      (fun uT => notShared ⟨uS, uT⟩)⟩
  · have uT := AffineSubspace.direction_le hT hu
    have recovered := overlap_eq_of_mem_of_not_mem_direction T S u uT
      (fun uS => notShared ⟨uS, uT⟩)
    exact Or.inr ⟨hT, by simpa only [Set.union_comm (T : Set P) (S : Set P)] using recovered⟩

end Binary

end PEqualNP.Research.AffineThreeShiftMask

#print axioms PEqualNP.Research.AffineThreeShiftMask.common_direction_of_mixed_cover
#print axioms PEqualNP.Research.AffineThreeShiftMask.le_or_le_of_three_shift_mask
#print axioms PEqualNP.Research.AffineThreeShiftMask.overlap_recovers_component_of_three_shift_mask
