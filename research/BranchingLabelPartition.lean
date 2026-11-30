import BranchingCoverCount
import BoardComponents

namespace PEqualNP.ResolutionCover.ConnectedGap

open PerfectCover (Triple incident)
open scoped BigOperators

/-- A component containing an incident row contains the full fiber of its label. -/
theorem component_degreeFiber_eq (B : Finset Triple) (k : Component B) (l : Label)
    (occurs : incident (componentBoard B k) l) :
    degreeFiber (componentBoard B k) l.1 l.2 = degreeFiber B l.1 l.2 := by
  obtain ⟨t,ht,coord⟩ := occurs
  ext u
  simp only [mem_degreeFiber]
  exact ⟨fun ⟨hu,hit⟩ => ⟨component_subset B k hu,hit⟩, fun ⟨hu,hit⟩ =>
    ⟨component_mem_of_shared ht hu (coord.trans hit.symm),hit⟩⟩

private theorem degreeThreeLabel_occurs {B : Finset Triple} (l : ↥(degreeThreeLabels B)) :
    incident B l.val := by
  have size := mem_degreeThreeLabels.mp l.property
  obtain ⟨t,member⟩ := Finset.card_pos.mp
    (show 0 < (degreeFiber B l.val.1 l.val.2).card by omega)
  exact ⟨t,(mem_degreeFiber.mp member).1,(mem_degreeFiber.mp member).2⟩

private def includeDegreeThreeLabel (B : Finset Triple) (k : Component B)
    (l : ↥(degreeThreeLabels (componentBoard B k))) : ↥(degreeThreeLabels B) := by
  refine ⟨l.val,mem_degreeThreeLabels.mpr ?_⟩
  rw [← component_degreeFiber_eq B k l.val (degreeThreeLabel_occurs l)]
  exact mem_degreeThreeLabels.mp l.property

/-- Each degree-three label belongs to exactly one component, with the same fiber there. -/
noncomputable def componentDegreeThreeLabels (B : Finset Triple) :
    (Σ k : Component B, ↥(degreeThreeLabels (componentBoard B k))) ≃ ↥(degreeThreeLabels B) :=
  Equiv.ofBijective (fun p => includeDegreeThreeLabel B p.1 p.2) (by
    constructor
    · rintro ⟨k,l⟩ ⟨m,n⟩ eq
      have same : l.val = n.val := congrArg (fun p : ↥(degreeThreeLabels B) => p.val) eq
      obtain ⟨t,ht,hit⟩ := degreeThreeLabel_occurs l
      obtain ⟨u,hu,other⟩ := degreeThreeLabel_occurs n
      have other' : u l.val.1 = l.val.2 := by simpa only [same] using other
      let row : ↥B := ⟨t,component_subset B k ht⟩
      have inBoth : t ∈ componentBoard B m :=
        component_mem_of_shared hu row.property (other'.trans hit.symm)
      have kEq : k = m := ((mem_componentBoard_iff k row).mp ht).symm.trans
        ((mem_componentBoard_iff m row).mp inBoth)
      subst m
      exact congrArg (Sigma.mk k) (Subtype.ext same)
    · intro l
      obtain ⟨t,ht,hit⟩ := degreeThreeLabel_occurs l
      let row : ↥B := ⟨t,ht⟩
      let k := componentOf B row
      have hk := (mem_componentBoard_iff k row).mpr rfl
      have occurs : incident (componentBoard B k) l.val := ⟨t,hk,hit⟩
      have member : l.val ∈ degreeThreeLabels (componentBoard B k) := by
        apply mem_degreeThreeLabels.mpr
        rw [component_degreeFiber_eq B k l.val occurs]
        exact mem_degreeThreeLabels.mp l.property
      exact ⟨⟨k,⟨l.val,member⟩⟩,Subtype.ext rfl⟩)

theorem sum_component_degreeThreeLabels_card (B : Finset Triple) :
    (∑ k : Component B, (degreeThreeLabels (componentBoard B k)).card) =
      (degreeThreeLabels B).card := by
  simpa only [Fintype.card_sigma,Fintype.card_coe] using
    Fintype.card_congr (componentDegreeThreeLabels B)

end PEqualNP.ResolutionCover.ConnectedGap
