import MaskBoard
import MonotoneProjection

namespace PEqualNP.MonotoneMatching

open PEqualNP.Outside.L_meta_61145 (Triple)

noncomputable def boardRows (B : Finset Triple) : Fin B.card ≃ ↥B :=
  (finCongr (by simp)).trans (Fintype.equivFin ↥B).symm

noncomputable def rowProjection {α : Type*} {p : Nat} (B : Finset Triple)
    (mark : α → Triple) (e : Fin p ≃ α) : Fin B.card → Bool ⊕ Fin p := by
  classical
  exact fun i =>
    if marked : ∃ a, (boardRows B i).val = mark a then
      .inr (e.symm (Classical.choose marked))
    else .inl true

theorem rowProjection_of_mark {α : Type*} {p : Nat} (B : Finset Triple)
    (mark : α → Triple) (e : Fin p ≃ α) (injective : Function.Injective mark)
    {i : Fin B.card} {a : α} (hit : (boardRows B i).val = mark a) :
    rowProjection B mark e i = .inr (e.symm a) := by
  classical
  have marked : ∃ b, (boardRows B i).val = mark b := ⟨a,hit⟩
  have chosen : Classical.choose marked = a :=
    injective ((Classical.choose_spec marked).symm.trans hit)
  rw [rowProjection, dite_eq_left marked, chosen]

theorem rowProjection_of_unmarked {α : Type*} {p : Nat} (B : Finset Triple)
    (mark : α → Triple) (e : Fin p ≃ α) {i : Fin B.card}
    (unmarked : ¬ ∃ a, (boardRows B i).val = mark a) :
    rowProjection B mark e i = .inl true := by
  classical
  rw [rowProjection, dite_eq_right unmarked]

noncomputable def enabledRows (B : Finset Triple) (z : Fin B.card → Bool) : Finset Triple := by
  classical
  exact (Finset.univ.filter (fun i => z i = true)).image fun i => (boardRows B i).val

theorem mem_enabledRows {B : Finset Triple} {z : Fin B.card → Bool} {t : Triple} :
    t ∈ enabledRows B z ↔ ∃ i, (boardRows B i).val = t ∧ z i = true := by
  classical
  rw [enabledRows, Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,rfl,(Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i,rfl,hi⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩

private theorem project_row_iff {α : Type*} {p : Nat} (B : Finset Triple)
    (mark : α → Triple) (e : Fin p ≃ α) (injective : Function.Injective mark)
    (X : Fin p → Bool) (i : Fin B.card) :
    project (rowProjection B mark e) X i = true ↔
      ∀ a, (boardRows B i).val = mark a → X (e.symm a) = true := by
  classical
  by_cases marked : ∃ a, (boardRows B i).val = mark a
  · obtain ⟨a,ha⟩ := marked
    rw [project, rowProjection_of_mark B mark e injective ha]
    change X (e.symm a) = true ↔ _
    constructor
    · intro on b hb
      have eq : a = b := injective (ha.symm.trans hb)
      simpa only [eq] using on
    · intro all
      exact all a ha
  · rw [project, rowProjection_of_unmarked B mark e marked]
    exact ⟨fun _ a hit => (marked ⟨a,hit⟩).elim,fun _ => rfl⟩

theorem enabledRows_project {α : Type*} {p : Nat} (B : Finset Triple)
    (mark : α → Triple) (e : Fin p ≃ α) (injective : Function.Injective mark)
    (X : Fin p → Bool) :
    enabledRows B (project (rowProjection B mark e) X) =
      restrictBoard B mark (fun a => X (e.symm a)) := by
  ext t
  rw [mem_enabledRows, mem_restrictBoard]
  constructor
  · rintro ⟨i,rfl,on⟩
    exact ⟨(boardRows B i).property,(project_row_iff B mark e injective X i).mp on⟩
  · rintro ⟨onBoard,allowed⟩
    obtain ⟨i,hi⟩ := (boardRows B).surjective ⟨t,onBoard⟩
    have same : (boardRows B i).val = t := congrArg Subtype.val hi
    refine ⟨i,same,(project_row_iff B mark e injective X i).mpr ?_⟩
    simpa only [same] using allowed

end PEqualNP.MonotoneMatching
