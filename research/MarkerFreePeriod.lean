import Mathlib

namespace PEqualNP.Research.MarkerFreePeriod

variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V] [AddTorsor V P]

def HasMarker (S : Set P) : Prop :=
  ∃ (a b : P) (u v : V),
    a ∈ S ∧ u +ᵥ a ∈ S ∧ v +ᵥ a ∈ S ∧ (u + v) +ᵥ a ∈ S ∧
    b ∈ S ∧ u +ᵥ b ∉ S ∧ v +ᵥ b ∉ S ∧ (u + v) +ᵥ b ∉ S

private theorem vadd_mem_iff {A : AffineSubspace F P} {w : V} (hw : w ∈ A.direction)
    (x : P) : w +ᵥ x ∈ A ↔ x ∈ A := by
  constructor
  · intro hx
    have back := AffineSubspace.vadd_mem_of_mem_direction (A.direction.neg_mem hw) hx
    simpa [← add_vadd] using back
  · exact AffineSubspace.vadd_mem_of_mem_direction hw

section FiniteDimensional

variable [FiniteDimensional F V]

omit [FiniteDimensional F V] in
private theorem singleton_span_finrank_le_one (u : V) :
    Module.finrank F (Submodule.span F ({u} : Set V)) ≤ 1 := by
  by_cases h : u = 0
  · subst u
    rw [Submodule.span_zero_singleton, finrank_bot]
    decide
  · exact (finrank_span_singleton h).le

/-- A private direction gap of at least two gives the marked-plane marker. -/
theorem hasMarker_of_direction_gap {A B : AffineSubspace F P} {a b : P}
    (ha : a ∈ A) (hb : b ∈ B) (hbA : b ∉ A)
    (gap : Module.finrank F ↥(A.direction ⊓ B.direction) + 1 < Module.finrank F A.direction) :
    HasMarker ((A : Set P) ∪ B) := by
  classical
  have notLE : ¬ A.direction ≤ B.direction := by
    intro le
    rw [inf_eq_left.mpr le] at gap
    omega
  obtain ⟨u, huA, huB⟩ := Set.not_subset.mp (show ¬ (A.direction : Set V) ⊆ B.direction from notLE)
  let C := A.direction ⊓ B.direction ⊔ Submodule.span F ({u} : Set V)
  have small : Module.finrank F C ≤ Module.finrank F ↥(A.direction ⊓ B.direction) + 1 :=
    (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add_left (singleton_span_finrank_le_one u) _)
  have notLEC : ¬ A.direction ≤ C := by
    intro le
    exact (not_le_of_gt (small.trans_lt gap)) (Submodule.finrank_mono le)
  obtain ⟨v, hvA, hvC⟩ := Set.not_subset.mp (show ¬ (A.direction : Set V) ⊆ C from notLEC)
  have infLE : A.direction ⊓ B.direction ≤ C := le_sup_left
  have spanLE : Submodule.span F ({u} : Set V) ≤ C := le_sup_right
  have huC : u ∈ C := spanLE (Submodule.subset_span (Set.mem_singleton u))
  have hvB : v ∉ B.direction := fun h => hvC (infLE ⟨hvA, h⟩)
  have sumA := A.direction.add_mem huA hvA
  have sumB : u + v ∉ B.direction := by
    intro h
    apply hvC
    have diff := C.sub_mem (infLE ⟨sumA, h⟩) huC
    simpa [add_comm u v] using diff
  have missed {w : V} (hwA : w ∈ A.direction) (hwB : w ∉ B.direction) :
      w +ᵥ b ∉ (A : Set P) ∪ B := by
    rintro (hA | hB)
    · exact hbA ((vadd_mem_iff hwA b).mp hA)
    · exact hwB ((AffineSubspace.vadd_mem_iff_mem_direction w hb).mp hB)
  exact ⟨a, b, u, v, Or.inl ha,
    Or.inl (AffineSubspace.vadd_mem_of_mem_direction huA ha),
    Or.inl (AffineSubspace.vadd_mem_of_mem_direction hvA ha),
    Or.inl (AffineSubspace.vadd_mem_of_mem_direction sumA ha),
    Or.inr hb, missed huA huB, missed hvA hvB, missed sumA sumB⟩

/-- The marker-free union has a common period of codimension at most three
inside the direction of its affine hull. -/
theorem markerFree_has_period_codim_le_three (A B : AffineSubspace F P)
    (free : ¬ HasMarker ((A : Set P) ∪ B)) :
    ∃ W : Submodule F V, W ≤ (A ⊔ B).direction ∧
      Module.finrank F (A ⊔ B).direction ≤ Module.finrank F W + 3 ∧
      ∀ w ∈ W, ∀ x : P, w +ᵥ x ∈ (A : Set P) ∪ B ↔ x ∈ (A : Set P) ∪ B := by
  classical
  by_cases leAB : A ≤ B
  · refine ⟨B.direction, by rw [sup_eq_right.mpr leAB], ?_, ?_⟩
    · rw [sup_eq_right.mpr leAB]
      exact Nat.le_add_right _ _
    · intro w hw x
      rw [Set.union_eq_right.mpr (show (A : Set P) ⊆ B from leAB)]
      exact vadd_mem_iff hw x
  by_cases leBA : B ≤ A
  · refine ⟨A.direction, by rw [sup_eq_left.mpr leBA], ?_, ?_⟩
    · rw [sup_eq_left.mpr leBA]
      exact Nat.le_add_right _ _
    · intro w hw x
      rw [Set.union_eq_left.mpr (show (B : Set P) ⊆ A from leBA)]
      exact vadd_mem_iff hw x
  obtain ⟨a, ha, haB⟩ := (AffineSubspace.not_le_iff_exists A B).mp leAB
  obtain ⟨b, hb, hbA⟩ := (AffineSubspace.not_le_iff_exists B A).mp leBA
  let W := A.direction ⊓ B.direction
  have gapA : Module.finrank F A.direction ≤ Module.finrank F W + 1 :=
    le_of_not_gt (fun h => free (hasMarker_of_direction_gap ha hb hbA h))
  have free' : ¬ HasMarker ((B : Set P) ∪ A) := by
    simpa only [Set.union_comm (A : Set P) (B : Set P)] using free
  have gapB : Module.finrank F B.direction ≤ Module.finrank F W + 1 := by
    apply le_of_not_gt
    intro h
    have swapped : Module.finrank F ↥(B.direction ⊓ A.direction) + 1 < Module.finrank F B.direction := by
      rw [inf_comm B.direction A.direction]
      exact h
    exact free' (hasMarker_of_direction_gap hb ha haB swapped)
  have joined := Submodule.finrank_sup_add_finrank_inf_eq A.direction B.direction
  have joinedBound : Module.finrank F ↥(A.direction ⊔ B.direction) ≤ Module.finrank F W + 2 := by
    change Module.finrank F ↥(A.direction ⊔ B.direction) + Module.finrank F W = _ at joined
    omega
  refine ⟨W, (inf_le_left : W ≤ A.direction).trans (AffineSubspace.direction_le le_sup_left), ?_, ?_⟩
  · rw [AffineSubspace.direction_sup ha hb]
    have bound := Submodule.finrank_add_le_finrank_add_finrank
      (A.direction ⊔ B.direction) (Submodule.span F ({b -ᵥ a} : Set V))
    have last := singleton_span_finrank_le_one (F := F) (b -ᵥ a)
    omega
  · intro w hw x
    exact or_congr (vadd_mem_iff hw.1 x) (vadd_mem_iff hw.2 x)

end FiniteDimensional

end PEqualNP.Research.MarkerFreePeriod

#print axioms PEqualNP.Research.MarkerFreePeriod.hasMarker_of_direction_gap
#print axioms PEqualNP.Research.MarkerFreePeriod.markerFree_has_period_codim_le_three
