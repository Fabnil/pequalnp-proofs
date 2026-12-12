import Mathlib

namespace PEqualNP.Research.BinaryFullOrbit

variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V] [AddTorsor V P]

def fullOrbit (D : Submodule F V) (S T : AffineSubspace F P) : Set P :=
  {x | ∀ d ∈ D, d +ᵥ x ∈ S ∨ d +ᵥ x ∈ T}

private theorem exists_shift_outside {D : Submodule F V} {S : AffineSubspace F P}
    (unstable : ¬ D ≤ S.direction) (x : P) : ∃ d ∈ D, d +ᵥ x ∉ S := by
  by_contra! all
  have hx : x ∈ S := by simpa using all 0 D.zero_mem
  exact unstable (fun d hd => (AffineSubspace.vadd_mem_iff_mem_direction d hx).mp (all d hd))

/-- For two nonstable components with a full coset, one fixed cross shift works
for every full coset. The affine closure is the saturation of that cross core. -/
theorem mixed_fullOrbit_eq_mk {D : Submodule F V} {S T : AffineSubspace F P}
    (unstableS : ¬ D ≤ S.direction) (unstableT : ¬ D ≤ T.direction)
    {x : P} (full : x ∈ fullOrbit D S T) :
    ∃ (u : V) (_hu : u ∈ D) (a : P),
      let core := S ⊓ T.comap (AffineEquiv.constVAdd F P u).toAffineMap
      a ∈ core ∧ fullOrbit D S T = (AffineSubspace.mk' a (D ⊔ core.direction) : Set P) := by
  obtain ⟨s, hs, sOutsideT⟩ := exists_shift_outside unstableT x
  obtain ⟨t, ht, tOutsideS⟩ := exists_shift_outside unstableS x
  let a := s +ᵥ x
  let b := t +ᵥ x
  let u := t - s
  have hu : u ∈ D := D.sub_mem ht hs
  have ha : a ∈ S := (full s hs).resolve_right sOutsideT
  have hb : b ∈ T := (full t ht).resolve_left tOutsideS
  have translate : u +ᵥ a = b := by simp [a, b, u, ← add_vadd]
  have uOutside : u ∉ S.direction := by
    intro h
    have inside := AffineSubspace.vadd_mem_of_mem_direction h ha
    rw [translate] at inside
    exact tOutsideS inside
  have split (w : V) (hw : w ∈ D) : w ∈ S.direction ∨ w - u ∈ T.direction := by
    have onA : w +ᵥ a ∈ S ∨ w +ᵥ a ∈ T := by
      simpa only [a, add_vadd] using full (w + s) (D.add_mem hw hs)
    rcases onA with left | right
    · exact Or.inl ((AffineSubspace.vadd_mem_iff_mem_direction w ha).mp left)
    · have hbShift : u +ᵥ a ∈ T := by rwa [translate]
      exact Or.inr (by simpa only [vadd_vsub_vadd_cancel_right] using
        AffineSubspace.vsub_mem_direction right hbShift)
  let core := S ⊓ T.comap (AffineEquiv.constVAdd F P u).toAffineMap
  have haCore : a ∈ core := ⟨ha, by change u +ᵥ a ∈ T; rwa [translate]⟩
  refine ⟨u, hu, a, haCore, Set.ext fun y => ?_⟩
  constructor
  · intro fullY
    obtain ⟨w, hw, wOutsideT⟩ := exists_shift_outside unstableT y
    let p := w +ᵥ y
    have hp : p ∈ S := (fullY w hw).resolve_right wOutsideT
    have pShiftOutside : u +ᵥ p ∉ S :=
      fun h => uOutside ((AffineSubspace.vadd_mem_iff_mem_direction u hp).mp h)
    have pFull : u +ᵥ p ∈ S ∨ u +ᵥ p ∈ T := by
      simpa only [p, add_vadd] using fullY (u + w) (D.add_mem hu hw)
    have hpCore : p ∈ core := ⟨hp, pFull.resolve_left pShiftOutside⟩
    have moving : (-w + (p -ᵥ a)) +ᵥ a = y := by
      rw [add_vadd, vsub_vadd]
      change -w +ᵥ (w +ᵥ y) = y
      rw [← add_vadd, neg_add_cancel, zero_vadd]
    have hdiff : p -ᵥ a ∈ core.direction := AffineSubspace.vsub_mem_direction hpCore haCore
    have left : D ≤ D ⊔ core.direction := le_sup_left
    have right : core.direction ≤ D ⊔ core.direction := le_sup_right
    have step : -w + (p -ᵥ a) ∈ D ⊔ core.direction :=
      (D ⊔ core.direction).add_mem (left (D.neg_mem hw)) (right hdiff)
    exact moving ▸ AffineSubspace.vadd_mem_mk' a step
  · intro inAffine
    change y ∈ AffineSubspace.mk' a (D ⊔ core.direction) at inAffine
    obtain ⟨d, hd, z, hz, sums⟩ := Submodule.mem_sup.mp (AffineSubspace.mem_mk'.mp inAffine)
    let p := z +ᵥ a
    have hpCore : p ∈ core := AffineSubspace.vadd_mem_of_mem_direction hz haCore
    have hpS : p ∈ S := hpCore.1
    have hpShiftT : u +ᵥ p ∈ T := hpCore.2
    have yEq : d +ᵥ p = y := by
      change d +ᵥ (z +ᵥ a) = y
      rw [← add_vadd, sums, vsub_vadd]
    intro w hw
    rw [← yEq, ← add_vadd]
    rcases split (w + d) (D.add_mem hw hd) with left | right
    · exact Or.inl (AffineSubspace.vadd_mem_of_mem_direction left hpS)
    · exact Or.inr (by simpa only [← add_vadd, sub_add_cancel] using
        AffineSubspace.vadd_mem_of_mem_direction right hpShiftT)

/-- With no stable component, the full-orbit closure is a single affine space,
including the possibility of the empty affine space. -/
theorem affine_of_unstable {D : Submodule F V} {S T : AffineSubspace F P}
    (unstableS : ¬ D ≤ S.direction) (unstableT : ¬ D ≤ T.direction) :
    ∃ A : AffineSubspace F P, fullOrbit D S T = (A : Set P) := by
  by_cases nonempty : (fullOrbit D S T).Nonempty
  · obtain ⟨x, hx⟩ := nonempty
    obtain ⟨u, hu, a, ha, eq⟩ := mixed_fullOrbit_eq_mk unstableS unstableT hx
    exact ⟨_, eq⟩
  · exact ⟨⊥, by simpa using Set.not_nonempty_iff_eq_empty.mp nonempty⟩

end PEqualNP.Research.BinaryFullOrbit

#print axioms PEqualNP.Research.BinaryFullOrbit.mixed_fullOrbit_eq_mk
#print axioms PEqualNP.Research.BinaryFullOrbit.affine_of_unstable
