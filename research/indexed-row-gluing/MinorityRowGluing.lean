import Mathlib

namespace MinorityRowGluing

/-- Two lists of positions differ by a single relabelling exactly when their
    equality patterns coincide. Repeated positions need no extra copies. -/
theorem permutation_iff_equalityPattern {X I : Type*} [Finite I] (f g : X → I) :
    (∃ e : I ≃ I, ∀ x, e (f x) = g x) ↔
      ∀ x y, f x = f y ↔ g x = g y := by
  classical
  constructor
  · rintro ⟨e, he⟩ x y
    rw [← he x, ← he y]
    exact e.injective.eq_iff.symm
  · intro h
    let image (i : Set.range f) := g (Classical.choose i.property)
    have hinj : Function.Injective image := by
      intro i j hij
      apply Subtype.ext
      calc
        i.val = f (Classical.choose i.property) := (Classical.choose_spec i.property).symm
        _ = f (Classical.choose j.property) := (h _ _).mpr hij
        _ = j.val := Classical.choose_spec j.property
    obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair
      (fun i : Set.range f => i.val) image Subtype.val_injective hinj
    refine ⟨e, fun x => ?_⟩
    let i : Set.range f := ⟨f x, Set.mem_range_self x⟩
    exact (he i).trans ((h _ _).mp (Classical.choose_spec i.property))

/-- A constant column stores its background bit everywhere. An active column
    flips the background bit at its unique minority position. -/
def column {I : Type*} [DecidableEq I] (background active : Bool) (minority i : I) : Bool :=
  if active && decide (i = minority) then !background else background

private theorem activeColumn_eq_flip {I : Type*} [DecidableEq I]
    (background : Bool) (minority i : I) :
    column background true minority i = !background ↔ i = minority := by
  by_cases h : i = minority
  · simp [column, h]
  · cases background <;> simp [column, h]

/-- With common column counts fixed, gluing one-minority columns is exactly
    choosing one global minority index per variable and preserving the local
    equality patterns. Inactive columns impose no position constraints. -/
theorem gluing_iff_positions {Bag V I : Type*} [Finite I] [Nonempty I] [DecidableEq I]
    (owns : Bag → V → Prop) (background active : V → Bool) (localPos : Bag → V → I) :
    (∃ common : V → I → Bool, ∃ align : Bag → (I ≃ I),
      ∀ b v, owns b v → ∀ i,
        common v i = column (background v) (active v) (localPos b v) (align b i)) ↔
    (∃ pos : V → I, ∀ b u v, owns b u → owns b v →
      active u = true → active v = true → (pos u = pos v ↔ localPos b u = localPos b v)) := by
  classical
  constructor
  · rintro ⟨common, align, h⟩
    let pos (v : V) : I :=
      if h : ∃ b, owns b v then
        (align (Classical.choose h)).symm (localPos (Classical.choose h) v)
      else Classical.choice ‹Nonempty I›
    have hpos (b : Bag) (v : V) (hb : owns b v) (ha : active v = true) :
        align b (pos v) = localPos b v := by
      have hBag : ∃ c, owns c v := ⟨b, hb⟩
      have hFlip : common v (pos v) = !background v := by
        rw [h (Classical.choose hBag) v (Classical.choose_spec hBag)]
        simp [pos, hBag, column, ha]
      apply (activeColumn_eq_flip _ _ _).mp
      rw [← ha, ← h b v hb]
      exact hFlip
    refine ⟨pos, fun b u v hu hv hau hav => ?_⟩
    rw [← hpos b u hu hau, ← hpos b v hv hav]
    exact (align b).injective.eq_iff.symm
  · rintro ⟨pos, h⟩
    have extend (b : Bag) : ∃ e : I ≃ I, ∀ v, owns b v → active v = true →
        e (pos v) = localPos b v := by
      let W := {v : V // owns b v ∧ active v = true}
      obtain ⟨e, he⟩ :=
        (permutation_iff_equalityPattern (fun v : W => pos v.val)
          (fun v : W => localPos b v.val)).mpr (fun u v => h b _ _
            u.property.1 v.property.1 u.property.2 v.property.2)
      exact ⟨e, fun v hv ha => he ⟨v, hv, ha⟩⟩
    choose align hAlign using extend
    refine ⟨fun v => column (background v) (active v) (pos v), align, fun b v hb i => ?_⟩
    by_cases ha : active v = true
    · have heq : i = pos v ↔ align b i = localPos b v := by
        rw [← hAlign b v hb ha]
        exact (align b).injective.eq_iff.symm
      simp [column, ha, heq]
    · have hf : active v = false := Bool.eq_false_iff.mpr ha
      simp [column, hf]

end MinorityRowGluing
