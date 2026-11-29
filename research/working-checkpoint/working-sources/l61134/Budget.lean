import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61134.Budget

theorem card_bound (v m : Nat) (_hv : 0 < v) (U : Finset (Fin v))
    (L : Fin m → Fin v → Bool → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let D := v*(m+1)
    let q := 2*D
    let N := q+v
    let s := fun (i : Fin v) (j : Nat) => i.val*(m+1)+j
    let F := Finset.univ.filter (fun t : Fin 3 → Fin N =>
      let a := (t 0).val
      let b := (t 1).val
      let c := (t 2).val
      (∃ i : Fin v, ∃ j : Fin (m+1), a = D+s i j.val ∧
        ((b = a ∧ c = 2*s i j.val) ∨
         (b = D+s i ((j.val+1)%(m+1)) ∧ c = 2*s i j.val+1))) ∨
      (∃ i : Fin v, ∃ z : Bool, ∃ y : Bool, a = (if z then q+i.val else i.val) ∧
        b = i.val ∧ c = 2*s i 0+y.toNat ∧ (i ∈ U → y = z)) ∨
      (∃ h : Fin m, ∃ i : Fin v, ∃ y : Bool, c = 2*s i (h.val+1)+y.toNat ∧ b = a ∧
        ((a = v+h.val*v ∧ L h i y = true) ∨
         (i.val+1 < v ∧ a = v+h.val*v+i.val+1 ∧ L h i y = false) ∨
         (0 < i.val ∧ a = v+h.val*v+i.val))))
    F.card ≤ 6*D := by
  classical
  intro D q N s F
  let encode (t : Fin 3 → Fin N) : Nat × Nat × Nat := ((t 0).val, (t 1).val, (t 2).val)
  have encode_injective : Function.Injective encode := by
    intro t u h
    funext j
    apply Fin.ext
    fin_cases j
    · exact congrArg (fun w : Nat × Nat × Nat => w.1) h
    · exact congrArg (fun w : Nat × Nat × Nat => w.2.1) h
    · exact congrArg (fun w : Nat × Nat × Nat => w.2.2) h
  let cycle (u : Fin v × Fin (m+1) × Bool) : Nat × Nat × Nat :=
    let i := u.1
    let j := u.2.1.val
    let a := D + s i j
    (a, if u.2.2 then D + s i ((j+1)%(m+1)) else a, 2*s i j + u.2.2.toNat)
  let pin (u : Fin v × Bool × Bool) : Nat × Nat × Nat :=
    let i := u.1
    (if u.2.1 then q+i.val else i.val, i.val, 2*s i 0+u.2.2.toNat)
  let clause (u : Fin m × Fin v × Bool × Bool) : Nat × Nat × Nat :=
    let h := u.1
    let i := u.2.1
    let y := u.2.2.1
    let r := v+h.val*v
    let a := if u.2.2.2 then (if L h i y then r else r+i.val+1) else r+i.val
    (a, a, 2*s i (h.val+1)+y.toNat)
  let Cycles := Finset.univ.image cycle
  let Pins := Finset.univ.image pin
  let Clauses := Finset.univ.image clause
  have cover : F.image encode ⊆ Cycles ∪ Pins ∪ Clauses := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    have valid := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp ht).2
    simp only [Finset.mem_union]
    rcases valid with hcyc | hpin | hcl
    · obtain ⟨i, j, ha, h⟩ := hcyc
      apply Or.inl ∘ Or.inl
      rcases h with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · exact Finset.mem_image.mpr ⟨(i, j, false), Finset.mem_univ _, by simp [cycle, encode, ha, hb, hc]⟩
      · exact Finset.mem_image.mpr ⟨(i, j, true), Finset.mem_univ _, by simp [cycle, encode, ha, hb, hc]⟩
    · obtain ⟨i, z, y, ha, hb, hc, -⟩ := hpin
      apply Or.inl ∘ Or.inr
      exact Finset.mem_image.mpr ⟨(i, z, y), Finset.mem_univ _, by simp [pin, encode, ha, hb, hc]⟩
    · obtain ⟨h, i, y, hc, hb, hcl⟩ := hcl
      apply Or.inr
      rcases hcl with ⟨ha, hy⟩ | ⟨-, ha, hy⟩ | ⟨-, ha⟩
      · exact Finset.mem_image.mpr ⟨(h, i, y, true), Finset.mem_univ _, by simp [clause, encode, ha, hb, hc, hy]⟩
      · exact Finset.mem_image.mpr ⟨(h, i, y, true), Finset.mem_univ _, by simp [clause, encode, ha, hb, hc, hy]⟩
      · exact Finset.mem_image.mpr ⟨(h, i, y, false), Finset.mem_univ _, by simp [clause, encode, ha, hb, hc]⟩
  have cycBound : Cycles.card ≤ v*((m+1)*2) := by
    simpa [Cycles, Fintype.card_prod] using
      (Finset.card_image_le (s := Finset.univ) (f := cycle))
  have pinBound : Pins.card ≤ v*4 := by
    simpa [Pins, Fintype.card_prod] using
      (Finset.card_image_le (s := Finset.univ) (f := pin))
  have clauseBound : Clauses.card ≤ m*(v*4) := by
    simpa [Clauses, Fintype.card_prod] using
      (Finset.card_image_le (s := Finset.univ) (f := clause))
  calc
    F.card = (F.image encode).card := (Finset.card_image_of_injective _ encode_injective).symm
    _ ≤ ((Cycles ∪ Pins) ∪ Clauses).card := Finset.card_le_card cover
    _ ≤ Cycles.card + Pins.card + Clauses.card :=
      (Finset.card_union_le (Cycles ∪ Pins) Clauses).trans
        (Nat.add_le_add_right (Finset.card_union_le Cycles Pins) Clauses.card)
    _ ≤ v*((m+1)*2) + v*4 + m*(v*4) := Nat.add_le_add (Nat.add_le_add cycBound pinBound) clauseBound
    _ = 6*D := by
      dsimp [D]
      ring

end PEqualNP.Outside.L_meta_61134.Budget
