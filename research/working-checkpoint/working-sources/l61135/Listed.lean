namespace PEqualNP.Outside.L_meta_61135.Core

def Listed {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (t : Trip v m) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let a := (t 0).val
  let b := (t 1).val
  let c := (t 2).val
  (∃ i : Fin v, ∃ j : Fin (m+1), a = D v m + slot (m := m) i j.val ∧
    ((b = a ∧ c = 2*slot (m := m) i j.val) ∨
     (b = D v m + slot (m := m) i ((j.val+1)%(m+1)) ∧ c = 2*slot (m := m) i j.val+1))) ∨
  (∃ i : Fin v, ∃ z : Bool, ∃ y : Bool,
    a = (if z then Q v m+i.val else i.val) ∧ b = i.val ∧
      c = 2*slot (m := m) i 0+y.toNat ∧ (i ∈ U → y = z)) ∨
  (∃ h : Fin m, ∃ i : Fin v, ∃ y : Bool,
    c = 2*slot (m := m) i (h.val+1)+y.toNat ∧ b = a ∧
      ((a = v+h.val*v ∧ L h i y = true) ∨
       (i.val+1 < v ∧ a = v+h.val*v+i.val+1 ∧ L h i y = false) ∨
       (0 < i.val ∧ a = v+h.val*v+i.val)))

theorem listed_iff {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (t : Trip v m) :
    Listed U L t ↔
      (∃ i j p, t = cyc i j p) ∨
      (∃ i z y, (i ∈ U → y = z) ∧ t = pinTrip (m := m) i z y) ∨
      (∃ h i a y, Clause.Allowed (fun i' => L h i' y) i a.val ∧ t = clauseTrip h i a y) := by
  unfold Listed
  constructor
  · rintro (⟨i, j, ha, hy⟩ | ⟨i, z, y, ha, hb, hc, hp⟩ | ⟨h, i, y, hc, hb, hr⟩)
    · rcases hy with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · have coords := cyc_coords i j true
        refine Or.inl ⟨i, j, true, ext3 (ha.trans coords.1.symm) ?_ ?_⟩
        · rw [hb, ha, coords.2.1]
          rfl
        · simpa only [coords.2.2, Bool.not_true, Bool.toNat_false, Nat.add_zero] using hc
      · have coords := cyc_coords i j false
        refine Or.inl ⟨i, j, false, ext3 (ha.trans coords.1.symm) ?_ ?_⟩
        · simpa [coords.2.1, next] using hb
        · simpa only [coords.2.2, Bool.not_false, Bool.toNat_true] using hc
    · have coords := pin_coords (m := m) i z y
      refine Or.inr (Or.inl ⟨i, z, y, hp, ext3 ?_ (hb.trans coords.2.1.symm)
        (hc.trans coords.2.2.symm)⟩)
      cases z <;> simpa [coords.1, pinVal] using ha
    · have pack (a : Fin v) (ha : (t 0).val = v+h.val*v+a.val)
          (allow : Clause.Allowed (fun i' => L h i' y) i a.val) :
          ∃ h i a y, Clause.Allowed (fun i' => L h i' y) i a.val ∧ t = clauseTrip h i a y := by
        have coords := clause_coords h i a y
        refine ⟨h, i, a, y, allow, ext3 ?_ ?_ (hc.trans coords.2.2.symm)⟩
        · simpa only [coords.1, clause_low] using ha
        · simpa only [hb, coords.2.1, clause_low] using ha
      apply Or.inr ∘ Or.inr
      rcases hr with ⟨ha, hl⟩ | ⟨hbnd, ha, hl⟩ | ⟨hbnd, ha⟩
      · let zero : Fin v := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
        exact pack zero (by simpa [zero] using ha) (Or.inl ⟨rfl, hl⟩)
      · let a : Fin v := ⟨i.val+1, hbnd⟩
        exact pack a (by simpa only [a, Nat.add_assoc] using ha)
          (Or.inr (Or.inl ⟨hbnd, rfl, hl⟩))
      · exact pack i ha (Or.inr (Or.inr ⟨hbnd, rfl⟩))
  · rintro (⟨i, j, p, rfl⟩ | ⟨i, z, y, hp, rfl⟩ | ⟨h, i, a, y, hr, rfl⟩)
    · have coords := cyc_coords i j p
      refine Or.inl ⟨i, j, coords.1, ?_⟩
      cases p with
      | true =>
        refine Or.inl ⟨?_, ?_⟩
        · rw [coords.2.1, coords.1]
          rfl
        · simpa only [Bool.not_true, Bool.toNat_false, Nat.add_zero] using coords.2.2
      | false =>
        exact Or.inr ⟨by simpa [next] using coords.2.1,
          by simpa only [Bool.not_false, Bool.toNat_true] using coords.2.2⟩
    · have coords := pin_coords (m := m) i z y
      exact Or.inr (Or.inl ⟨i, z, y, by cases z <;> simpa [pinVal] using coords.1,
        coords.2.1, coords.2.2, hp⟩)
    · have coords := clause_coords h i a y
      refine Or.inr (Or.inr ⟨h, i, y, coords.2.2, coords.2.1.trans coords.1.symm, ?_⟩)
      rw [coords.1, clause_low]
      rcases hr with ⟨ha, hl⟩ | ⟨hbnd, ha, hl⟩ | ⟨hbnd, ha⟩
      · exact Or.inl ⟨by simp only [ha, Nat.add_zero], hl⟩
      · exact Or.inr (Or.inl ⟨hbnd, by simp only [ha, Nat.add_assoc], hl⟩)
      · exact Or.inr (Or.inr ⟨hbnd, by rw [ha]⟩)

end PEqualNP.Outside.L_meta_61135.Core
