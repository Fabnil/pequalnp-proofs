namespace PEqualNP.Outside.L_meta_61134.Core

private theorem recovery_le_D (v m : Nat) : v ≤ D v m := by
  have bound := Nat.mul_le_mul_left v (show 1 ≤ m + 1 by omega)
  simpa using bound

private def requestedNumber {v m : Nat} (X : Fin v → Bool) (bank : Fin 3)
    (j : Fin (Q v m)) : Nat :=
  if hj : j.val < v then
    if bank.val = 0 ∧ X ⟨j.val, hj⟩ = true then Q v m + j.val else j.val
  else j.val

private def requestedIndex {v m : Nat} (X : Fin v → Bool) (bank : Fin 3)
    (j : Fin (Q v m)) : Fin (N v m) :=
  ⟨requestedNumber X bank j, by
    simp only [requestedNumber, N]
    have bound := j.isLt
    split_ifs <;> omega⟩

private theorem requestedIndex_injective {v m : Nat} (X : Fin v → Bool) (bank : Fin 3) :
    Function.Injective (requestedIndex (m := m) X bank) := by
  intro j k same
  apply Fin.ext
  have numbers : requestedNumber X bank j = requestedNumber X bank k := congrArg Fin.val same
  have hj := j.isLt
  have hk := k.isLt
  simp only [requestedNumber] at numbers
  split_ifs at numbers <;> omega

private theorem requestedIndex_mem {v m : Nat} (X : Fin v → Bool) (bank : Fin 3)
    (j : Fin (Q v m)) : Requested X bank (requestedIndex X bank j) := by
  by_cases hb : bank.val = 0
  · simp only [Requested, hb, ite_true]
    by_cases hj : j.val < v
    · let i : Fin v := ⟨j.val, hj⟩
      refine Or.inr ⟨i, ?_⟩
      cases hi : X i with
      | false => exact Or.inl ⟨rfl, by simp [requestedIndex, requestedNumber, hj, hb, i, hi]⟩
      | true => exact Or.inr ⟨rfl, by simp [requestedIndex, requestedNumber, hj, hb, i, hi]⟩
    · exact Or.inl ⟨by simpa [requestedIndex, requestedNumber, hj] using Nat.le_of_not_gt hj,
        by simp [requestedIndex, requestedNumber, hj]⟩
  · have value : requestedNumber X bank j = j.val := by
      by_cases hj : j.val < v <;> simp [requestedNumber, hj, hb]
    simp [Requested, hb, requestedIndex, value]

private theorem cover_image_card_lower {v m : Nat} {X : Fin v → Bool}
    {W : Finset (Trip v m)} (h : Covers X W) (bank : Fin 3) :
    Q v m ≤ (W.image fun t => t bank).card := by
  have sub : (Finset.univ : Finset (Fin (Q v m))).image (requestedIndex X bank) ⊆
      W.image (fun t => t bank) := by
    intro j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨t, ht, hbank⟩ := (h.2 bank _).mp (requestedIndex_mem X bank k)
    exact Finset.mem_image.mpr ⟨t, ht, hbank⟩
  have card := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ (requestedIndex_injective X bank),
    Finset.card_univ, Fintype.card_fin] at card

theorem cover_card {v m : Nat} {X : Fin v → Bool} {W : Finset (Trip v m)}
    (h : Covers X W) : W.card = Q v m := by
  exact le_antisymm h.1 ((cover_image_card_lower h 0).trans Finset.card_image_le)

theorem cover_inj {v m : Nat} {X : Fin v → Bool} {W : Finset (Trip v m)}
    (h : Covers X W) (bank : Fin 3) : Set.InjOn (fun t : Trip v m => t bank) W := by
  apply Finset.injOn_of_card_image_eq
  exact le_antisymm Finset.card_image_le (h.1.trans (cover_image_card_lower h bank))

theorem cycles {v m : Nat} {X Y : Fin v → Bool} {W : Finset (Trip v m)}
    (h : Covers X W) (hr : ∀ i, Y i = true ↔ Reads W i)
    (hshape : ∀ t ∈ W, (∃ i j p, t = cyc i j p) ∨
      (∃ i z y, t = pinTrip (m := m) i z y) ∨ (∃ h i a y, t = clauseTrip h i a y)) :
    ∀ i j, cyc i j (Y i) ∈ W := by
  classical
  intro i
  have some_cycle (j : Fin (m + 1)) : ∃ p, cyc i j p ∈ W := by
    have requested : Requested X 0 (cyc i j false 0) := by
      change (_ ∧ _) ∨ _
      refine Or.inl ?_
      rw [(cyc_coords i j false).1]
      simp only [Q]
      have front := recovery_le_D v m
      have slotBound := slot_lt i j.val j.isLt
      constructor <;> omega
    obtain ⟨t, ht, first⟩ := (h.2 0 _).mp requested
    have value : (t 0).val = D v m + slot i j.val :=
      (congrArg Fin.val first).trans (cyc_coords i j false).1
    rcases hshape t ht with ⟨i', j', p, rfl⟩ | ⟨i', z, y, rfl⟩ | ⟨c, i', a, y, rfl⟩
    · rw [(cyc_coords i' j' p).1] at value
      have sides := slot_inj (i := i') (i' := i) j'.isLt j.isLt (by omega)
      have stage : j' = j := Fin.ext sides.2
      rw [sides.1, stage] at ht
      exact ⟨p, ht⟩
    · rw [(pin_coords (m := m) i' z y).1] at value
      have rawBound := front_lt (m := m) i'
      have slotBound := slot_lt i j.val j.isLt
      cases z <;> simp [pinVal, Q] at value <;> omega
    · rw [(clause_coords c i' a y).1] at value
      have bound := low_lt (clauseSlot c) a
      omega
  let p (j : Fin (m+1)) : Bool := Classical.choose (some_cycle j)
  have present (j : Fin (m+1)) : cyc i j (p j) ∈ W :=
    Classical.choose_spec (some_cycle j)
  have stage_value (j : Fin (m+1)) : (if p j then j else next j).val =
      if p j then j.val else (j.val + 1) % (m+1) := by
    cases p j <;> simp [next]
  have stage_inj : Function.Injective (fun j : Fin (m+1) =>
      if p j then j.val else (j.val + 1) % (m+1)) := by
    intro j k same
    change (if p j then j.val else (j.val + 1) % (m+1)) =
      (if p k then k.val else (k.val + 1) % (m+1)) at same
    have sameSecond : cyc i j (p j) 1 = cyc i k (p k) 1 := by
      apply Fin.ext
      rw [(cyc_coords i j (p j)).2.1, (cyc_coords i k (p k)).2.1,
        stage_value j, stage_value k, same]
    have eq := cover_inj h 1 (present j) (present k) sameSecond
    have first := congrArg (fun t : Trip v m => (t 0).val) eq
    change (cyc i j (p j) 0).val = (cyc i k (p k) 0).val at first
    rw [(cyc_coords i j (p j)).1, (cyc_coords i k (p k)).1] at first
    exact Fin.ext (slot_inj (i := i) (i' := i) j.isLt k.isLt (by omega)).2
  have uniform := Cycle.constant_of_injective m p stage_inj
  have read_mode : Reads W i ↔ p 0 = true := by
    constructor
    · rintro ⟨t, ht, first, last⟩
      have sameFirst : t 0 = cyc i 0 (p 0) 0 :=
        Fin.ext (first.trans (cyc_coords i 0 (p 0)).1.symm)
      have same := cover_inj h 0 ht (present 0) sameFirst
      rw [same, (cyc_coords i 0 (p 0)).2.2] at last
      cases bit : p 0 with
      | false => simp [bit] at last
      | true => rfl
    · intro bit
      exact ⟨cyc i 0 (p 0), present 0, (cyc_coords i 0 (p 0)).1, by
        rw [(cyc_coords i 0 (p 0)).2.2, bit]
        simp⟩
  have mode : p 0 = Y i := by
    have same := (hr i).trans read_mode
    cases bit : p 0 <;> cases val : Y i <;> simp [bit, val] at same ⊢
  intro j
  simpa only [uniform j, mode] using present j

end PEqualNP.Outside.L_meta_61134.Core
