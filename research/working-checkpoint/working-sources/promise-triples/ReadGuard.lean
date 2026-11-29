import PinnedTransfer

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples (Formula Slot Middle slots occurrences)
open PEqualNP.SparseDegree (middleEmbed width count E menu)
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135.Compiler (Sig input)
open PEqualNP.Outside.L_meta_61135.Inputs (wire_prefix)
open PEqualNP.Outside.L_meta_61145

variable {h s v m : Nat} {len : Fin m → Nat}

private theorem requested_row {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {X : Fin v → Bool} {W : Finset Triple}
    (cover : GirthCover hs K U F X W) (j : Fin (width v len))
    (required : j ∈ menu (len := len) X 1) : ∃ t ∈ W, t 1 = j.val := by
  classical
  have active : IsActive (3*s*count U F) (menu (len := len) X) 1 j.val :=
    Or.inl ⟨j,required,rfl⟩
  have card := cover.2 1 j.val
  rw [ite_eq_left active] at card
  let filtered := @Finset.filter Triple (fun t => t 1 = j.val)
    (fun _ => Classical.propDecidable _) W
  change filtered.card = 1 at card
  have someRow : filtered.Nonempty := by
    apply Finset.card_pos.mp
    rw [card]
    decide
  obtain ⟨t,ht⟩ := someRow
  have both := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp ht
  exact ⟨t,both.1,both.2⟩

theorem read_guard (hs : 0 < s) (K : Switch h s) (A : Sig v)
    {U : Finset (Fin v)} {F : Formula v m len} {C : Circuit}
    (nonempty : 0 < slots v len) (tap : GirthRow hs K U F → Fin (v+2+C.size))
    (rules : ∀ X : Fin v → Bool, ∃ W : Finset Triple,
      (if A X then GirthCover hs K U F X W else W = ∅) ∧
      ∀ t : GirthRow hs K U F, (C.wires (input X)).getD (tap t).val false = true ↔ t.val ∈ W) :
    ∃ guard : Fin (v+2+C.size), ∀ X : Fin v → Bool,
      (C.wires (input X)).getD guard.val false = A X := by
  classical
  by_cases hit : ∃ X, A X = true
  · obtain ⟨X₀,on₀⟩ := hit
    have slotCard : Fintype.card (Slot v len) = slots v len := by
      simp [Slot, slots, occurrences]
    have hasSlot : Nonempty (Slot v len) := Fintype.card_pos_iff.mp (slotCard.symm ▸ nonempty)
    let b : Middle v len := Sum.inl (Classical.choice hasSlot)
    let j := middleEmbed v len b
    have requested (X : Fin v → Bool) : j ∈ menu (len := len) X 1 := by
      change j ∈ Finset.univ.image (middleEmbed v len)
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
    obtain ⟨W₀,rule₀,_⟩ := rules X₀
    have cover₀ : GirthCover hs K U F X₀ W₀ := by simpa only [ite_eq_left on₀] using rule₀
    obtain ⟨t₀,ht₀,hj₀⟩ := requested_row cover₀ j (requested X₀)
    let r₀ : GirthRow hs K U F := ⟨t₀,cover₀.1 ht₀⟩
    have degree := (girth_board_properties (E := E U F) hs K).2.2.2 1 j.val
    rw [ite_eq_left j.isLt] at degree
    let filtered := @Finset.filter Triple (fun t => t 1 = j.val)
      (fun _ => Classical.propDecidable _) (girthBoard hs K U F)
    have bounded : filtered.card ≤ 1 := degree
    have inFiber {t : Triple} (ht : t ∈ girthBoard hs K U F) (hj : t 1 = j.val) : t ∈ filtered :=
      (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨ht,hj⟩
    have equal {t : Triple} (ht : t ∈ girthBoard hs K U F) (hj : t 1 = j.val) : t = t₀ :=
      Finset.card_le_one.mp bounded t (inFiber ht hj) t₀ (inFiber (cover₀.1 ht₀) hj₀)
    refine ⟨tap r₀,fun X => ?_⟩
    obtain ⟨W,rule,wires⟩ := rules X
    apply Bool.eq_iff_iff.mpr
    rw [wires r₀]
    cases on : A X with
    | false =>
      have empty : W = ∅ := by simpa only [on, Bool.false_eq_true, ite_false] using rule
      simp [empty]
    | true =>
      have cover : GirthCover hs K U F X W := by simpa only [ite_eq_left on] using rule
      obtain ⟨t,ht,hj⟩ := requested_row cover j (requested X)
      have same := equal (cover.1 ht) hj
      change t₀ ∈ W ↔ true = true
      exact iff_of_true (same ▸ ht) rfl
  · refine ⟨⟨v,by omega⟩,fun X => ?_⟩
    have off : A X = false := by
      cases on : A X with
      | false => rfl
      | true => exact (hit ⟨X,on⟩).elim
    rw [off]
    change (C.wires (input X)).getD v false = false
    rw [wire_prefix _ _ (by simp [input])]
    simp [input]

end PEqualNP.SparseGirth
