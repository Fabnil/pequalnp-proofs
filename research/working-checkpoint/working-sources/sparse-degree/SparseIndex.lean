import SparseBase
import DegreeBase

namespace PEqualNP.SparseDegree

open PEqualNP.SparseTriples PEqualNP.Outside.L_meta_61142_aux

variable {v m : Nat} {len : Fin m → Nat}

def width (v : Nat) {m : Nat} (len : Fin m → Nat) := 3*v + 2*occurrences len + m

private theorem card_left (v : Nat) {m : Nat} (len : Fin m → Nat) :
    Fintype.card (Left v len) = width v len := by
  simp only [Left, Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, card_occurrences, width]
  omega

private theorem budget_le_width (v : Nat) {m : Nat} (len : Fin m → Nat) :
    budget v len ≤ width v len := by unfold budget slots width; omega

noncomputable def leftEmbed (v : Nat) {m : Nat} (len : Fin m → Nat) :
    Left v len ↪ Fin (width v len) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (card_left v len).le)

noncomputable def middleEmbed (v : Nat) {m : Nat} (len : Fin m → Nat) :
    Middle v len ↪ Fin (width v len) :=
  (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (card_middle (v := v) (len := len) ▸ budget_le_width v len))

noncomputable def rightEmbed (v : Nat) {m : Nat} (len : Fin m → Nat) :
    Right v len ↪ Fin (width v len) :=
  (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (card_right (v := v) (len := len) ▸ budget_le_width v len))

noncomputable def encodeTrip (t : Triple v len) : Fin 3 → Fin (width v len) :=
  ![leftEmbed v len t.1, middleEmbed v len t.2.1, rightEmbed v len t.2.2]

theorem encodeTrip_injective : Function.Injective (encodeTrip (v := v) (len := len)) := by
  intro t u eq
  have a : t.1 = u.1 := (leftEmbed v len).injective (congrFun eq 0)
  have b : t.2.1 = u.2.1 := (middleEmbed v len).injective (congrFun eq 1)
  have c : t.2.2 = u.2.2 := (rightEmbed v len).injective (congrFun eq 2)
  exact Prod.ext a (Prod.ext b c)

variable (U : Finset (Fin v)) (F : Formula v m len)

noncomputable def count := (Board U F).card

noncomputable def enum : Fin (count U F) ≃ {t // t ∈ Board U F} :=
  (finCongr (by simp [count])).trans (Fintype.equivFin _).symm

noncomputable def E (r : Fin (count U F)) : Fin 3 → Fin (width v len) :=
  encodeTrip (enum U F r).val

private theorem enum_val_injective :
    Function.Injective (fun r => (enum U F r).val) :=
  fun _ _ e => (enum U F).injective (Subtype.ext e)

theorem E_injective : Function.Injective (E U F) := by
  intro r s e
  exact enum_val_injective U F (encodeTrip_injective e)

private noncomputable def leftAsked (X : Fin v → Bool) : Finset (Left v len) := by
  classical
  exact Finset.univ.filter (Required X)

noncomputable def menu (X : Fin v → Bool) : Fin 3 → Finset (Fin (width v len)) :=
  ![(leftAsked X).image (leftEmbed v len),
    Finset.univ.image (middleEmbed v len), Finset.univ.image (rightEmbed v len)]

noncomputable def fromIndex (S : Finset (Fin (count U F))) : Finset (Triple v len) := by
  classical
  exact S.image fun r => (enum U F r).val

noncomputable def toIndex (W : Finset (Triple v len)) : Finset (Fin (count U F)) := by
  classical
  exact (W ∩ Board U F).attach.image fun t =>
    (enum U F).symm ⟨t.val, (Finset.mem_inter.mp t.property).2⟩

theorem mem_fromIndex {S : Finset (Fin (count U F))} {t : Triple v len} :
    t ∈ fromIndex U F S ↔ ∃ r ∈ S, (enum U F r).val = t := by
  classical
  exact Finset.mem_image

theorem mem_toIndex {W : Finset (Triple v len)} {r : Fin (count U F)} :
    r ∈ toIndex U F W ↔ (enum U F r).val ∈ W := by
  classical
  constructor
  · intro hr
    obtain ⟨t, _, he⟩ := Finset.mem_image.mp hr
    have e := congrArg (fun s => (enum U F s).val) he
    rw [Equiv.apply_symm_apply] at e
    exact e ▸ (Finset.mem_inter.mp t.property).1
  · intro hr
    let t : ↥(W ∩ Board U F) :=
      ⟨(enum U F r).val, Finset.mem_inter.mpr ⟨hr,(enum U F r).property⟩⟩
    refine Finset.mem_image.mpr ⟨t,Finset.mem_attach _ t,?_⟩
    apply (enum U F).injective
    rw [Equiv.apply_symm_apply]

theorem from_to (W : Finset (Triple v len)) (sub : W ⊆ Board U F) :
    fromIndex U F (toIndex U F W) = W := by
  ext t
  rw [mem_fromIndex]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact (mem_toIndex U F).mp hr
  · intro ht
    let r := (enum U F).symm ⟨t, sub ht⟩
    have value : (enum U F r).val = t := by
      simp [r]
    exact ⟨r,(mem_toIndex U F).mpr (value.symm ▸ ht),value⟩

theorem to_from (S : Finset (Fin (count U F))) :
    toIndex U F (fromIndex U F S) = S := by
  ext r
  rw [mem_toIndex, mem_fromIndex]
  constructor
  · rintro ⟨s,hs,same⟩
    exact enum_val_injective U F same ▸ hs
  · exact fun hr => ⟨r,hr,rfl⟩

private theorem filter_count {α : Type} [DecidableEq α] (S : Finset (Fin (count U F)))
    (coord : Triple v len → α) (a : α) :
    ((fromIndex U F S).filter (fun t => coord t = a)).card =
      (S.filter (fun r => coord (enum U F r).val = a)).card := by
  classical
  have imageEq : (fromIndex U F S).filter (fun t => coord t = a) =
      fromIndex U F (S.filter (fun r => coord (enum U F r).val = a)) := by
    ext t
    simp only [Finset.mem_filter, mem_fromIndex]
    constructor
    · rintro ⟨⟨r,hr,he⟩,ha⟩
      exact ⟨r,⟨hr,he.symm ▸ ha⟩,he⟩
    · rintro ⟨r,⟨hr,ha⟩,he⟩
      exact ⟨⟨r,hr,he⟩,he ▸ ha⟩
  rw [imageEq, fromIndex, Finset.card_image_of_injective _ (enum_val_injective U F)]

private theorem raw_bank_exact {T α : Type} [DecidableEq α]
    (W : Finset T) (coord : T → α) (asked : Finset α) :
    (∀ a, (W.filter (fun t => coord t = a)).card = if a ∈ asked then 1 else 0) ↔
      (∀ a, a ∈ asked ↔ ∃ t ∈ W, coord t = a) ∧ Set.InjOn coord W := by
  classical
  constructor
  · intro h
    have atMost (a : α) : (W.filter (fun t => coord t = a)).card ≤ 1 := by
      rw [h]
      split <;> omega
    refine ⟨fun a => ?_, ?_⟩
    · have cert : (W.filter (fun t => coord t = a)).Nonempty ↔ a ∈ asked := by
        rw [← Finset.card_pos, h]
        by_cases ha : a ∈ asked <;> simp [ha]
      simpa only [Finset.Nonempty, Finset.mem_filter] using cert.symm
    · intro t ht u hu same
      exact (Finset.card_le_one.mp (atMost (coord u))) t
        (Finset.mem_filter.mpr ⟨ht,same⟩) u (Finset.mem_filter.mpr ⟨hu,rfl⟩)
  · rintro ⟨covers, separate⟩ a
    have atMost : (W.filter (fun t => coord t = a)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro t ht u hu
      obtain ⟨ht,et⟩ := Finset.mem_filter.mp ht
      obtain ⟨hu,eu⟩ := Finset.mem_filter.mp hu
      exact separate ht hu (et.trans eu.symm)
    by_cases ha : a ∈ asked
    · obtain ⟨t,ht,et⟩ := (covers a).mp ha
      have positive := Finset.card_pos.mpr
        (show (W.filter (fun t => coord t = a)).Nonempty from
          ⟨t,Finset.mem_filter.mpr ⟨ht,et⟩⟩)
      rw [ite_eq_left ha]
      omega
    · rw [ite_eq_right ha, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      exact ha ((covers a).mpr ⟨t,ht'.1,ht'.2⟩)

private theorem bank_exact {α : Type} [DecidableEq α] (S : Finset (Fin (count U F)))
    (coord : Triple v len → α) (ren : α ↪ Fin (width v len)) (asked : Finset α) :
    (∀ j, (S.filter (fun r => ren (coord (enum U F r).val) = j)).card =
      if j ∈ asked.image ren then 1 else 0) ↔
    (∀ a, a ∈ asked ↔ ∃ t ∈ fromIndex U F S, coord t = a) ∧
      Set.InjOn coord (fromIndex U F S) := by
  classical
  have mem (a : α) : ren a ∈ asked.image ren ↔ a ∈ asked := by
    simp [Finset.mem_image, ren.injective.eq_iff]
  have matchCount (a : α) :
      (S.filter (fun r => ren (coord (enum U F r).val) = ren a)).card =
      ((fromIndex U F S).filter (fun t => coord t = a)).card := by
    rw [filter_count U F S coord a]
    simp only [ren.injective.eq_iff]
  rw [← raw_bank_exact]
  constructor
  · intro h a
    rw [← matchCount a, h]
    simp only [mem]
  · intro h j
    by_cases available : ∃ a, ren a = j
    · obtain ⟨a,rfl⟩ := available
      rw [matchCount, h]
      simp only [mem]
    · have unasked : j ∉ asked.image ren := by
        intro hj
        obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hj
        exact available ⟨a,ha⟩
      rw [ite_eq_right unasked, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact available ⟨coord (enum U F r).val, (Finset.mem_filter.mp hr).2⟩

private theorem separate_right {X : Fin v → Bool} {W : Finset (Triple v len)}
    (cover : Covers X W) : Set.InjOn (fun t : Triple v len => t.2.2) W := by
  apply Finset.injOn_of_card_image_eq
  have surj : W.image (fun t => t.2.2) = Finset.univ := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact cover.2.2.2 c
  rw [surj, Finset.card_univ, card_right, cover_card cover]

theorem old_iff (X : Fin v → Bool) (S : Finset (Fin (count U F))) :
    oldF (width v len) (count U F) (E U F) (menu X) S ↔
      Covers X (fromIndex U F S) := by
  classical
  let W := fromIndex U F S
  have first := bank_exact U F S (fun t => t.1) (leftEmbed v len) (leftAsked X)
  have second := bank_exact U F S (fun t => t.2.1) (middleEmbed v len) Finset.univ
  have third := bank_exact U F S (fun t => t.2.2) (rightEmbed v len) Finset.univ
  constructor
  · intro old
    have a := first.mp (old 0)
    have b := second.mp (old 1)
    have c := third.mp (old 2)
    have cap : W.card ≤ budget v len := by
      rw [← Finset.card_image_of_injOn b.2, ← card_middle (v := v) (len := len)]
      exact Finset.card_le_univ _
    refine ⟨cap, ?_, fun j => (b.1 j).mp (Finset.mem_univ _),
      fun j => (c.1 j).mp (Finset.mem_univ _)⟩
    intro j
    simpa [leftAsked] using a.1 j
  · intro cover i j
    fin_cases i
    · exact first.mpr ⟨fun a => by simpa [leftAsked] using cover.2.1 a,
        separate_left cover⟩ j
    · exact second.mpr ⟨fun b => iff_of_true (Finset.mem_univ _) (cover.2.2.1 b),
        separate_middle cover⟩ j
    · exact third.mpr ⟨fun c => iff_of_true (Finset.mem_univ _) (cover.2.2.2 c),
        separate_right cover⟩ j

end PEqualNP.SparseDegree
