import Mathlib.Data.Fintype.Card

namespace MinimalCover4975

variable {N q : ℕ} (I : Fin N → Fin N → Prop) [DecidableRel I]

def labels (Y : Finset (Fin N)) : Finset ℕ :=
  (Finset.univ.filter (fun p => ∃ l ∈ Y, I p l)).image Fin.val ∪
    (Finset.univ.filter (fun l => l ∉ Y)).image (fun l => N + l.val)

theorem mem_point (Y : Finset (Fin N)) (p : Fin N) :
    p.val ∈ labels I Y ↔ ∃ l ∈ Y, I p l := by
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨p', hp', heq⟩ := Finset.mem_image.mp hp
      have hp_eq : p' = p := Fin.ext heq
      simpa only [hp_eq] using (Finset.mem_filter.mp hp').2
    · obtain ⟨l, _, heq⟩ := Finset.mem_image.mp hp
      have hp_lt := p.isLt
      omega
  · intro hp
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, by simp [hp], rfl⟩)

theorem mem_line (Y : Finset (Fin N)) (l : Fin N) :
    N + l.val ∈ labels I Y ↔ l ∉ Y := by
  constructor
  · intro hl
    rcases Finset.mem_union.mp hl with hl | hl
    · obtain ⟨p, _, heq⟩ := Finset.mem_image.mp hl
      have hp_lt := p.isLt
      omega
    · obtain ⟨l', hl', heq⟩ := Finset.mem_image.mp hl
      have hl_eq : l' = l := Fin.ext (Nat.add_left_cancel heq)
      simpa only [hl_eq] using (Finset.mem_filter.mp hl').2
  · intro hl
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, by simp [hl], rfl⟩)

theorem covers (Y : Finset (Fin N)) {p l : Fin N} (h : I p l) :
    p.val ∈ labels I Y ∨ N + l.val ∈ labels I Y := by
  by_cases hl : l ∈ Y
  · exact Or.inl ((mem_point I Y p).mpr ⟨l, hl, h⟩)
  · exact Or.inr ((mem_line I Y l).mpr hl)

theorem exists_private_point
    (degree : ∀ l, Fintype.card {p // I p l} = q + 1)
    (unique : ∀ p p', p ≠ p' → ∃! r, I p r ∧ I p' r)
    (Y : Finset (Fin N)) (hY : Y.card ≤ q) {l : Fin N} (hl : l ∉ Y) :
    ∃ p, I p l ∧ ∀ r ∈ Y, ¬ I p r := by
  classical
  by_contra hex
  have hmeet (p : {p // I p l}) : ∃ r ∈ Y, I p.val r := by
    by_contra h
    exact hex ⟨p.val, p.property, fun r hr hi => h ⟨r, hr, hi⟩⟩
  let pick (p : {p // I p l}) : {r // r ∈ Y} :=
    ⟨(hmeet p).choose, (hmeet p).choose_spec.1⟩
  have hI (p : {p // I p l}) : I p.val (pick p).val := (hmeet p).choose_spec.2
  have hinj : Function.Injective pick := by
    intro p p' heq
    by_contra hne
    have hval : p.val ≠ p'.val := fun h => hne (Subtype.ext h)
    obtain ⟨r, _, hu⟩ := unique p.val p'.val hval
    have hlr : l = r := hu l ⟨p.property, p'.property⟩
    have hpr : (pick p).val = r :=
      hu _ ⟨hI p, heq.symm ▸ hI p'⟩
    exact hl ((hpr.trans hlr.symm) ▸ (pick p).property)
  have hcard := Fintype.card_le_of_injective pick hinj
  rw [degree l, Fintype.card_coe] at hcard
  omega

theorem subset_of_cover
    (degree : ∀ l, Fintype.card {p // I p l} = q + 1)
    (unique : ∀ p p', p ≠ p' → ∃! r, I p r ∧ I p' r)
    (Y : Finset (Fin N)) (hY : Y.card ≤ q) {S : Finset ℕ}
    (hcover : ∀ p l, I p l → p.val ∈ S ∨ N + l.val ∈ S)
    (hpoint : ∀ p : Fin N, p.val ∈ S → ∃ l ∈ Y, I p l)
    (hline : ∀ l : Fin N, N + l.val ∈ S → l ∉ Y) :
    labels I Y ⊆ S := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l, hl, hi⟩ := (Finset.mem_filter.mp hp).2
    exact (hcover p l hi).resolve_right (fun hs => hline l hs hl)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p, hp, hno⟩ := exists_private_point I degree unique Y hY (Finset.mem_filter.mp hl).2
    exact (hcover p l hp).resolve_left (fun hs => by
      obtain ⟨r, hr, hi⟩ := hpoint p hs
      exact hno r hr hi)

theorem eq_of_cover_subset
    (degree : ∀ l, Fintype.card {p // I p l} = q + 1)
    (unique : ∀ p p', p ≠ p' → ∃! r, I p r ∧ I p' r)
    (Y : Finset (Fin N)) (hY : Y.card ≤ q) {S : Finset ℕ}
    (hcover : ∀ p l, I p l → p.val ∈ S ∨ N + l.val ∈ S)
    (hsub : S ⊆ labels I Y) :
    S = labels I Y :=
  le_antisymm hsub (subset_of_cover I degree unique Y hY hcover
    (fun p hp => (mem_point I Y p).mp (hsub hp))
    (fun l hl => (mem_line I Y l).mp (hsub hl)))

end MinimalCover4975

#print axioms MinimalCover4975.eq_of_cover_subset
