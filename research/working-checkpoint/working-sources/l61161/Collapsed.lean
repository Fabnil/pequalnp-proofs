namespace PEqualNP.Outside.L_meta_61161.Collapsed

open Base
open Classical

noncomputable section

variable {n : Nat} {D E : Finset (Fin n × Fin n)}

private theorem mem_rows_iff {x : Fin n} :
    x ∈ rows D ↔ ∃ y, (x,y) ∈ D := by
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩, hab, hax⟩ := Finset.mem_image.mp hx
    change a = x at hax
    subst a
    exact ⟨b, hab⟩
  · rintro ⟨y, hy⟩
    exact Finset.mem_image.mpr ⟨(x,y), hy, rfl⟩

private theorem mem_cols_iff {y : Fin n} :
    y ∈ cols D ↔ ∃ x, (x,y) ∈ D := by
  constructor
  · intro hy
    obtain ⟨⟨a,b⟩, hab, hby⟩ := Finset.mem_image.mp hy
    change b = y at hby
    subst b
    exact ⟨a, hab⟩
  · rintro ⟨x, hx⟩
    exact Finset.mem_image.mpr ⟨(x,y), hx, rfl⟩

private theorem card_cols (hD : Rook D) : (cols D).card = D.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  exact hD a ha b hb (Or.inr hab)

private theorem mask_row_of_mem (hD : Rook D) {x c j : Fin n} (hc : (x,c) ∈ D) :
    mask D (x,j) ↔ j ∈ cols D ∧ j ≠ c := by
  have hx : x ∈ rows D := mem_rows_iff.mpr ⟨c, hc⟩
  simp only [mask, Off, Blank, hx, true_and, not_true_eq_false, false_and, or_false]
  constructor
  · rintro ⟨hj, hn⟩
    exact ⟨hj, fun h => hn (by rwa [h])⟩
  · rintro ⟨hj, hne⟩
    refine ⟨hj, fun hd => ?_⟩
    exact hne (congrArg Prod.snd (hD _ hd _ hc (Or.inl rfl)))

private theorem mask_row_of_notMem {x j : Fin n} (hx : x ∉ rows D) :
    mask D (x,j) ↔ j ∉ cols D := by
  simp [mask, Off, Blank, hx]

private theorem row_large (hD : Rook D) (hr : 3 ≤ D.card) (x : Fin n) :
    x ∈ rows D ↔
    ∃ y j k, mask D (x,j) ∧ mask D (y,j) ∧ mask D (x,k) ∧ ¬mask D (y,k) := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := mem_rows_iff.mp hx
    have hc' : c ∈ cols D := mem_cols_iff.mpr ⟨x, hc⟩
    have hsize := card_cols hD
    have h₁ : 0 < ((cols D).erase c).card := by
      rw [Finset.card_erase_of_mem hc']
      omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp h₁
    have h₂ : 0 < (((cols D).erase c).erase d).card := by
      rw [Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hc']
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h₂
    obtain ⟨hjD, hjc⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).symm
    have hjd : j ≠ d := (Finset.mem_erase.mp hj).1
    obtain ⟨hdc, hdD⟩ := Finset.mem_erase.mp hd
    obtain ⟨y, hy⟩ := mem_cols_iff.mp hdD
    exact ⟨y, j, d, (mask_row_of_mem hD hc).mpr ⟨hjD, hjc⟩,
      (mask_row_of_mem hD hy).mpr ⟨hjD, hjd⟩, (mask_row_of_mem hD hc).mpr ⟨hdD, hdc⟩,
      fun h => ((mask_row_of_mem hD hy).mp h).2 rfl⟩
  · rintro ⟨y, j, k, hxj, hyj, hxk, hyk⟩
    by_contra hx
    have hj : j ∉ cols D := (mask_row_of_notMem hx).mp hxj
    have hy : y ∉ rows D := by
      intro hy
      obtain ⟨d, hd⟩ := mem_rows_iff.mp hy
      exact hj ((mask_row_of_mem hD hd).mp hyj).1
    exact hyk ((mask_row_of_notMem hy).mpr ((mask_row_of_notMem hx).mp hxk))

private theorem row_two (hD : Rook D) (hr : D.card = 2) (hn : n ≠ 3) (x : Fin n) :
    x ∈ rows D ↔ (Finset.univ.filter (fun y : Fin n => mask D (x,y))).card = 1 := by
  have hcard : (cols D).card = 2 := (card_cols hD).trans hr
  by_cases hx : x ∈ rows D
  · obtain ⟨c, hc⟩ := mem_rows_iff.mp hx
    have hc' : c ∈ cols D := mem_cols_iff.mpr ⟨x, hc⟩
    have he : (Finset.univ.filter (fun y : Fin n => mask D (x,y))) = (cols D).erase c := by
      ext y
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
        using (mask_row_of_mem hD (j := y) hc)
    simp [hx, he, Finset.card_erase_of_mem hc', hcard]
  · have he : (Finset.univ.filter (fun y : Fin n => mask D (x,y))) = (cols D)ᶜ := by
      ext y
      simp [mask_row_of_notMem hx]
    have hcnt : (Finset.univ.filter (fun y : Fin n => mask D (x,y))).card = n-2 := by
      rw [he, Finset.card_compl, Fintype.card_fin, hcard]
    have hne : n-2 ≠ 1 := by omega
    simp [hx, hcnt, hne]

private theorem sameRows (hD : Rook D) (hE : Rook E) (hs : D.card = E.card) (hr : 2 ≤ D.card)
    (hsmall : D.card ≠ 2 ∨ n ≠ 3) (hm : ∀ z, mask D z ↔ mask E z) : rows D = rows E := by
  ext x
  by_cases ht : D.card = 2
  · have hn := hsmall.resolve_left (not_ne_iff.mpr ht)
    rw [row_two hD ht hn x, row_two hE (hs.symm.trans ht) hn x]
    have hf : (Finset.univ.filter (fun y : Fin n => mask D (x,y))) =
        Finset.univ.filter (fun y : Fin n => mask E (x,y)) := by
      exact Finset.filter_congr fun y _ => hm (x,y)
    rw [hf]
  · have h3D : 3 ≤ D.card := by omega
    have h3E : 3 ≤ E.card := by omega
    simp only [row_large hD h3D, row_large hE h3E, hm]

private def transpose (D : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  D.image Prod.swap

private theorem mem_transpose {z : Fin n × Fin n} : z ∈ transpose D ↔ z.swap ∈ D := by
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    simpa using hw
  · intro hz
    exact Finset.mem_image.mpr ⟨z.swap, hz, by simp⟩

private theorem rook_transpose (hD : Rook D) : Rook (transpose D) := by
  intro a ha b hb hab
  apply Prod.swap_injective
  apply hD _ (mem_transpose.mp ha) _ (mem_transpose.mp hb)
  rcases hab with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem card_transpose : (transpose D).card = D.card :=
  Finset.card_image_of_injective _ Prod.swap_injective

private theorem rows_transpose : rows (transpose D) = cols D := by
  simp [rows, cols, transpose, Finset.image_image, Function.comp_def]

private theorem cols_transpose : cols (transpose D) = rows D := by
  simp [rows, cols, transpose, Finset.image_image, Function.comp_def]

private theorem mask_transpose (z : Fin n × Fin n) : mask (transpose D) z ↔ mask D z.swap := by
  simp only [mask, Off, Blank, rows_transpose, cols_transpose, mem_transpose, Prod.fst_swap, Prod.snd_swap]
  tauto

theorem identify (hD : Rook D) (hE : Rook E) (hs : D.card = E.card) (hr : 2 ≤ D.card)
    (hsmall : D.card ≠ 2 ∨ n ≠ 3) (hm : ∀ z, mask D z ↔ mask E z) : D = E := by
  have hR : rows D = rows E := sameRows hD hE hs hr hsmall hm
  have hC : cols D = cols E := by
    have hmask : ∀ z, mask (transpose D) z ↔ mask (transpose E) z := by
      intro z
      simpa only [mask_transpose] using hm z.swap
    have hS := sameRows (rook_transpose hD) (rook_transpose hE)
      (by simpa only [card_transpose] using hs) (by simpa only [card_transpose] using hr)
      (by simpa only [card_transpose] using hsmall) hmask
    simpa only [rows_transpose] using hS
  ext z
  have hd : z ∈ D → z.1 ∈ rows E ∧ z.2 ∈ cols E := by
    intro hz
    rw [← hR, ← hC]
    exact ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  have he : z ∈ E → z.1 ∈ rows E ∧ z.2 ∈ cols E := by
    intro hz
    exact ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  have h := hm z
  simp only [mask, Off, Blank, hR, hC] at h
  tauto

end

end PEqualNP.Outside.L_meta_61161.Collapsed
