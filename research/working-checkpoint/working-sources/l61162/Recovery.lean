namespace PEqualNP.Outside.L_meta_61162.Recovery

open Base

variable {n r d : Nat} {D E : Finset (Fin n × Fin n)}
variable {A U V : Finset (Fin n)}

def holes (D : Finset (Fin n × Fin n)) (U V : Finset (Fin n)) : Nat :=
  (D ∩ U.product V).card

private theorem inside_product :
    D ⊆ U.product V ↔ rows D ⊆ U ∧ cols D ⊆ V := by
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Grid.mem_rows.mp hx
      exact (Finset.mem_product.mp (h ha)).1
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Grid.mem_cols.mp hy
      exact (Finset.mem_product.mp (h ha)).2
  · rintro ⟨hr, hc⟩ a ha
    exact Finset.mem_product.mpr ⟨hr (Grid.row_of_mem ha), hc (Grid.col_of_mem ha)⟩

theorem holes_eq_total : holes D U V = D.card ↔ rows D ⊆ U ∧ cols D ⊆ V := by
  rw [← inside_product]
  constructor
  · intro h
    have he : D ∩ U.product V = D :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq h.symm)
    intro z hz
    exact (Finset.mem_inter.mp (he.symm ▸ hz)).2
  · intro h
    rw [holes, Finset.inter_eq_left.mpr h]

private theorem pad_avoiding {B : Finset (Fin n)} {x : Fin n} {k : Nat}
    (sub : B ⊆ A) (hx : x ∈ A) (miss : x ∉ B) (small : B.card ≤ k) (room : k < A.card) :
    ∃ U ⊆ A, U.card = k ∧ B ⊆ U ∧ x ∉ U := by
  have eraseSub : B ⊆ A.erase x := by
    intro a ha
    refine Finset.mem_erase.mpr ⟨?_, sub ha⟩
    rintro rfl
    exact miss ha
  have eraseRoom : k ≤ (A.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨U, hB, hA, hcard⟩ := Finset.exists_subsuperset_card_eq eraseSub small eraseRoom
  exact ⟨U, hA.trans (Finset.erase_subset _ _), hcard, hB,
    fun he => (Finset.mem_erase.mp (hA he)).1 rfl⟩

private theorem projection_sub (hD : Rook D) (subD : D ⊆ A.product A)
    (subE : E ⊆ A.product A) (cardD : D.card = r) (cardE : E.card = r)
    (hd : 2 ≤ d) (room : r + d ≤ A.card)
    (test : ∀ U V : Finset (Fin n), U ⊆ A → V ⊆ A →
      U.card = r+d-1 → V.card = r+d-1 → holes D U V = r → holes E U V = r) :
    rows E ⊆ rows D ∧ cols E ⊆ cols D := by
  classical
  have hDsub := inside_product.mp subD
  have hEsub := inside_product.mp subE
  have rc : (rows D).card ≤ r+d-1 := by rw [Grid.rows_card hD, cardD]; omega
  have cc : (cols D).card ≤ r+d-1 := by rw [Grid.cols_card hD, cardD]; omega
  have target : r+d-1 < A.card := by omega
  obtain ⟨U₀, hUr, hUA, hUc⟩ :=
    Finset.exists_subsuperset_card_eq hDsub.1 rc target.le
  obtain ⟨V₀, hVc, hVA, hVcard⟩ :=
    Finset.exists_subsuperset_card_eq hDsub.2 cc target.le
  constructor
  · intro x hx
    by_contra miss
    obtain ⟨U, hU, hcard, hfill, hxU⟩ :=
      pad_avoiding hDsub.1 (hEsub.1 hx) miss rc target
    have hh : holes D U V₀ = r := (holes_eq_total.mpr ⟨hfill, hVc⟩).trans cardD
    have he := test U V₀ hU hVA hcard hVcard hh
    exact hxU ((holes_eq_total.mp (he.trans cardE.symm)).1 hx)
  · intro y hy
    by_contra miss
    obtain ⟨V, hV, hcard, hfill, hyV⟩ :=
      pad_avoiding hDsub.2 (hEsub.2 hy) miss cc target
    have hh : holes D U₀ V = r := (holes_eq_total.mpr ⟨hUr, hfill⟩).trans cardD
    have he := test U₀ V hUA hV hUc hcard hh
    exact hyV ((holes_eq_total.mp (he.trans cardE.symm)).2 hy)

theorem projection_recovery (hD : Rook D) (hE : Rook E)
    (subD : D ⊆ A.product A) (subE : E ⊆ A.product A)
    (cardD : D.card = r) (cardE : E.card = r) (hd : 2 ≤ d) (room : r + d ≤ A.card)
    (test : ∀ U V : Finset (Fin n), U ⊆ A → V ⊆ A →
      U.card = r+d-1 → V.card = r+d-1 → (holes D U V = r ↔ holes E U V = r)) :
    rows D = rows E ∧ cols D = cols E := by
  have ed := projection_sub hD subD subE cardD cardE hd room
    (fun U V hu hv cu cv => (test U V hu hv cu cv).mp)
  have de := projection_sub hE subE subD cardE cardD hd room
    (fun U V hu hv cu cv => (test U V hu hv cu cv).mpr)
  exact ⟨Finset.Subset.antisymm de.1 ed.1, Finset.Subset.antisymm de.2 ed.2⟩

theorem omission_holes {x y : Fin n} (hD : Rook D) (hx : x ∈ rows D) (hy : y ∈ cols D)
    (keepRows : (rows D).erase x ⊆ U) (keepCols : (cols D).erase y ⊆ V)
    (missX : x ∉ U) (missY : y ∉ V) :
    holes D U V = if (x,y) ∈ D then D.card-1 else D.card-2 := by
  classical
  let rest :=
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    D.filter (fun a => a.1 ≠ x ∧ a.2 ≠ y)
  have calcRest : D ∩ U.product V = rest := by
    ext a
    simp only [rest, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨ha, huv⟩
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      exact ⟨ha, fun he => missX (he ▸ hu), fun he => missY (he ▸ hv)⟩
    · rintro ⟨ha, hu, hv⟩
      exact ⟨ha, Finset.mem_product.mpr
        ⟨keepRows (Finset.mem_erase.mpr ⟨hu, Grid.row_of_mem ha⟩),
         keepCols (Finset.mem_erase.mpr ⟨hv, Grid.col_of_mem ha⟩)⟩⟩
  have resid := Grid.residual_card hD (x,y)
  rw [holes, calcRest]
  change rest.card = _ at resid
  by_cases hit : (x,y) ∈ D
  · have noOff : ¬Off D (x,y) := fun h => h.2.2 hit
    have noBlank : ¬Blank D (x,y) := fun h => h.1 hx
    simpa only [ite_eq_left hit, ite_eq_right noOff, ite_eq_right noBlank] using resid
  · have off : Off D (x,y) := ⟨hx,hy,hit⟩
    simpa only [ite_eq_left off, ite_eq_right hit] using resid

theorem placement_recovery (hD : Rook D) (hE : Rook E) (subD : D ⊆ A.product A)
    (cardD : D.card = r) (cardE : E.card = r) (hd : 2 ≤ d) (room : r + d ≤ A.card)
    (projections : rows D = rows E ∧ cols D = cols E)
    (test : ∀ x ∈ rows D, ∀ y ∈ cols D, ∀ U V : Finset (Fin n), U ⊆ A → V ⊆ A →
      U.card = r+d-2 → V.card = r+d-2 → (rows D).erase x ⊆ U → (cols D).erase y ⊆ V →
      x ∉ U → y ∉ V → (holes D U V = r-1 ↔ holes E U V = r-1)) :
    D = E := by
  classical
  by_cases zero : r = 0
  · rw [Finset.card_eq_zero.mp (cardD.trans zero), Finset.card_eq_zero.mp (cardE.trans zero)]
  by_cases one : r = 1
  · exact Grid.eq_singletons (cardD.trans one) (cardE.trans one) projections
  have two : 2 ≤ r := by omega
  have room' : r+d-2 < A.card := by omega
  have subs := inside_product.mp subD
  ext z
  rcases z with ⟨x,y⟩
  by_cases occ : x ∈ rows D ∧ y ∈ cols D
  · obtain ⟨hx, hy⟩ := occ
    have rc : ((rows D).erase x).card ≤ r+d-2 := by
      rw [Finset.card_erase_of_mem hx, Grid.rows_card hD, cardD]
      omega
    have cc : ((cols D).erase y).card ≤ r+d-2 := by
      rw [Finset.card_erase_of_mem hy, Grid.cols_card hD, cardD]
      omega
    obtain ⟨U, uA, uc, keepR, missX⟩ := pad_avoiding
      ((Finset.erase_subset _ _).trans subs.1) (subs.1 hx) (Finset.notMem_erase _ _) rc room'
    obtain ⟨V, vA, vc, keepC, missY⟩ := pad_avoiding
      ((Finset.erase_subset _ _).trans subs.2) (subs.2 hy) (Finset.notMem_erase _ _) cc room'
    have hDE : holes D U V = r-1 ↔ holes E U V = r-1 :=
      test x hx y hy U V uA vA uc vc keepR keepC missX missY
    have hdholes := omission_holes hD hx hy keepR keepC missX missY
    have heholes := omission_holes hE (projections.1 ▸ hx) (projections.2 ▸ hy)
      (projections.1 ▸ keepR) (projections.2 ▸ keepC) missX missY
    have sep : r-2 ≠ r-1 := by omega
    have hdin : holes D U V = r-1 ↔ (x,y) ∈ D := by
      rw [hdholes, cardD]
      by_cases hit : (x,y) ∈ D <;> simp [hit, sep]
    have hein : holes E U V = r-1 ↔ (x,y) ∈ E := by
      rw [heholes, cardE]
      by_cases hit : (x,y) ∈ E <;> simp [hit, sep]
    exact hdin.symm.trans (hDE.trans hein)
  · constructor
    · intro he
      exact (occ ⟨Grid.row_of_mem he, Grid.col_of_mem he⟩).elim
    · intro he
      exact (occ ⟨projections.1.symm ▸ Grid.row_of_mem he,
        projections.2.symm ▸ Grid.col_of_mem he⟩).elim

end PEqualNP.Outside.L_meta_61162.Recovery
