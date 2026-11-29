namespace RectangleJoint

open RectangleReadPairs Finset

def zeroCells (X Y : Finset Point) : Finset (Point × Point) :=
  (X ×ˢ Y).filter (fun z => ¬ incident z.1 z.2)

def area (R : Box) : ℕ := R.1.card * R.2.card

theorem row_absent (p : Point) : (univ.filter fun l => ¬ incident p l).card = 25 := by
  have eq : (univ.filter fun l => ¬ incident p l) = (univ.filter fun l => incident p l)ᶜ := by
    ext l
    simp
  rw [eq, card_compl, Fintype.card_fin, rowCount]

theorem column_absent (l : Point) : (univ.filter fun p => ¬ incident p l).card = 25 := by
  have eq : (univ.filter fun p => ¬ incident p l) = (univ.filter fun p => incident p l)ᶜ := by
    ext p
    simp
  rw [eq, card_compl, Fintype.card_fin, columnCount]

theorem zero_count_rows (X : Finset Point) : (zeroCells X univ).card = 25 * X.card := by
  calc
    _ = ∑ p ∈ X, (univ.filter fun l => ¬ incident p l).card := by
      simp only [zeroCells, Finset.card_filter, Finset.sum_product]
    _ = _ := by simp [row_absent, Nat.mul_comm]

theorem zero_count_columns (Y : Finset Point) : (zeroCells univ Y).card = 25 * Y.card := by
  calc
    _ = ∑ l ∈ Y, (univ.filter fun p => ¬ incident p l).card := by
      simp only [zeroCells, Finset.card_filter, Finset.sum_product]
      exact Finset.sum_comm
    _ = _ := by simp [column_absent, Nat.mul_comm]

theorem covered_area {ι : Type*} (R : ι → Box) (S : Finset ι) (X Y : Finset Point)
    (cover : ∀ p ∈ X, ∀ l ∈ Y, ¬ incident p l →
      ∃ i ∈ S, p ∈ (R i).1 ∧ l ∈ (R i).2) :
    (zeroCells X Y).card ≤ ∑ i ∈ S, area (R i) := by
  classical
  let B := S.biUnion (fun i => (R i).1 ×ˢ (R i).2)
  have sub : zeroCells X Y ⊆ B := by
    intro z hz
    obtain ⟨grid,absence⟩ := mem_filter.mp hz
    obtain ⟨xp,yl⟩ := mem_product.mp grid
    obtain ⟨i,hi,hp,hl⟩ := cover z.1 xp z.2 yl absence
    exact mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨hp,hl⟩⟩
  exact (card_le_card sub).trans (by simpa only [B,area,card_product] using (card_biUnion_le (s := S)
    (t := fun i => (R i).1 ×ˢ (R i).2)))

theorem full_area {R : Box} (zero : ZeroRectangle incident R) : area R ≤ 60 := by
  apply RectangleJointDonor.Area.matrix_area_le_60
  intro p hp l hl
  exact Bool.eq_false_of_not_eq_true (zero p hp l hl)

theorem singleton_area {R : Box} (zero : ZeroRectangle incident R)
    (small : R.1.card = 1 ∨ R.2.card = 1) : area R ≤ 25 := by
  rcases small with h | h
  · obtain ⟨p,hp⟩ := card_eq_one.mp h
    have sub : R.2 ⊆ univ.filter (fun l => ¬ incident p l) := by
      intro l hl
      exact mem_filter.mpr ⟨mem_univ _,zero p (hp.symm ▸ mem_singleton_self p) l hl⟩
    have bound := card_le_card sub
    rw [row_absent] at bound
    simpa only [area, h, one_mul] using bound
  · obtain ⟨l,hl⟩ := card_eq_one.mp h
    have sub : R.1 ⊆ univ.filter (fun p => ¬ incident p l) := by
      intro p hp
      exact mem_filter.mpr ⟨mem_univ _,zero p hp l (hl.symm ▸ mem_singleton_self l)⟩
    have bound := card_le_card sub
    rw [column_absent] at bound
    simpa only [area, h, mul_one] using bound

end RectangleJoint
