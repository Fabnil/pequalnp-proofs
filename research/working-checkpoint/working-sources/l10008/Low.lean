namespace RectangleJoint

open RectangleReadPairs Finset

abbrev Point := Fin 31
abbrev Box := Finset Point × Finset Point

def Closed (inc : Point → Point → Prop) (R : Box) : Prop :=
  (∀ p, p ∈ R.1 ↔ ∀ l ∈ R.2, ¬ inc p l) ∧
  ∀ l, l ∈ R.2 ↔ ∀ p ∈ R.1, ¬ inc p l

noncomputable def closeBox (inc : Point → Point → Prop) (R : Box) : Box := by
  classical
  let A := univ.filter (fun p => ∀ l ∈ R.2, ¬ inc p l)
  exact (A,univ.filter (fun l => ∀ p ∈ A, ¬ inc p l))

theorem close_le_right (inc : Point → Point → Prop) (R : Box) : R.2 ⊆ (closeBox inc R).2 := by
  classical
  intro l hl
  simp only [closeBox, mem_filter, mem_univ, true_and]
  intro p hp
  exact hp l hl

theorem close_le_left {inc : Point → Point → Prop} {R : Box}
    (h : ZeroRectangle inc R) : R.1 ⊆ (closeBox inc R).1 := by
  classical
  intro p hp
  simpa only [closeBox, mem_filter, mem_univ, true_and] using h p hp

theorem close_closed (inc : Point → Point → Prop) (R : Box) : Closed inc (closeBox inc R) := by
  classical
  constructor
  · intro p
    constructor
    · intro hp l hl
      have h := mem_filter.mp hl
      exact h.2 p hp
    · intro h
      exact mem_filter.mpr ⟨mem_univ _,fun l hl => h l (close_le_right inc R hl)⟩
  · intro l
    simp only [closeBox,mem_filter,mem_univ,true_and]

theorem closed_zero {inc : Point → Point → Prop} {R : Box} (h : Closed inc R) :
    ZeroRectangle inc R := fun p hp => (h.1 p).mp hp

def flipBox (R : Box) : Box := (R.2,R.1)

theorem low_classification {ι : Type*} [Fintype ι]
    (inc : Point → Point → Prop) [DecidableRel inc]
    (row : ∀ p, (univ.filter (fun l => inc p l)).card = 6)
    (join : ∀ p q, p ≠ q → (univ.filter (fun l => inc p l ∧ inc q l)).card = 1)
    (R : ι → Box) (zero : ∀ i, ZeroRectangle inc (R i)) (cover : CoversZeros inc R)
    (p : Point) (low : (slotsContaining R p).card ≤ 2) :
    (∃ i, (R i).1 = {p}) ∨ ∀ i, p ∈ (R i).1 → rowThin inc (R i) := by
  classical
  by_cases one : ∃ i, (R i).1 = {p}
  · exact Or.inl one
  · right
    intro i hi
    obtain ⟨join_exists,join_unique,separate,_⟩ := orderFiveRowGeometry inc row join
    have other (j : ι) (hj : p ∈ (R j).1) : ∃ q ∈ (R j).1, q ≠ p := by
      by_contra! no
      apply one
      refine ⟨j,Finset.ext (fun q => ?_)⟩
      rw [mem_singleton]
      exact ⟨no q,fun h => h.symm ▸ hj⟩
    obtain ⟨q,hqi,hqp⟩ := other i hi
    obtain ⟨l,hql,hpl⟩ := separate q p hqp
    obtain ⟨j,hpj,hlj⟩ := cover p l hpl
    have ne : i ≠ j := fun e => zero i q hqi l (e.symm ▸ hlj) hql
    have sub : ({i,j} : Finset ι) ⊆ slotsContaining R p := by
      intro s hs
      rcases mem_insert.mp hs with rfl | hs
      · simpa [slotsContaining] using hi
      · have eq := mem_singleton.mp hs
        simpa [slotsContaining,eq] using hpj
    have card : ({i,j} : Finset ι).card = 2 := by simp [ne]
    have eq := eq_of_subset_of_card_le sub (by rw [card]; exact low)
    have only (s : ι) (hs : p ∈ (R s).1) : s = i ∨ s = j := by
      have h : s ∈ slotsContaining R p := by simpa [slotsContaining] using hs
      simpa [← eq] using h
    obtain ⟨m,_,common,_⟩ := twoPointSetsCollinear inc join_exists join_unique separate R
      zero cover p i j hi hpj only ⟨q,hqi,hqp⟩ (other j hpj)
    exact ⟨m,common⟩

end RectangleJoint
