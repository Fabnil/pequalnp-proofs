namespace RectangleReadPairs

variable {P L : Type*}

def ZeroRectangle (incidence : P → L → Prop) (r : Finset P × Finset L) : Prop :=
  ∀ p ∈ r.1, ∀ l ∈ r.2, ¬incidence p l

def CoversZeros {I : Type*} (incidence : P → L → Prop) (rect : I → Finset P × Finset L) : Prop :=
  ∀ p l, ¬incidence p l → ∃ i, p ∈ (rect i).1 ∧ l ∈ (rect i).2

/-- If a point occurs in precisely two non-singleton point sets of a rectangle
cover, those sets meet only at that point and lie on a common line. -/
theorem twoPointSetsCollinear {I : Type*} [DecidableEq P] (incidence : P → L → Prop)
    (lineThrough : ∀ x y, x ≠ y → ∃ l, incidence x l ∧ incidence y l)
    (lineUnique : ∀ x y l m, x ≠ y → incidence x l → incidence y l →
      incidence x m → incidence y m → l = m)
    (separates : ∀ x y, x ≠ y → ∃ l, incidence x l ∧ ¬incidence y l)
    (rect : I → Finset P × Finset L) (zeros : ∀ i, ZeroRectangle incidence (rect i))
    (covers : CoversZeros incidence rect)
    (p : P) (r s : I) (pr : p ∈ (rect r).1) (ps : p ∈ (rect s).1)
    (only : ∀ i, p ∈ (rect i).1 → i = r ∨ i = s)
    (otherR : ∃ x ∈ (rect r).1, x ≠ p) (otherS : ∃ y ∈ (rect s).1, y ≠ p) :
    ∃ l, (rect r).1 ∩ (rect s).1 = {p} ∧
      (∀ x ∈ (rect r).1, incidence x l) ∧ ∀ y ∈ (rect s).1, incidence y l := by
  have common {x y l} (xr : x ∈ (rect r).1) (ys : y ∈ (rect s).1)
      (xl : incidence x l) (yl : incidence y l) : incidence p l := by
    by_contra absent
    obtain ⟨t, pt, lt⟩ := covers p l absent
    rcases only t pt with rfl | rfl
    · exact zeros _ x xr l lt xl
    · exact zeros _ y ys l lt yl
  have commonPoint {x} (xr : x ∈ (rect r).1) (xs : x ∈ (rect s).1) : x = p := by
    by_contra different
    obtain ⟨l, xl, pl⟩ := separates x p different
    exact pl (common xr xs xl xl)
  obtain ⟨x, xr, xp⟩ := otherR
  obtain ⟨y, ys, yp⟩ := otherS
  have xy : x ≠ y := fun eq => xp (commonPoint xr (eq.symm ▸ ys))
  obtain ⟨l, xl, yl⟩ := lineThrough x y xy
  have pl := common xr ys xl yl
  refine ⟨l, ?_, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun h => commonPoint h.1 h.2, fun e => e ▸ ⟨pr, ps⟩⟩
  · intro v vr
    by_cases vp : v = p
    · simpa [vp] using pl
    have vy : v ≠ y := fun eq => vp (commonPoint vr (eq.symm ▸ ys))
    obtain ⟨m, vm, ym⟩ := lineThrough v y vy
    have same := lineUnique p y m l (Ne.symm yp) (common vr ys vm ym) ym pl yl
    exact same ▸ vm
  · intro v vs
    by_cases vp : v = p
    · simpa [vp] using pl
    have xv : x ≠ v := fun eq => xp (commonPoint xr (eq.symm ▸ vs))
    obtain ⟨m, xm, vm⟩ := lineThrough x v xv
    have same := lineUnique p x m l (Ne.symm xp) (common xr vs xm vm) xm pl xl
    exact same ▸ vm

theorem twoPointSetsSize [Fintype P] [DecidableEq P] (incidence : P → L → Prop)
    [DecidableRel incidence] (degree : ℕ)
    (lineSize : ∀ l, (Finset.univ.filter fun p => incidence p l).card = degree)
    (p : P) (A B : Finset P)
    (collinear : ∃ l, A ∩ B = {p} ∧
       (∀ x ∈ A, incidence x l) ∧ ∀ y ∈ B, incidence y l) :
    A.card + B.card ≤ degree + 1 := by
  obtain ⟨l, inter, ha, hb⟩ := collinear
  have bound : (A ∪ B).card ≤ degree := by
    rw [← lineSize l]
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
      (Finset.mem_union.mp hx).elim (ha x) (hb x)⟩
  have equality := Finset.card_union_add_card_inter A B
  rw [inter, Finset.card_singleton] at equality
  omega


def slotsContaining {I : Type*} [Fintype I] [DecidableEq P]
    (rect : I → Finset P × Finset L) (p : P) : Finset I :=
  Finset.univ.filter fun i => p ∈ (rect i).1

theorem orderFiveRowGeometry (inc : Fin 31 → Fin 31 → Prop) [DecidableRel inc]
    (rowDegree : ∀ p, (Finset.univ.filter fun l => inc p l).card = 6)
    (interDegree : ∀ p q, p ≠ q → (Finset.univ.filter fun l => inc p l ∧ inc q l).card = 1) :
    (∀ p q, p ≠ q → ∃ l, inc p l ∧ inc q l) ∧
    (∀ p q l m, p ≠ q → inc p l → inc q l → inc p m → inc q m → l = m) ∧
    (∀ p q, p ≠ q → ∃ l, inc p l ∧ ¬inc q l) ∧
    (∀ p, ∃ l, ¬inc p l) := by
  classical
  have through (p q : Fin 31) (apart : p ≠ q) : ∃ l, inc p l ∧ inc q l := by
    obtain ⟨l, eq⟩ := Finset.card_eq_one.mp (interDegree p q apart)
    have mem : l ∈ (Finset.univ.filter fun l => inc p l ∧ inc q l) := by simp [eq]
    exact ⟨l,(Finset.mem_filter.mp mem).2⟩
  have unique (p q l m : Fin 31) (apart : p ≠ q) (pl : inc p l) (ql : inc q l)
      (pm : inc p m) (qm : inc q m) : l = m := by
    have cap := Finset.card_le_one.mp (le_of_eq (interDegree p q apart))
    exact cap l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pl,ql⟩)
      m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pm,qm⟩)
  have separately (p q : Fin 31) (apart : p ≠ q) : ∃ l, inc p l ∧ ¬inc q l := by
    by_contra! missing
    have sub : (Finset.univ.filter fun l => inc p l) ⊆
        (Finset.univ.filter fun l => inc p l ∧ inc q l) := by
      intro l mem
      have pl := (Finset.mem_filter.mp mem).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,pl,missing l pl⟩
    have count := Finset.card_le_card sub
    rw [rowDegree,interDegree p q apart] at count
    omega
  have absent (p : Fin 31) : ∃ l, ¬inc p l := by
    by_contra! all
    have full : (Finset.univ.filter fun l => inc p l) = Finset.univ := by
      simp [all]
    have count := rowDegree p
    rw [full,Finset.card_univ,Fintype.card_fin] at count
    omega
  exact ⟨through,unique,separately,absent⟩

def rows : List ℕ :=
  [1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210,
   134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584,
   6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504,
   1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868,
   570949736]

def incident (p l : Fin 31) : Prop := (rows.getD p.val 0).testBit l.val = true

instance incidentDecidable : DecidableRel incident :=
  fun p l => inferInstanceAs (Decidable ((rows.getD p.val 0).testBit l.val = true))

end RectangleReadPairs
