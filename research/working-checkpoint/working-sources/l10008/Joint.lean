namespace RectangleJoint

open RectangleReadPairs Finset

def singleSide (R : Box) : Prop := R.1.card = 1 ∨ R.2.card = 1
def thinLeft (R : Box) : Prop := rowThin incident R ∨ singleSide R
def thinRight (R : Box) : Prop := colThin incident R ∨ singleSide R

theorem left_cap {R : Box} (zero : ZeroRectangle incident R) (thin : thinLeft R) :
    area R ≤ 45 := thin.elim (row_thin_area zero) (fun h => (singleton_area zero h).trans (by decide))

theorem right_cap {R : Box} (zero : ZeroRectangle incident R) (thin : thinRight R) :
    area R ≤ 45 := thin.elim (col_thin_area zero) (fun h => (singleton_area zero h).trans (by decide))

theorem joint_cap {R : Box} (zero : ZeroRectangle incident R) (left : thinLeft R)
    (right : thinRight R) : area R ≤ 25 := by
  rcases left with row | one
  · exact right.elim (both_thin_area zero row) (singleton_area zero)
  · exact singleton_area zero one

theorem row_singleton_uses {R : Box} (closed : Closed incident R) {p l : Point}
    (eq : R.1 = {p}) (h : ¬ incident p l) :
    p ∈ R.1 ∧ l ∈ R.2 ∧ thinLeft R ∧ thinRight R := by
  have small : singleSide R := Or.inl (by simp [eq])
  refine ⟨by simp [eq],(closed.2 l).mpr ?_,Or.inr small,Or.inr small⟩
  intro q hq
  rw [eq,mem_singleton] at hq
  exact hq.symm ▸ h

theorem col_singleton_uses {R : Box} (closed : Closed incident R) {p l : Point}
    (eq : R.2 = {l}) (h : ¬ incident p l) :
    p ∈ R.1 ∧ l ∈ R.2 ∧ thinLeft R ∧ thinRight R := by
  have small : singleSide R := Or.inr (by simp [eq])
  refine ⟨(closed.1 p).mpr ?_,by simp [eq],Or.inr small,Or.inr small⟩
  intro m hm
  rw [eq,mem_singleton] at hm
  exact hm.symm ▸ h

theorem thin_profiles {k : ℕ} (R : Fin k → Box) (budget : k ≤ 17)
    (closed : ∀ i, Closed incident (R i)) (cover : CoversZeros incident R)
    (X Y : Finset Point)
    (lowX : ∀ p ∈ X, (slotsContaining R p).card ≤ 2)
    (lowY : ∀ l ∈ Y, (slotsContaining (fun i => flipBox (R i)) l).card ≤ 2) :
    ∃ a b c : ℕ, (zeroCells X Y).card ≤ 25*c ∧
      25*X.card ≤ 45*a+25*c ∧ 25*Y.card ≤ 45*b+25*c ∧ 15*a+15*b+35*c ≤ 175 := by
  classical
  let F (i : Fin k) := flipBox (R i)
  have good (i : Fin k) := closed_zero (closed i)
  have revGood (i : Fin k) : ZeroRectangle (fun l p => incident p l) (F i) :=
    fun l hl p hp => good i p hp l hl
  have revCover : CoversZeros (fun l p => incident p l) F := by
    intro l p h
    obtain ⟨i,hp,hl⟩ := cover p l h
    exact ⟨i,hl,hp⟩
  have rowClas (p : Point) (hp : p ∈ X) := low_classification incident rowCount commonLineCount
    R good cover p (lowX p hp)
  have colClas (l : Point) (hl : l ∈ Y) := low_classification (fun l p => incident p l)
    columnCount commonPointCount F revGood revCover l (lowY l hl)
  let A : Finset (Fin k) := univ.filter (fun i => thinLeft (R i) ∧ ¬ thinRight (R i))
  let B : Finset (Fin k) := univ.filter (fun i => thinRight (R i) ∧ ¬ thinLeft (R i))
  let C : Finset (Fin k) := univ.filter (fun i => thinLeft (R i) ∧ thinRight (R i))
  have leftDisjoint : Disjoint A C := by
    rw [disjoint_left]
    intro i ha hc
    exact (mem_filter.mp ha).2.2 (mem_filter.mp hc).2.2
  have rightDisjoint : Disjoint B C := by
    rw [disjoint_left]
    intro i hb hc
    exact (mem_filter.mp hb).2.2 (mem_filter.mp hc).2.1
  have leftMem (i : Fin k) (h : thinLeft (R i)) : i ∈ A ∪ C := by
    by_cases hr : thinRight (R i) <;> simp [A,C,h,hr]
  have rightMem (i : Fin k) (h : thinRight (R i)) : i ∈ B ∪ C := by
    by_cases hl : thinLeft (R i) <;> simp [B,C,h,hl]
  have lowZeroCover : (zeroCells X Y).card ≤ ∑ i ∈ C, area (R i) := by
    apply covered_area R C X Y
    intro p hp l hl absent
    rcases rowClas p hp with ⟨i,eq⟩ | rows
    · obtain ⟨ip,il,ilf,irt⟩ := row_singleton_uses (closed i) eq absent
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,ilf,irt⟩,ip,il⟩
    rcases colClas l hl with ⟨i,eq⟩ | cols
    · obtain ⟨ip,il,ilf,irt⟩ := col_singleton_uses (closed i) eq absent
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,ilf,irt⟩,ip,il⟩
    obtain ⟨i,ip,il⟩ := cover p l absent
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,Or.inl (rows i ip),Or.inl (cols i il)⟩,ip,il⟩
  have rowZeroCover : (zeroCells X univ).card ≤ ∑ i ∈ A ∪ C, area (R i) := by
    apply covered_area R (A ∪ C) X univ
    intro p hp l _ absent
    rcases rowClas p hp with ⟨i,eq⟩ | rows
    · obtain ⟨ip,il,ilf,_⟩ := row_singleton_uses (closed i) eq absent
      exact ⟨i,leftMem i ilf,ip,il⟩
    obtain ⟨i,ip,il⟩ := cover p l absent
    exact ⟨i,leftMem i (Or.inl (rows i ip)),ip,il⟩
  have colZeroCover : (zeroCells univ Y).card ≤ ∑ i ∈ B ∪ C, area (R i) := by
    apply covered_area R (B ∪ C) univ Y
    intro p _ l hl absent
    rcases colClas l hl with ⟨i,eq⟩ | cols
    · obtain ⟨ip,il,_,irt⟩ := col_singleton_uses (closed i) eq absent
      exact ⟨i,rightMem i irt,ip,il⟩
    obtain ⟨i,ip,il⟩ := cover p l absent
    exact ⟨i,rightMem i (Or.inl (cols i il)),ip,il⟩
  have sumA : (∑ i ∈ A, area (R i)) ≤ 45*A.card := by
    calc
      _ ≤ ∑ _i ∈ A, (45 : ℕ) := sum_le_sum fun i hi => left_cap (good i) (mem_filter.mp hi).2.1
      _ = _ := by simp [Nat.mul_comm]
  have sumB : (∑ i ∈ B, area (R i)) ≤ 45*B.card := by
    calc
      _ ≤ ∑ _i ∈ B, (45 : ℕ) := sum_le_sum fun i hi => right_cap (good i) (mem_filter.mp hi).2.1
      _ = _ := by simp [Nat.mul_comm]
  have sumC : (∑ i ∈ C, area (R i)) ≤ 25*C.card := by
    calc
      _ ≤ ∑ _i ∈ C, (25 : ℕ) := sum_le_sum fun i hi =>
        joint_cap (good i) (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2
      _ = _ := by simp [Nat.mul_comm]
  have charge (i : Fin k) :
      area (R i) + (if i ∈ A then 15 else 0) + (if i ∈ B then 15 else 0) +
        (if i ∈ C then 35 else 0) ≤ 60 := by
    by_cases hl : thinLeft (R i) <;> by_cases hr : thinRight (R i)
    · have bound := joint_cap (good i) hl hr
      simp [A,B,C,hl,hr]
      omega
    · have bound := left_cap (good i) hl
      simp [A,B,C,hl,hr]
      omega
    · have bound := right_cap (good i) hr
      simp [A,B,C,hl,hr]
      omega
    · simpa [A,B,C,hl,hr] using full_area (good i)
  have indicator (S : Finset (Fin k)) (v : ℕ) :
      (∑ i : Fin k, if i ∈ S then v else 0) = v*S.card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  have chargeTotal :
      (∑ i : Fin k, area (R i)) + 15*A.card + 15*B.card + 35*C.card ≤ 60*k := by
    have bounded := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => charge i)
    simpa [sum_add_distrib,indicator,Nat.mul_comm] using bounded
  have areaLower : 930 ≤ 5*k + ∑ i : Fin k, area (R i) :=
    RectangleJointDonor.area_lower R
      (fun i p hp l hl => Bool.eq_false_of_not_eq_true (good i p hp l hl))
      (fun p l h => cover p l (fun he => Bool.noConfusion (he.symm.trans h)))
  rw [zero_count_rows, sum_union leftDisjoint] at rowZeroCover
  rw [zero_count_columns, sum_union rightDisjoint] at colZeroCover
  exact ⟨A.card,B.card,C.card,lowZeroCover.trans sumC,
    rowZeroCover.trans (add_le_add sumA sumC),colZeroCover.trans (add_le_add sumB sumC),by omega⟩

def rowReads {k : ℕ} (R : Fin k → Box) (p : Point) : ℕ := (slotsContaining R p).card
def colReads {k : ℕ} (R : Fin k → Box) (l : Point) : ℕ :=
  (slotsContaining (fun i => flipBox (R i)) l).card

theorem many_high_reads {k : ℕ} (R : Fin k → Box) (budget : k ≤ 17)
    (closed : ∀ i, Closed incident (R i)) (cover : CoversZeros incident R) :
    24 ≤ (univ.filter (fun p => 3 ≤ rowReads R p)).card ∨
    24 ≤ (univ.filter (fun l => 3 ≤ colReads R l)).card := by
  classical
  by_contra! h
  let L : Finset Point := univ.filter (fun p => ¬ 3 ≤ rowReads R p)
  let M : Finset Point := univ.filter (fun l => ¬ 3 ≤ colReads R l)
  have sumL := card_filter_add_card_filter_not (s := (univ : Finset Point)) (fun p => 3 ≤ rowReads R p)
  have sumM := card_filter_add_card_filter_not (s := (univ : Finset Point)) (fun l => 3 ≤ colReads R l)
  rw [card_univ,Fintype.card_fin] at sumL sumM
  have lessL : 8 ≤ L.card := by
    change (univ.filter (fun p => 3 ≤ rowReads R p)).card + L.card = 31 at sumL
    have hh := h.1
    omega
  have lessM : 8 ≤ M.card := by
    change (univ.filter (fun l => 3 ≤ colReads R l)).card + M.card = 31 at sumM
    have hh := h.2
    omega
  obtain ⟨X,subX,cardX⟩ := exists_subset_card_eq lessL
  obtain ⟨Y,subY,cardY⟩ := exists_subset_card_eq lessM
  have lowX (p : Point) (hp : p ∈ X) : (slotsContaining R p).card ≤ 2 := by
    have hh : ¬ 3 ≤ rowReads R p := (mem_filter.mp (subX hp)).2
    simpa [rowReads,Nat.lt_succ_iff] using Nat.lt_of_not_ge hh
  have lowY (l : Point) (hl : l ∈ Y) :
      (slotsContaining (fun i => flipBox (R i)) l).card ≤ 2 := by
    have hh : ¬ 3 ≤ colReads R l := (mem_filter.mp (subY hl)).2
    simpa [colReads,Nat.lt_succ_iff] using Nat.lt_of_not_ge hh
  obtain ⟨a,b,c,zc,x,y,loss⟩ := thin_profiles R budget closed cover X Y lowX lowY
  have lower : 39 ≤ (zeroCells X Y).card := submatrix_zeros_eight X Y cardX cardY
  rw [cardX] at x
  rw [cardY] at y
  have c_low : 2 ≤ c := by omega
  have c_high : c ≤ 5 := by omega
  interval_cases c <;> omega

theorem closed_enlargement_many_high_reads (C : List Box) (budget : C.length ≤ 17)
    (zero : ∀ R ∈ C, ZeroRectangle incident R)
    (cover : ∀ p l, ¬ incident p l → ∃ R ∈ C, p ∈ R.1 ∧ l ∈ R.2) :
    ∃ E : Fin C.length → Box,
      (∀ i, (C.get i).1 ⊆ (E i).1 ∧ (C.get i).2 ⊆ (E i).2 ∧ Closed incident (E i)) ∧
      CoversZeros incident E ∧
      (24 ≤ (univ.filter (fun p => 3 ≤ rowReads E p)).card ∨
       24 ≤ (univ.filter (fun l => 3 ≤ colReads E l)).card) := by
  classical
  obtain ⟨good,covers⟩ := listCover incident C zero cover
  let E (i : Fin C.length) := closeBox incident (C.get i)
  have closed (i : Fin C.length) : Closed incident (E i) := close_closed _ _
  have inclusion (i : Fin C.length) :
      (C.get i).1 ⊆ (E i).1 ∧ (C.get i).2 ⊆ (E i).2 :=
    ⟨close_le_left (good i),close_le_right _ _⟩
  have eCovers : CoversZeros incident E := by
    intro p l h
    obtain ⟨i,hp,hl⟩ := covers p l h
    exact ⟨i,(inclusion i).1 hp,(inclusion i).2 hl⟩
  exact ⟨E,fun i => ⟨(inclusion i).1,(inclusion i).2,closed i⟩,eCovers,
    many_high_reads E budget closed eCovers⟩

end RectangleJoint
