namespace RectangleJointStrong

private theorem small_product {a b : Nat} (h : a + b ≤ 6) : a*b ≤ 9 := by
  have ha : a ≤ 6 := by omega
  interval_cases a <;> omega

private theorem smaller_product {a b : Nat} (h : a + b ≤ 5) : a*b ≤ 6 := by
  have ha : a ≤ 5 := by omega
  interval_cases a <;> omega

private theorem tiny_product {a b : Nat} (h : a + b ≤ 3) : a*b ≤ 2 := by
  have ha : a ≤ 3 := by omega
  interval_cases a <;> omega

/--
Apply to a closed rectangle cover with `c` five-by-five slots and `s` singleton
slots. The counts `a,b` record their regular low row and column memberships,
and `r,t` count the corresponding two-by-twenty and twenty-by-two mates.
-/
theorem slot_zero_bounds {c s a b r t z δ : Nat}
    (budget : δ ≤ 175) (cost : 35*(c+s) + 20*(r+t) ≤ δ)
    (prod : z ≤ a*b) (none : c = 0 → z = 0)
    (row_cap : a ≤ 2*r) (col_cap : b ≤ 2*t)
    (packing : a+b ≤ r+t+Nat.choose c 2)
    (overlap : c = 1 → 20*(a+b) ≤ 245-δ+50) :
    z ≤ 9 ∧ (1 ≤ s → z ≤ 6) ∧ (2 ≤ s → z ≤ 2) ∧ (3 ≤ s → z = 0) := by
  by_cases hz : z = 0
  · simp [hz]
  have ap : 0 < a := by
    by_contra! h
    have eq : a = 0 := by omega
    simp [eq, hz] at prod
  have bp : 0 < b := by
    by_contra! h
    have eq : b = 0 := by omega
    simp [eq, hz] at prod
  have cp : 0 < c := by
    by_contra! h
    exact hz (none (by omega))
  have mp : 2 ≤ r+t := by omega
  have cb : c ≤ 3 := by omega
  have sb : s ≤ 2 := by omega
  refine ⟨?_, ?_, ?_, fun h => by omega⟩
  · apply prod.trans
    apply small_product
    interval_cases c <;> norm_num [Nat.choose] at packing
    · have := overlap rfl
      omega
    · omega
    · omega
  · intro hs
    apply prod.trans
    apply smaller_product
    interval_cases c <;> norm_num [Nat.choose] at packing <;> omega
  · intro hs
    apply prod.trans
    apply tiny_product
    interval_cases c <;> norm_num [Nat.choose] at packing <;> omega

end RectangleJointStrong

namespace RectangleJointStrong

open Finset RectangleReadPairs RectangleJoint
open scoped BigOperators

def linePoints (inc : Point → Point → Prop) [DecidableRel inc] (l : Point) : Finset Point :=
  univ.filter (fun p => inc p l)

def throughPoint (inc : Point → Point → Prop) [DecidableRel inc] (p : Point) : Finset Point :=
  univ.filter (fun l => inc p l)

private theorem mem_linePoints {inc : Point → Point → Prop} [DecidableRel inc]
    {p l : Point} : p ∈ linePoints inc l ↔ inc p l := by simp [linePoints]

private theorem mem_throughPoint {inc : Point → Point → Prop} [DecidableRel inc]
    {p l : Point} : l ∈ throughPoint inc p ↔ inc p l := by simp [throughPoint]

theorem closed_width {inc : Point → Point → Prop} [DecidableRel inc]
    (degree : ∀ p, (univ.filter (fun l => inc p l)).card = 6)
    (join : ∀ p q, p ≠ q → (univ.filter (fun l => inc p l ∧ inc q l)).card = 1)
    {R : Box} (closed : Closed inc R) (nonempty : R.1.Nonempty) (thin : rowThin inc R) :
    R.2.card+5*R.1.card = 30 := by
  have upper := thin_shore_bound inc (Fintype.card_fin 31) degree
    (orderFiveRowGeometry inc degree join).2.1 (closed_zero closed) nonempty thin
  obtain ⟨L,hL⟩ := thin
  let branch (p : Point) := (throughPoint inc p).erase L
  have branch_card (p : Point) (hp : p ∈ R.1) : (branch p).card = 5 := by
    have hit : L ∈ throughPoint inc p := mem_throughPoint.mpr (hL p hp)
    rw [show branch p = (throughPoint inc p).erase L from rfl, card_erase_of_mem hit]
    change (univ.filter (fun l => inc p l)).card - 1 = 5
    rw [degree]
  have exhausted : univ \ R.2 ⊆ insert L (R.1.biUnion branch) := by
    intro l hl
    have absent := (mem_sdiff.mp hl).2
    by_cases h : l = L
    · subst l
      exact mem_insert_self _ _
    apply mem_insert.mpr
    right
    obtain ⟨p,hp,hi⟩ : ∃ p ∈ R.1, inc p l := by
      by_contra! no
      exact absent ((closed.2 l).mpr no)
    exact mem_biUnion.mpr ⟨p,hp,mem_erase.mpr ⟨h,mem_throughPoint.mpr hi⟩⟩
  have le := card_le_card exhausted
  have one := card_insert_le L (R.1.biUnion branch)
  have rest := card_biUnion_le (s := R.1) (t := branch)
  have sum_eq : (∑ p ∈ R.1, (branch p).card) = 5*R.1.card := by
    calc
      _ = ∑ _p ∈ R.1, 5 := sum_congr rfl branch_card
      _ = _ := by simp [Nat.mul_comm]
  rw [sum_eq] at rest
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at le
  have bound : R.2.card ≤ 31 := card_le_univ _
  omega

theorem closed_both_thin_flag {R : Box} (closed : Closed incident R)
    (hr : R.1.Nonempty) (hc : R.2.Nonempty)
    (row : rowThin incident R) (col : colThin incident R) :
    ∃ p L : Point, incident p L ∧
      R.1 = (linePoints incident L).erase p ∧
      R.2 = (throughPoint incident p).erase L ∧ R.1.card = 5 ∧ R.2.card = 5 := by
  have widthR := closed_width rowCount commonLineCount closed hr row
  let dual : Point → Point → Prop := fun l p => incident p l
  have swap : Closed dual R.swap := ⟨closed.2,closed.1⟩
  have widthC := closed_width columnCount commonPointCount swap hc col
  change R.1.card+5*R.2.card = 30 at widthC
  have cardR : R.1.card = 5 := by omega
  have cardC : R.2.card = 5 := by omega
  obtain ⟨L,hL⟩ := row
  have sub : R.1 ⊆ linePoints incident L := fun p hp => mem_linePoints.mpr (hL p hp)
  have cardL : (linePoints incident L).card = 6 := columnCount L
  have remainder : (linePoints incident L \ R.1).card = 1 := by
    rw [card_sdiff_of_subset sub, cardL, cardR]
  obtain ⟨p,missing⟩ := card_eq_one.mp remainder
  have pinfo : p ∈ linePoints incident L \ R.1 := by simp [missing]
  have pL : incident p L := mem_linePoints.mp (mem_sdiff.mp pinfo).1
  have pe : p ∉ R.1 := (mem_sdiff.mp pinfo).2
  have rows_eq : R.1 = (linePoints incident L).erase p := by
    ext q
    rw [mem_erase]
    constructor
    · intro h
      exact ⟨fun e => pe (e ▸ h),sub h⟩
    · rintro ⟨ne,h⟩
      by_contra abs
      have mem : q ∈ linePoints incident L \ R.1 := mem_sdiff.mpr ⟨h,abs⟩
      rw [missing,mem_singleton] at mem
      exact ne mem
  have meets := (orderFiveRowGeometry dual columnCount commonPointCount).1
  have share := (orderFiveRowGeometry incident rowCount commonLineCount).2.1
  have cols_eq : R.2 = (throughPoint incident p).erase L := by
    ext m
    rw [mem_erase]
    constructor
    · intro hm
      obtain ⟨q,hq⟩ := hr
      have ne : m ≠ L := fun e => closed_zero closed q hq m hm (e.symm ▸ hL q hq)
      obtain ⟨v,vm,vL⟩ := meets m L ne
      have rest : v ∈ linePoints incident L \ R.1 :=
        mem_sdiff.mpr ⟨mem_linePoints.mpr vL, fun hv => closed_zero closed v hv m hm vm⟩
      rw [missing,mem_singleton] at rest
      exact ⟨ne,mem_throughPoint.mpr (rest ▸ vm)⟩
    · rintro ⟨ne,pm⟩
      apply (closed.2 m).mpr
      intro q hq qm
      have pq : p ≠ q := fun e => pe (e.symm ▸ hq)
      exact ne (share p q m L pq (mem_throughPoint.mp pm) qm pL (hL q hq))
  exact ⟨p,L,pL,rows_eq,cols_eq,cardR,cardC⟩


def regular {ι : Type*} [Fintype ι] (R : ι → Box) (p : Point) : Prop :=
  (slotsContaining R p).card ≤ 2 ∧ ∀ j, (R j).1 ≠ {p}

theorem regular_mate {ι : Type*} [Fintype ι] {inc : Point → Point → Prop}
    [DecidableRel inc] (degree : ∀ p, (univ.filter (fun l => inc p l)).card = 6)
    (join : ∀ p q, p ≠ q → (univ.filter (fun l => inc p l ∧ inc q l)).card = 1)
    (R : ι → Box) (sound : ∀ j, ZeroRectangle inc (R j)) (cover : CoversZeros inc R)
    {i : ι} {p center L : Point} (low : regular R p) (hp : p ∈ (R i).1)
    (shape : (R i).1 = (linePoints inc L).erase center) :
    ∃ j, i ≠ j ∧ (R j).1 = {p,center} ∧ ∀ u, p ∈ (R u).1 → u = i ∨ u = j := by
  classical
  obtain ⟨existsLine, uniqueLine, separates, _⟩ := orderFiveRowGeometry inc degree join
  have other (j : ι) (hj : p ∈ (R j).1) : ∃ q ∈ (R j).1, q ≠ p := by
    by_contra! no
    apply low.2 j
    ext q
    rw [mem_singleton]
    exact ⟨no q,fun h => h.symm ▸ hj⟩
  obtain ⟨q,hq,hqp⟩ := other i hp
  obtain ⟨m,hqm,hpm⟩ := separates q p hqp
  obtain ⟨j,hjp,hjm⟩ := cover p m hpm
  have ne : i ≠ j := fun he => sound i q hq m (he.symm ▸ hjm) hqm
  have sub : ({i,j} : Finset ι) ⊆ slotsContaining R p := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · simpa [slotsContaining] using hp
    · have hu' := mem_singleton.mp hu
      simpa [slotsContaining,hu'] using hjp
  have pairCard : ({i,j} : Finset ι).card = 2 := by simp [ne]
  have slots := eq_of_subset_of_card_le sub (by rw [pairCard]; exact low.1)
  have only (u : ι) (hu : p ∈ (R u).1) : u = i ∨ u = j := by
    have hx : u ∈ slotsContaining R p := by simpa [slotsContaining] using hu
    simpa [← slots] using hx
  obtain ⟨L',inter,leftOn,rightOn⟩ :=
    twoPointSetsCollinear inc existsLine uniqueLine separates R sound cover p i j hp hjp only
      ⟨q,hq,hqp⟩ (other j hjp)
  have onL (v : Point) (hv : v ∈ (R i).1) : inc v L :=
    mem_linePoints.mp ((mem_erase.mp (shape ▸ hv)).2)
  have same : L' = L :=
    uniqueLine q p L' L hqp (leftOn q hq) (leftOn p hp) (onL q hq) (onL p hp)
  subst L'
  have eq_center {v : Point} (hv : v ∈ (R j).1) (dif : v ≠ p) : v = center := by
    by_contra n
    have vo : v ∈ (R i).1 := by
      rw [shape]
      exact mem_erase.mpr ⟨n,mem_linePoints.mpr (rightOn v hv)⟩
    have vv := mem_inter.mpr ⟨vo,hv⟩
    rw [inter,mem_singleton] at vv
    exact dif vv
  obtain ⟨v,hv,vp⟩ := other j hjp
  have hc : center ∈ (R j).1 := eq_center hv vp ▸ hv
  refine ⟨j,ne,?_,only⟩
  ext x
  simp only [mem_insert,mem_singleton]
  constructor
  · intro hx
    by_cases h : x = p
    · exact Or.inl h
    · exact Or.inr (eq_center hx h)
  · rintro (rfl | rfl)
    · exact hjp
    · exact hc

end RectangleJointStrong

namespace RectangleJointStrong

open Finset RectangleReadPairs RectangleJoint
open scoped BigOperators

/-- Count members of fibers of size two by the distinct pairs of owner slots. -/
theorem packing_bound {A M C : Type*} [DecidableEq M] [DecidableEq C]
    (Aset : Finset A) (Mset : Finset M) (Cset : Finset C) (mate : A → M) (owner : A → C)
    (hit : ∀ x ∈ Aset, mate x ∈ Mset) (owner_hit : ∀ x ∈ Aset, owner x ∈ Cset)
    (cap : ∀ m ∈ Mset, (Aset.filter (fun x => mate x = m)).card ≤ 2)
    (unique_owners : ∀ m ∈ Mset, Set.InjOn owner ↑(Aset.filter (fun x => mate x = m)))
    (pair_inj : ∀ m ∈ Mset, ∀ n ∈ Mset,
      (Aset.filter (fun x => mate x = m)).card = 2 →
      (Aset.filter (fun x => mate x = n)).card = 2 →
      (Aset.filter (fun x => mate x = m)).image owner =
        (Aset.filter (fun x => mate x = n)).image owner → m = n) :
    Aset.card ≤ Mset.card + Nat.choose Cset.card 2 := by
  let fiber (m : M) := Aset.filter (fun x => mate x = m)
  let D := Mset.filter (fun m => (fiber m).card = 2)
  let pairs (m : M) := (fiber m).image owner
  have map_D : D.image pairs ⊆ Cset.powersetCard 2 := by
    intro s hs
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hs
    obtain ⟨mM,m2⟩ := mem_filter.mp hm
    apply mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact owner_hit p (mem_filter.mp hp).1
    · rw [show pairs m = (fiber m).image owner from rfl,
        card_image_of_injOn (unique_owners m mM)]
      exact m2
  have inj_D : Set.InjOn pairs ↑D := by
    intro m hm n hn hs
    obtain ⟨mM,m2⟩ := mem_filter.mp hm
    obtain ⟨nM,n2⟩ := mem_filter.mp hn
    exact pair_inj m mM n nM m2 n2 hs
  have Dcap : D.card ≤ Nat.choose Cset.card 2 := by
    have h := card_le_card map_D
    rw [card_image_of_injOn inj_D, card_powersetCard] at h
    exact h
  have total : Aset.card = ∑ m ∈ Mset, (fiber m).card := card_eq_sum_card_fiberwise hit
  have bound : ∑ m ∈ Mset, (fiber m).card ≤
      ∑ m ∈ Mset, (1 + (if m ∈ D then 1 else 0)) := by
    apply sum_le_sum
    intro m hm
    have he := cap m hm
    by_cases h : (fiber m).card = 2
    · simp [D,hm,h]
    · have hs : (fiber m).card ≤ 1 := by change (fiber m).card ≤ 2 at he; omega
      simpa [D,hm,h] using hs
  have simp_sum : (∑ m ∈ Mset, (1 + (if m ∈ D then 1 else 0))) = Mset.card+D.card := by
    rw [sum_add_distrib, ← sum_filter]
    have eq : Mset.filter (fun m => m ∈ D) = D :=
      by ext m; exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
    rw [eq]
    simp
  rw [simp_sum] at bound
  exact total.le.trans (bound.trans (Nat.add_le_add_left Dcap _))

theorem singleton_cross {ι : Type*} [Fintype ι] (R : ι → Box)
    (closed : ∀ i, Closed incident (R i)) (cover : CoversZeros incident R)
    {p l : Point} {i : ι} (sing : (R i).1 = {p})
    (right_low : regular (fun j => flipBox (R j)) l) : incident p l := by
  classical
  let dual : Point → Point → Prop := fun l p => incident p l
  let F := fun j => flipBox (R j)
  have cf : CoversZeros dual F := by
    intro q r hz
    obtain ⟨j,hp,hl⟩ := cover r q hz
    exact ⟨j,hl,hp⟩
  by_contra hp
  have res : l ∈ (R i).2 := (closed i).2 l |>.mpr (by simpa [sing] using hp)
  have tr := low_classification dual columnCount commonPointCount F
    (fun j q hq r hr => closed_zero (closed j) r hr q hq) cf l right_low.1
  rcases tr with ⟨j,hj⟩ | th
  · exact right_low.2 j hj
  · have thin := th i res
    have exact_width := closed_width columnCount commonPointCount
      (R := (R i).swap) (⟨(closed i).2,(closed i).1⟩ : Closed dual (R i).swap)
      ⟨l,res⟩ thin
    have rel : (R i).2 = univ \ throughPoint incident p := by
      ext q
      rw [mem_sdiff]
      simpa [sing,mem_throughPoint] using (closed i).2 q
    have count : (R i).2.card = 25 := by
      rw [rel,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      rw [show (throughPoint incident p).card = 6 from rowCount p]
    change (R i).1.card + 5*(R i).2.card = 30 at exact_width
    omega

theorem incident_corner_cost {k : Nat} (R : Fin k → Box)
    (sound : ∀ i, ZeroRectangle incident (R i)) (cover : CoversZeros incident R)
    {p l : Point} (on : incident p l) :
    725 + (∑ i, if p ∈ (R i).1 then (R i).2.card else 0) +
      (∑ i, if l ∈ (R i).2 then (R i).1.card else 0) ≤ ∑ i, area (R i) := by
  classical
  let X := (univ : Finset Point).erase p
  let Y := (univ : Finset Point).erase l
  let cells := zeroCells X Y
  let row := zeroCells {p} (univ : Finset Point)
  let col := zeroCells (univ : Finset Point) {l}
  have part : zeroCells (univ : Finset Point) (univ : Finset Point) = (cells ∪ row) ∪ col := by
    ext xy
    rcases xy with ⟨x,y⟩
    simp only [cells,row,col,X,Y,zeroCells,mem_filter,mem_union,mem_product,mem_univ,true_and,
      mem_singleton,mem_erase,and_true]
    by_cases hp : x = p <;> by_cases hl : y = l <;> simp [hp,hl]
  have d1 : Disjoint cells row := by
    rw [disjoint_left]
    intro xy hm hn
    have hp : xy.1 ≠ p := (mem_erase.mp (mem_product.mp (mem_filter.mp hm).1).1).1
    have he : xy.1 = p := mem_singleton.mp (mem_product.mp (mem_filter.mp hn).1).1
    exact hp he
  have d2 : Disjoint (cells ∪ row) col := by
    rw [disjoint_left]
    intro xy hm hn
    have he : xy.2 = l := mem_singleton.mp (mem_product.mp (mem_filter.mp hn).1).2
    rcases mem_union.mp hm with hm | hm
    · have hs : xy.2 ∈ Y := (mem_product.mp (mem_filter.mp hm).1).2
      exact (mem_erase.mp hs).1 he
    · have hs : xy.1 = p := mem_singleton.mp (mem_product.mp (mem_filter.mp hm).1).1
      have hh := (mem_filter.mp hm).2
      exact hh (hs.symm ▸ he.symm ▸ on)
  have count := congrArg card part
  rw [card_union_of_disjoint d2,card_union_of_disjoint d1,zero_count_rows,zero_count_rows,
    zero_count_columns,card_univ,Fintype.card_fin,card_singleton,card_singleton] at count
  have base_count : cells.card = 725 := by omega
  let trimmed i := ((R i).1.erase p,(R i).2.erase l)
  have counted : cells.card ≤ ∑ i ∈ (univ : Finset (Fin k)), area (trimmed i) := by
    apply covered_area trimmed univ X Y
    intro x hx y hy off
    obtain ⟨i,xi,yi⟩ := cover x y off
    exact ⟨i,mem_univ _,mem_erase.mpr ⟨(mem_erase.mp hx).1,xi⟩,
      mem_erase.mpr ⟨(mem_erase.mp hy).1,yi⟩⟩
  have each (i : Fin k) :
      area (trimmed i) + (if p ∈ (R i).1 then (R i).2.card else 0) +
        (if l ∈ (R i).2 then (R i).1.card else 0) = area (R i) := by
    by_cases hp : p ∈ (R i).1 <;> by_cases hl : l ∈ (R i).2
    · exact False.elim (sound i p hp l hl on)
    · have pos := card_pos.mpr ⟨p,hp⟩
      simp only [hp,hl,area,trimmed,card_erase_of_mem hp,erase_eq_of_notMem hl,↓reduceIte,add_zero]
      have mul := Nat.mul_le_mul_right (R i).2.card pos
      simpa only [Nat.sub_mul,Nat.one_mul] using Nat.sub_add_cancel mul
    · have pos := card_pos.mpr ⟨l,hl⟩
      simp only [hp,hl,area,trimmed,card_erase_of_mem hl,erase_eq_of_notMem hp,↓reduceIte,add_zero]
      have mul := Nat.mul_le_mul_left (R i).1.card pos
      simpa only [Nat.mul_sub_left_distrib,Nat.mul_one] using Nat.sub_add_cancel mul
    · simp [hp,hl,area,trimmed,erase_eq_of_notMem]
  have hsum := sum_congr (s₁ := (univ : Finset (Fin k))) rfl (fun i _ => each i)
  rw [sum_add_distrib,sum_add_distrib] at hsum
  omega

end RectangleJointStrong

namespace RectangleJointStrong

open Finset RectangleReadPairs RectangleJoint

theorem slot_zero_injective_bounds {c s a b r t z δ : Nat}
    (budget : δ ≤ 175) (cost : 35*(c+s)+20*(r+t) ≤ δ)
    (cells : z ≤ r*t) (none : c = 0 → z = 0)
    (one : c = 1 → z ≤ a*b ∧ a+b ≤ r+t ∧ 20*(a+b) ≤ 245-δ+50) :
    z ≤ 9 ∧ (1 ≤ s → z ≤ 6) ∧ (2 ≤ s → z ≤ 2) ∧ (3 ≤ s → z = 0) := by
  by_cases z0 : z = 0
  · simp [z0]
  have cp : 0 < c := by by_contra! h; exact z0 (none (by omega))
  have rp : 0 < r := by
    by_contra! h
    have eq : r = 0 := by omega
    simp [eq,z0] at cells
  have tp : 0 < t := by
    by_contra! h
    have eq : t = 0 := by omega
    simp [eq,z0] at cells
  refine ⟨?_,fun h => cells.trans (smaller_product (by omega)),
    fun h => cells.trans (tiny_product (by omega)),fun h => by omega⟩
  by_cases eq : c = 1
  · obtain ⟨le,count,extra⟩ := one eq
    exact le.trans (small_product (by omega))
  · exact cells.trans (small_product (by omega))

private theorem swapped_pair {p q u v : Point} (ne : p ≠ q)
    (eq : ({p,u} : Finset Point) = {q,v}) : q = u ∧ p = v := by
  have hp : p ∈ ({q,v} : Finset Point) := eq ▸ (mem_insert_self _ _)
  have hq : q ∈ ({p,u} : Finset Point) := eq.symm ▸ (mem_insert_self _ _)
  simp only [mem_insert,mem_singleton] at hp hq
  exact ⟨hq.resolve_left ne.symm,hp.resolve_left ne⟩

structure CellWitness {ι : Type*} (R : ι → Box) (p l : Point) where
  owner : ι
  rowMate : ι
  colMate : ι
  point : Point
  line : Point
  flag : incident point line
  rows : (R owner).1 = (linePoints incident line).erase point
  cols : (R owner).2 = (throughPoint incident point).erase line
  p_mem : p ∈ (R owner).1
  l_mem : l ∈ (R owner).2
  row_pair : (R rowMate).1 = {p,point}
  col_pair : (R colMate).2 = {l,line}
  row_only : ∀ j, p ∈ (R j).1 → j = owner ∨ j = rowMate
  col_only : ∀ j, l ∈ (R j).2 → j = owner ∨ j = colMate

private theorem rows_five {ι : Type*} {R : ι → Box} {p l : Point}
    (A : CellWitness R p l) : (R A.owner).1.card = 5 := by
  have hm : A.point ∈ linePoints incident A.line := mem_linePoints.mpr A.flag
  rw [A.rows,card_erase_of_mem hm,show (linePoints incident A.line).card = 6 from columnCount _]

private theorem cols_five {ι : Type*} {R : ι → Box} {p l : Point}
    (A : CellWitness R p l) : (R A.owner).2.card = 5 := by
  have hm : A.line ∈ throughPoint incident A.point := mem_throughPoint.mpr A.flag
  rw [A.cols,card_erase_of_mem hm,show (throughPoint incident A.point).card = 6 from rowCount _]

theorem injective_mate_cells {ι : Type*} {R : ι → Box} {p q l m : Point}
    (A : CellWitness R p l) (B : CellWitness R q m)
    (roweq : A.rowMate = B.rowMate) (coleq : A.colMate = B.colMate) : p = q ∧ l = m := by
  have er : ({p,A.point} : Finset Point) = {q,B.point} :=
    A.row_pair.symm.trans (roweq ▸ B.row_pair)
  have ec : ({l,A.line} : Finset Point) = {m,B.line} :=
    A.col_pair.symm.trans (coleq ▸ B.col_pair)
  by_cases e : p = q
  · refine ⟨e,?_⟩
    by_contra h
    have own : B.owner = A.owner := by
      have hpB : p ∈ (R B.owner).1 := by rw [e]; exact B.p_mem
      rcases A.row_only _ hpB with j | j
      · exact j
      · have fifth := rows_five B
        rw [j,A.row_pair] at fifth
        have lim := card_insert_le p ({A.point} : Finset Point)
        simp only [card_singleton] at lim
        omega
    have el := (swapped_pair h ec).2
    have belongs : l ∈ (R B.owner).2 := by rw [own]; exact A.l_mem
    rw [B.cols,mem_erase] at belongs
    exact belongs.1 el
  · have hp : p = B.point := (swapped_pair e er).2
    have hq : q = A.point := (swapped_pair e er).1
    by_cases h : l = m
    · have own : B.owner = A.owner := by
        have hlB : l ∈ (R B.owner).2 := by rw [h]; exact B.l_mem
        rcases A.col_only _ hlB with j | j
        · exact j
        · have fifth := cols_five B
          rw [j,A.col_pair] at fifth
          have lim := card_insert_le l ({A.line} : Finset Point)
          simp only [card_singleton] at lim
          omega
      have belongs : p ∈ (R B.owner).1 := by rw [own]; exact A.p_mem
      rw [B.rows,mem_erase] at belongs
      exact (belongs.1 hp).elim
    · have Aon : incident p A.line :=
        mem_linePoints.mp (mem_erase.mp (A.rows ▸ A.p_mem)).2
      have Bon : incident q B.line :=
        mem_linePoints.mp (mem_erase.mp (B.rows ▸ B.p_mem)).2
      have same := (orderFiveRowGeometry incident rowCount commonLineCount).2.1 p q A.line B.line e
        Aon (hq.symm ▸ A.flag) (hp.symm ▸ B.flag) Bon
      have ⟨mA,lB⟩ := swapped_pair h ec
      exact (h (lB.trans (same.symm.trans mA.symm))).elim


theorem have_cell_witness {ι : Type*} [Fintype ι] (R : ι → Box)
    (closed : ∀ j, Closed incident (R j)) (cover : CoversZeros incident R)
    {p l : Point} (rp : regular R p) (rl : regular (fun j => flipBox (R j)) l)
    (off : ¬ incident p l) : Nonempty (CellWitness R p l) := by
  let dual : Point → Point → Prop := fun l p => incident p l
  let F := fun j => flipBox (R j)
  have good (j : ι) := closed_zero (closed j)
  have revGood (j : ι) : ZeroRectangle dual (F j) := fun l hl p hp => good j p hp l hl
  have revCover : CoversZeros dual F := by
    intro l p h
    obtain ⟨j,hp,hl⟩ := cover p l h
    exact ⟨j,hl,hp⟩
  obtain ⟨i,pi,li⟩ := cover p l off
  have row := low_classification incident rowCount commonLineCount R good cover p rp.1
  have col := low_classification dual columnCount commonPointCount F revGood revCover l rl.1
  rcases row with ⟨j,eq⟩ | rows
  · exact (rp.2 j eq).elim
  rcases col with ⟨j,eq⟩ | cols
  · exact (rl.2 j eq).elim
  obtain ⟨q,m,flag,onRows,onCols,_,_⟩ :=
    closed_both_thin_flag (closed i) ⟨p,pi⟩ ⟨l,li⟩ (rows i pi) (cols i li)
  obtain ⟨j,_,jm,oj⟩ := regular_mate rowCount commonLineCount R good cover rp pi onRows
  obtain ⟨k,_,km,ok⟩ := regular_mate (inc := dual) columnCount commonPointCount F revGood revCover rl li onCols
  exact ⟨⟨i,j,k,q,m,flag,onRows,onCols,pi,li,jm,km,oj,ok⟩⟩

theorem regular_zeros_le_mate_pairs {ι : Type*} [Fintype ι] (R : ι → Box)
    (closed : ∀ j, Closed incident (R j)) (cover : CoversZeros incident R)
    (P L : Finset Point) (rp : ∀ p ∈ P, regular R p) (rl : ∀ l ∈ L, regular (fun j => flipBox (R j)) l) :
    (zeroCells P L).card ≤ (univ.filter (fun j => (R j).1.card = 2)).card *
      (univ.filter (fun j => (R j).2.card = 2)).card := by
  classical
  let Z := zeroCells P L
  let A := (univ : Finset ι).filter (fun j => (R j).1.card = 2)
  let B := (univ : Finset ι).filter (fun j => (R j).2.card = 2)
  let get (e : ↥Z) : CellWitness R e.val.1 e.val.2 := by
    obtain ⟨whereXY,off⟩ := mem_filter.mp e.property
    obtain ⟨hp,hl⟩ := mem_product.mp whereXY
    exact Classical.choice (have_cell_witness R closed cover (rp _ hp) (rl _ hl) off)
  let tag (e : ↥Z) : ↥A × ↥B := by
    let w := get e
    refine (⟨w.rowMate,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,
      ⟨w.colMate,mem_filter.mpr ⟨mem_univ _,?_⟩⟩)
    · have no : e.val.1 ≠ w.point := (mem_erase.mp (w.rows ▸ w.p_mem)).1
      simp [w.row_pair,no]
    · have no : e.val.2 ≠ w.line := (mem_erase.mp (w.cols ▸ w.l_mem)).1
      simp [w.col_pair,no]
  have inj : Function.Injective tag := by
    intro u v uv
    have row : (get u).rowMate = (get v).rowMate := congrArg (fun e => e.1.val) uv
    have col : (get u).colMate = (get v).colMate := congrArg (fun e => e.2.val) uv
    obtain ⟨fst,snd⟩ := injective_mate_cells (get u) (get v) row col
    exact Subtype.ext (Prod.ext fst snd)
  have h := Fintype.card_le_of_injective tag inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at h
  exact h


private theorem small_closed_width {inc : Point → Point → Prop} [DecidableRel inc]
    (degree : ∀ p, (univ.filter (fun l => inc p l)).card = 6)
    (join : ∀ p q, p ≠ q → (univ.filter (fun l => inc p l ∧ inc q l)).card = 1)
    {R : Box} (closed : Closed inc R) (h : R.1.card = 1 ∨ R.1.card = 2) :
    R.2.card + 5*R.1.card = 30 := by
  apply closed_width degree join closed (card_pos.mp (by omega))
  unfold rowThin
  rcases h with h | h
  · obtain ⟨p,hp⟩ := card_eq_one.mp h
    have card : (throughPoint inc p).card = 6 := degree p
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (throughPoint inc p).card by omega)
    rw [hp]
    exact ⟨l,fun q hq => (mem_singleton.mp hq).symm ▸ mem_throughPoint.mp hl⟩
  · obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp h
    obtain ⟨l,pl,ql⟩ := (orderFiveRowGeometry inc degree join).1 p q ne
    rw [eq]
    refine ⟨l,fun x hx => ?_⟩
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact pl
    · exact ql

local instance (R : Box) : Decidable (singleSide R) := by
  unfold singleSide
  infer_instance

theorem mate_slots_budget {k : Nat} (R : Fin k → Box) (bound : k ≤ 17)
    (closed : ∀ i, Closed incident (R i)) (cover : CoversZeros incident R)
    (owner : Fin k) (row5 : (R owner).1.card = 5) (col5 : (R owner).2.card = 5) :
    35*(1+(univ.filter (fun i => singleSide (R i))).card) +
      20*((univ.filter (fun i => (R i).1.card = 2)).card +
          (univ.filter (fun i => (R i).2.card = 2)).card) ≤ 175 := by
  classical
  let dual : Point → Point → Prop := fun l p => incident p l
  let F := fun i => flipBox (R i)
  have good (i : Fin k) := closed_zero (closed i)
  have smallL (i : Fin k) (h : (R i).1.card = 1 ∨ (R i).1.card = 2) :=
    small_closed_width rowCount commonLineCount (closed i) h
  have smallR (i : Fin k) (h : (R i).2.card = 1 ∨ (R i).2.card = 2) :
      (R i).1.card + 5*(R i).2.card = 30 :=
    small_closed_width columnCount commonPointCount
      (R := (R i).swap) (⟨(closed i).2,(closed i).1⟩ : Closed dual (R i).swap) h
  have charge (i : Fin k) : area (R i) + (if i=owner then 35 else 0) +
      (if singleSide (R i) then 35 else 0) +
      (if (R i).1.card = 2 then 20 else 0) +
      (if (R i).2.card = 2 then 20 else 0) ≤ 60 := by
    by_cases same : i = owner
    · subst i
      simp [singleSide,area,row5,col5]
    by_cases rl : (R i).1.card=1
    · have width : (R i).2.card = 25 := by have := smallL i (Or.inl rl); omega
      simp [same,singleSide,area,rl,width]
    by_cases rr : (R i).2.card=1
    · have width : (R i).1.card = 25 := by have := smallR i (Or.inl rr); omega
      simp [same,singleSide,area,rr,width]
    by_cases ml : (R i).1.card=2
    · have width : (R i).2.card = 20 := by have := smallL i (Or.inr ml); omega
      simp [same,singleSide,area,ml,width]
    by_cases mr : (R i).2.card=2
    · have width : (R i).1.card = 20 := by have := smallR i (Or.inr mr); omega
      simp [same,singleSide,area,mr,width]
    simpa [same,singleSide,rl,rr,ml,mr] using full_area (good i)
  have indicator (p : Fin k → Prop) [DecidablePred p] (n : Nat) :
      (∑ i : Fin k, if p i then n else 0) = n * (univ.filter p).card := by
    rw [← sum_filter]
    simp [Nat.mul_comm]
  have area_lower : 930 ≤ 5*k + ∑ i : Fin k, area (R i) :=
    RectangleJointDonor.area_lower R
      (fun i p hp l hl => Bool.eq_false_of_not_eq_true (good i p hp l hl))
      (fun p l h => cover p l (fun he => Bool.noConfusion (he.symm.trans h)))
  have h := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => charge i)
  simp only [sum_add_distrib, indicator, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [show (univ.filter (fun i : Fin k => i=owner)) = {owner} by ext; simp,
    card_singleton] at h
  omega

theorem regular_zero_bounds {k : Nat} (R : Fin k → Box) (bound : k ≤ 17)
    (closed : ∀ i, Closed incident (R i)) (cover : CoversZeros incident R)
    (P L : Finset Point) (rp : ∀ p ∈ P, regular R p) (rl : ∀ l ∈ L, regular (fun j => flipBox (R j)) l) :
    let s := (univ.filter (fun i => singleSide (R i))).card
    let z := (zeroCells P L).card
    z ≤ 12 ∧ (1 ≤ s → z ≤ 6) ∧ (2 ≤ s → z ≤ 2) ∧ (3 ≤ s → z = 0) := by
  intro s z
  by_cases z0 : z = 0
  · simp [z0]
  have pos : 0 < (zeroCells P L).card := by change 0 < z; omega
  obtain ⟨⟨p,l⟩,h⟩ := card_pos.mp pos
  obtain ⟨xy,off⟩ := mem_filter.mp h
  obtain ⟨hp,hl⟩ := mem_product.mp xy
  obtain ⟨w⟩ := have_cell_witness R closed cover (rp p hp) (rl l hl) off
  have costs := mate_slots_budget R bound closed cover w.owner (rows_five w) (cols_five w)
  let r := (univ.filter fun j => (R j).1.card=2).card
  let t := (univ.filter fun j => (R j).2.card=2).card
  change 35*(1+s)+20*(r+t) ≤ 175 at costs
  have le : z ≤ r*t := regular_zeros_le_mate_pairs R closed cover P L rp rl
  have ab : r+t ≤ 7 := by omega
  have ac : r ≤ 7 := by omega
  have mul : r*t ≤ 12 := by interval_cases r <;> omega
  refine ⟨le.trans mul,fun h => le.trans (smaller_product (by omega)),
    fun h => le.trans (tiny_product (by omega)),fun h => ?_⟩
  have sum : r+t ≤ 1 := by omega
  have zero : r = 0 ∨ t = 0 := by omega
  rcases zero with z | z <;> simp [z] at le <;> omega

end RectangleJointStrong
