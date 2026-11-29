import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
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
namespace RectangleJointInput

open Finset

private abbrev rowMask (p : Fin 31) := RectangleReadPairs.rows.getD p.val 0

private def colMask (p : Fin 31) : ℕ :=
  ([184551458, 369102916, 738205832, 1476411664, 805339681, 1610679362, 1073875077, 266507, 533014, 1066028, 2132056, 4264112, 8528224, 17056448, 34112896, 68225792, 136451584, 272903168, 545806336, 1091612672, 35741697, 71483394, 142966788, 285933576, 571867152, 1143734304, 139984961, 279969922, 559939844, 1119879688, 92275729] : List ℕ).getD p.val 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem transposed : ∀ p l : Fin 31, (colMask l).testBit p.val = (rowMask p).testBit l.val := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem rowPair : ∀ p q : Fin 31, p ≠ q →
    (rowMask p &&& rowMask q) = 2^(rowMask p &&& rowMask q).log2 ∧
    (rowMask p &&& rowMask q).log2 < 31 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem colPair : ∀ p q : Fin 31, p ≠ q →
    (colMask p &&& colMask q) = 2^(colMask p &&& colMask q).log2 ∧
    (colMask p &&& colMask q).log2 < 31 := by
  decide +kernel

private theorem pair_count (f : Fin 31 → ℕ)
    (valid : ∀ p q, p ≠ q → (f p &&& f q) = 2^(f p &&& f q).log2 ∧ (f p &&& f q).log2 < 31)
    (p q : Fin 31) (ne : p ≠ q) :
    (univ.filter (fun l : Fin 31 => (f p).testBit l.val = true ∧ (f q).testBit l.val = true)).card = 1 := by
  obtain ⟨pow,within⟩ := valid p q ne
  let single : Fin 31 := ⟨(f p &&& f q).log2,within⟩
  apply card_eq_one.mpr
  refine ⟨single,Finset.ext fun l => ?_⟩
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  have hit : ((f p &&& f q).testBit l.val = true) ↔ l = single := by
    rw [pow,Nat.testBit_two_pow,decide_eq_true_eq]
    exact ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩
  rw [Nat.testBit_land,Bool.and_eq_true] at hit
  exact hit

theorem rowJoin (p q : Fin 31) (ne : p ≠ q) :
    (univ.filter (fun l => RectangleReadPairs.incident p l ∧ RectangleReadPairs.incident q l)).card = 1 :=
  pair_count rowMask rowPair p q ne

theorem colJoin (p q : Fin 31) (ne : p ≠ q) :
    (univ.filter (fun l => RectangleReadPairs.incident l p ∧ RectangleReadPairs.incident l q)).card = 1 := by
  have eq : (univ.filter (fun l => RectangleReadPairs.incident l p ∧ RectangleReadPairs.incident l q)) =
      (univ.filter (fun l : Fin 31 => (colMask p).testBit l.val = true ∧
        (colMask q).testBit l.val = true)) := by
    apply Finset.ext
    intro l
    constructor
    · intro h
      obtain ⟨_,hp,hq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _,(transposed l p).trans hp,(transposed l q).trans hq⟩
    · intro h
      obtain ⟨_,hp,hq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _,(transposed l p).symm.trans hp,(transposed l q).symm.trans hq⟩
  rw [eq]
  exact pair_count colMask colPair p q ne

end RectangleJointInput
-- Area estimates from the accepted L-meta-10006 (PR #23889), including work based on L-meta-10002.
namespace RectangleJointDonor

namespace Area

namespace Moments

open scoped BigOperators

abbrev Vertex := Fin 31

def rowDegree (I : Vertex → Vertex → Bool) : Prop :=
  ∀ p, (Finset.univ.filter fun l => I p l = true).card = 6

def uniqueJoin (I : Vertex → Vertex → Bool) : Prop :=
  ∀ p q, p ≠ q → (Finset.univ.filter fun l => I p l = true ∧ I q l = true).card = 1

def EmptyRectangle (I : Vertex → Vertex → Bool) (A B : Finset Vertex) : Prop :=
  ∀ p ∈ A, ∀ l ∈ B, I p l = false

def occupancy (I : Vertex → Vertex → Bool) (A : Finset Vertex) (l : Vertex) : ℕ :=
  (A.filter fun p => I p l = true).card

theorem first_moment (I : Vertex → Vertex → Bool) (A : Finset Vertex)
    (row : rowDegree I) : ∑ l : Vertex, occupancy I A l = 6*A.card := by
  unfold rowDegree at row
  simp only [occupancy, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    (∑ p ∈ A, ∑ l : Vertex, if I p l = true then 1 else 0) =
      ∑ p ∈ A, (Finset.univ.filter fun l => I p l = true).card := by
        simp only [Finset.card_filter]
    _ = 6*A.card := by simp [row, Nat.mul_comm]

private theorem occupancy_square (I : Vertex → Vertex → Bool) (A : Finset Vertex) (l : Vertex) :
    (occupancy I A l)^2 =
      ∑ p ∈ A, ∑ q ∈ A, if I p l = true ∧ I q l = true then 1 else 0 := by
  simp only [occupancy, Finset.card_filter, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  by_cases e : I p l = true <;> by_cases f : I q l = true <;> simp [e,f]

theorem second_moment (I : Vertex → Vertex → Bool) (A : Finset Vertex)
    (row : rowDegree I) (joint : uniqueJoin I) :
    ∑ l : Vertex, (occupancy I A l)^2 = A.card*(A.card+5) := by
  have count (p q : Vertex) :
      (Finset.univ.filter fun l => I p l = true ∧ I q l = true).card =
        (if p = q then 6 else 1) := by
    by_cases e : p = q
    · subst q
      simpa using row p
    · simpa [e] using joint p q e
  have totals (p : Vertex) (hp : p ∈ A) :
      (∑ q ∈ A, if p = q then 6 else 1) = A.card+5 := by
    have summand (q : Vertex) : (if p = q then 6 else 1) = (if p = q then 5 else 0) + 1 := by
      split <;> rfl
    simp [summand, Finset.sum_add_distrib, hp, Nat.add_comm]
  simp only [occupancy_square]
  rw [Finset.sum_comm]
  calc
    (∑ p ∈ A, ∑ l : Vertex, ∑ q ∈ A, if I p l = true ∧ I q l = true then 1 else 0) =
      ∑ p ∈ A, ∑ q ∈ A, (if p = q then 6 else 1) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
        simp only [← Finset.card_filter, count]
    _ = ∑ _p ∈ A, (A.card+5) := Finset.sum_congr rfl totals
    _ = A.card*(A.card+5) := by simp

theorem occupancy_zero (I : Vertex → Vertex → Bool) (A B : Finset Vertex)
    (rect : EmptyRectangle I A B) (l : Vertex) (hl : l ∈ B) : occupancy I A l = 0 := by
  apply Finset.card_eq_zero.2
  apply Finset.eq_empty_iff_forall_notMem.2
  intro p hp
  obtain ⟨hA,on⟩ := Finset.mem_filter.1 hp
  exact Bool.false_ne_true ((rect p hA l hl).symm.trans on)

theorem first_moment_off (I : Vertex → Vertex → Bool) (A B : Finset Vertex)
    (row : rowDegree I) (rect : EmptyRectangle I A B) :
    ∑ l ∈ Finset.univ \ B, occupancy I A l = 6*A.card := by
  have zero : ∑ l ∈ B, occupancy I A l = 0 :=
    Finset.sum_eq_zero fun l hl => occupancy_zero I A B rect l hl
  have split := Finset.sum_sdiff (f := occupancy I A) (Finset.subset_univ B)
  rw [zero,add_zero] at split
  exact split.trans (first_moment I A row)

theorem second_moment_off (I : Vertex → Vertex → Bool) (A B : Finset Vertex)
    (row : rowDegree I) (joint : uniqueJoin I) (rect : EmptyRectangle I A B) :
    ∑ l ∈ Finset.univ \ B, (occupancy I A l)^2 = A.card*(A.card+5) := by
  have zero : ∑ l ∈ B, (occupancy I A l)^2 = 0 :=
    Finset.sum_eq_zero fun l hl => by simp [occupancy_zero I A B rect l hl]
  have split := Finset.sum_sdiff (f := fun l => (occupancy I A l)^2) (Finset.subset_univ B)
  rw [zero,add_zero] at split
  exact split.trans (second_moment I A row joint)

private theorem discrete_square (r k : ℕ) : (2*k+1)*r ≤ r^2+k*(k+1) := by
  have z : 0 ≤ ((r : ℤ)-k)*((r : ℤ)-k-1) := by
    by_cases h : r ≤ k
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  exact_mod_cast (show (2*(k : ℤ)+1)*(r : ℤ) ≤ (r : ℤ)^2+k*(k+1) by nlinarith)

theorem convex_bound (I : Vertex → Vertex → Bool) (A B : Finset Vertex)
    (row : rowDegree I) (joint : uniqueJoin I) (rect : EmptyRectangle I A B) (k : ℕ) :
    (2*k+1)*6*A.card ≤ A.card*(A.card+5)+k*(k+1)*(31-B.card) := by
  have lo : (∑ l ∈ Finset.univ \ B, (2*k+1)*occupancy I A l) ≤
      (∑ l ∈ Finset.univ \ B, ((occupancy I A l)^2+k*(k+1))) :=
    Finset.sum_le_sum fun l _ => discrete_square (occupancy I A l) k
  rw [← Finset.mul_sum, first_moment_off I A B row rect, Finset.sum_add_distrib,
    second_moment_off I A B row joint rect, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin] at lo
  simpa only [Nat.cast_id, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using lo

theorem cap_small (I : Vertex → Vertex → Bool) (A B : Finset Vertex)
    (row : rowDegree I) (joint : uniqueJoin I) (rect : EmptyRectangle I A B) :
    (A.card = 1 → B.card ≤ 25) ∧
    (A.card = 2 → B.card ≤ 20) ∧
    (A.card = 3 → B.card ≤ 16) ∧
    (A.card = 4 → B.card ≤ 13) ∧
    (A.card = 5 → B.card ≤ 11) ∧
    (A.card = 6 → B.card ≤ 10) := by
  have bnd := convex_bound I A B row joint rect 1
  have cb : B.card ≤ 31 := by simpa using Finset.card_le_univ B
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h <;> rw [h] at bnd <;> norm_num at bnd <;> omega

theorem no_nine_by_nine (I : Vertex → Vertex → Bool) (A B : Finset Vertex)
    (row : rowDegree I) (joint : uniqueJoin I) (rect : EmptyRectangle I A B) :
    A.card < 9 ∨ B.card < 9 := by
  by_contra! large
  obtain ⟨A',ha,ha'⟩ := Finset.exists_subset_card_eq large.1
  obtain ⟨B',hb,hb'⟩ := Finset.exists_subset_card_eq large.2
  have newRect : EmptyRectangle I A' B' := fun p hp l hl => rect p (ha hp) l (hb hl)
  have bound := convex_bound I A' B' row joint newRect 2
  rw [ha',hb'] at bound
  norm_num at bound

end Moments

namespace Large

open Finset
open scoped BigOperators

abbrev Place := Fin 31

def hit (I : Place → Place → Bool) (R : Finset Place) (l : Place) : ℕ :=
  (R.filter fun p => I p l = true).card

def tally (k : Place → ℕ) (j : ℕ) : ℕ := (univ.filter fun l => k l = j).card

private theorem sum_tally (k : Place → ℕ) (cap : ∀ l, k l ≤ 6) (f : ℕ → ℕ) :
    (∑ l, f (k l)) = ∑ j ∈ range 7, tally k j * f j := by
  have maps : (↑(univ : Finset Place) : Set Place).MapsTo k (↑(range 7) : Set ℕ) := by
    intro l _
    simpa using (show k l < 7 by have := cap l; omega)
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_congr rfl
  intro j hj
  unfold tally
  apply Finset.sum_const_nat
  intro l hl
  rw [(Finset.mem_filter.mp hl).2]

private theorem tally_constraints (k : Place → ℕ) (cap : ∀ l, k l ≤ 6) :
    tally k 0 + tally k 1 + tally k 2 + tally k 3 + tally k 4 + tally k 5 + tally k 6 = 31 ∧
    tally k 1 + 2 * tally k 2 + 3 * tally k 3 + 4 * tally k 4 + 5 * tally k 5 + 6 * tally k 6 = (∑ l, k l) ∧
    tally k 1 + 4 * tally k 2 + 9 * tally k 3 + 16 * tally k 4 + 25 * tally k 5 + 36 * tally k 6 = (∑ l, (k l)^2) := by
  have count := sum_tally k cap (fun _ => 1)
  have first := sum_tally k cap id
  have second := sum_tally k cap (fun j => j^2)
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, id_eq,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at count first second
  norm_num at count first second
  constructor
  · omega
  constructor <;> omega

private theorem seven_profile (k : Place → ℕ) (cap : ∀ l, k l ≤ 6)
    (first : ∑ l, k l = 42) (second : ∑ l, (k l)^2 = 84) (empty : 9 ≤ tally k 0) :
    tally k 5 = 0 ∧
    ((tally k 1 = 0 ∧ tally k 3 = 0) ∨ (tally k 1 = 3 ∧ tally k 3 = 1)) := by
  obtain ⟨a, b, c⟩ := tally_constraints k cap
  have t4 : tally k 4 = 0 := by omega
  have t5 : tally k 5 = 0 := by omega
  have t6 : tally k 6 = 0 := by omega
  have t3 : tally k 3 ≤ 1 := by omega
  by_cases zero : tally k 3 = 0 <;> omega

private theorem eight_profile (k : Place → ℕ) (cap : ∀ l, k l ≤ 6)
    (first : ∑ l, k l = 48) (second : ∑ l, (k l)^2 = 104) (empty : 8 ≤ tally k 0) :
    ((tally k 1 = 1 ∧ tally k 3 = 3 ∧ tally k 5 = 0) ∨
      (tally k 1 = 0 ∧ tally k 3 = 0 ∧ tally k 4 = 1 ∧ tally k 5 = 0 ∧ tally k 6 = 0)) := by
  obtain ⟨a, b, c⟩ := tally_constraints k cap
  have t5 : tally k 5 = 0 := by omega
  have t6 : tally k 6 = 0 := by omega
  have t4 : tally k 4 ≤ 1 := by omega
  by_cases zero : tally k 4 = 0 <;> omega

private theorem hit_swap (I : Place → Place → Bool) (A B : Finset Place) :
    (∑ l ∈ B, hit I A l) = ∑ p ∈ A, (B.filter fun l => I p l = true).card := by
  unfold hit
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private theorem hit_through (I : Place → Place → Bool) (R : Finset Place) (p : Place)
    (rowDeg : ∀ q, (univ.filter fun l => I q l = true).card = 6)
    (commonLine : ∀ q q' : Place, q ≠ q' → (univ.filter fun l => I q l = true ∧ I q' l = true).card = 1) :
    (∑ l ∈ univ.filter (fun l => I p l = true), hit I R l) = R.card + if p ∈ R then 5 else 0 := by
  rw [hit_swap]
  have factor (q : Place) :
      (((univ.filter fun l => I p l = true).filter fun l => I q l = true).card) = 1 + if q = p then 5 else 0 := by
    by_cases h : q = p
    · subst q
      simpa [Finset.filter_filter, and_self] using rowDeg p
    · simpa [Finset.filter_filter, h] using commonLine p q (Ne.symm h)
  simp_rw [factor]
  rw [Finset.sum_add_distrib]
  simp

private theorem hit_cap (I : Place → Place → Bool) (R : Finset Place)
    (colDeg : ∀ q, (univ.filter fun p => I p q = true).card = 6) (l : Place) : hit I R l ≤ 6 := by
  rw [← colDeg l]
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.subset_univ R)

def oddLines (k : Place → ℕ) : Finset Place := univ.filter fun l => k l % 2 = 1

private theorem sum_mod_eq_odd_card (k : Place → ℕ) : (∑ l, k l % 2) = (oddLines k).card := by
  unfold oddLines
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  split <;> omega

private theorem odd_count (k : Place → ℕ) (cap : ∀ l, k l ≤ 6) :
    (oddLines k).card = tally k 1 + tally k 3 + tally k 5 := by
  have t := sum_tally k cap (fun n => n % 2)
  rw [← sum_mod_eq_odd_card, t]
  norm_num [Finset.sum_range_succ]

private theorem parity_through (I : Place → Place → Bool) (R : Finset Place) (p : Place)
    (rowDeg : ∀ q, (univ.filter fun l => I q l = true).card = 6)
    (commonLine : ∀ q q' : Place, q ≠ q' → (univ.filter fun l => I q l = true ∧ I q' l = true).card = 1) :
    ((oddLines (hit I R)).filter fun l => I p l = true).card % 2 =
      (R.card + if p ∈ R then 5 else 0) % 2 := by
  have total := hit_through I R p rowDeg commonLine
  rw [← total, Finset.sum_nat_mod]
  congr 1
  unfold oddLines
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.filter_filter]
  apply Finset.sum_congr rfl
  intro l _
  by_cases v : I p l = true
  · simp only [v, and_true, ite_true]
    split <;> omega
  · simp [v]

abbrev transpose (I : Place → Place → Bool) : Place → Place → Bool := fun r c => I c r

private theorem odd_transpose_eq (I : Place → Place → Bool) (R : Finset Place)
    (rowDeg : ∀ q, (univ.filter fun l => I q l = true).card = 6)
    (commonLine : ∀ q q' : Place, q ≠ q' → (univ.filter fun l => I q l = true ∧ I q' l = true).card = 1) :
    oddLines (hit (transpose I) (oddLines (hit I R))) = if R.card % 2 = 1 then Rᶜ else R := by
  ext p
  have h := parity_through I R p rowDeg commonLine
  change hit (transpose I) (oddLines (hit I R)) p % 2 = (R.card + if p ∈ R then 5 else 0) % 2 at h
  rw [oddLines, Finset.mem_filter, and_iff_right (Finset.mem_univ p), h]
  by_cases hp : p ∈ R <;> by_cases hr : R.card % 2 = 1 <;> simp [hp, hr] <;> omega

private theorem odd_lt_of_four (k : Place → ℕ) (first : ∑ p, k p = 24) (second : ∑ p, (k p)^2 = 36) :
    (oddLines k).card < 24 := by
  have each (p : Place) : k p % 2 ≤ k p := Nat.mod_le _ _
  have dom : (oddLines k).card ≤ 24 := by
    rw [← sum_mod_eq_odd_card, ← first]
    exact Finset.sum_le_sum (fun p _ => each p)
  by_contra fail
  have equal : (∑ p, k p % 2) = ∑ p, k p := by rw [sum_mod_eq_odd_card, first]; omega
  have equalEach := (Finset.sum_eq_sum_iff_of_le (fun p _ => each p)).mp equal
  have sq (p : Place) : (k p)^2 = k p := by
    have e := equalEach p (Finset.mem_univ _)
    have h : k p = 0 ∨ k p = 1 := by omega
    rcases h with zero | one
    · simp [zero]
    · simp [one]
  simp_rw [sq] at second
  omega

private theorem odd_ge_of_four (k : Place → ℕ) (first : ∑ p, k p = 24) (second : ∑ p, (k p)^2 = 36) :
    12 ≤ (oddLines k).card := by
  have each (p : Place) : 2 * k p ≤ (k p)^2 + k p % 2 := by
    by_cases h : 2 ≤ k p
    · rw [pow_two]
      exact Nat.le_add_right_of_le (Nat.mul_le_mul_right (k p) h)
    · have small : k p = 0 ∨ k p = 1 := by omega
      rcases small with zero | one
      · simp [zero]
      · simp [one]
  have all := Finset.sum_le_sum (s := (Finset.univ : Finset Place)) (fun p _ => each p)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, first, second, sum_mod_eq_odd_card] at all
  omega

abbrev transposeMoments (I : Place → Place → Bool) : Prop :=
  ∀ L : Finset Place, (∑ p, hit (transpose I) L p) = 6 * L.card ∧
    (∑ p, (hit (transpose I) L p)^2) = L.card * (L.card + 5)

-- Seven selected points in the order-five plane avoid at most eight lines.
theorem empty_le_eight_of_seven (I : Place → Place → Bool) (R : Finset Place)
    (rowDeg : ∀ q, (univ.filter fun l => I q l = true).card = 6)
    (colDeg : ∀ q, (univ.filter fun p => I p q = true).card = 6)
    (commonLine : ∀ q q' : Place, q ≠ q' → (univ.filter fun l => I q l = true ∧ I q' l = true).card = 1)
    (hr : R.card = 7) (first : (∑ l, hit I R l) = 6 * R.card)
    (second : (∑ l, (hit I R l)^2) = R.card * (R.card + 5))
    (tm : transposeMoments I) : tally (hit I R) 0 ≤ 8 := by
  by_contra tooMany
  have missing : 9 ≤ tally (hit I R) 0 := by omega
  have cap := hit_cap I R colDeg
  let L := oddLines (hit I R)
  have hL : L.card = 0 ∨ L.card = 4 := by
    rw [show L.card = tally (hit I R) 1 + tally (hit I R) 3 + tally (hit I R) 5 from odd_count _ cap]
    obtain ⟨five, profile⟩ := seven_profile _ cap (by simpa [hr] using first)
      (by simpa [hr] using second) missing
    rcases profile with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, five]
  have transposeCard : (oddLines (hit (transpose I) L)).card = 24 := by
    have h := congrArg Finset.card (odd_transpose_eq I R rowDeg commonLine)
    norm_num [hr] at h
    simpa [L, Finset.card_compl, hr] using h
  rcases hL with zero | four
  · have Lempty : L = ∅ := Finset.card_eq_zero.mp zero
    simp [Lempty, oddLines, hit] at transposeCard
  · obtain ⟨a, b⟩ := tm L
    rw [four] at a b
    have below := odd_lt_of_four _ a b
    omega

-- Eight selected points in the order-five plane avoid at most seven lines.
theorem empty_le_seven_of_eight (I : Place → Place → Bool) (R : Finset Place)
    (rowDeg : ∀ q, (univ.filter fun l => I q l = true).card = 6)
    (colDeg : ∀ q, (univ.filter fun p => I p q = true).card = 6)
    (commonLine : ∀ q q' : Place, q ≠ q' → (univ.filter fun l => I q l = true ∧ I q' l = true).card = 1)
    (hr : R.card = 8) (first : (∑ l, hit I R l) = 6 * R.card)
    (second : (∑ l, (hit I R l)^2) = R.card * (R.card + 5))
    (tm : transposeMoments I) : tally (hit I R) 0 ≤ 7 := by
  by_contra tooMany
  have missing : 8 ≤ tally (hit I R) 0 := by omega
  have cap := hit_cap I R colDeg
  let L := oddLines (hit I R)
  have hL : L.card = 0 ∨ L.card = 4 := by
    rw [show L.card = tally (hit I R) 1 + tally (hit I R) 3 + tally (hit I R) 5 from odd_count _ cap]
    obtain ⟨a, b, c⟩ | ⟨a, b, _, c, _⟩ := eight_profile _ cap (by simpa [hr] using first)
      (by simpa [hr] using second) missing <;> simp [a, b, c]
  have transposeCard : (oddLines (hit (transpose I) L)).card = 8 := by
    have h := congrArg Finset.card (odd_transpose_eq I R rowDeg commonLine)
    norm_num [hr] at h
    simpa [L] using h
  rcases hL with zero | four
  · have Lempty : L = ∅ := Finset.card_eq_zero.mp zero
    simp [Lempty, oddLines, hit] at transposeCard
  · obtain ⟨a, b⟩ := tm L
    rw [four] at a b
    have above := odd_ge_of_four _ a b
    omega

end Large

def matrix : Fin 31 → Fin 31 → Bool := fun i j =>
  (([1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210,
    134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584,
    6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504,
    1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868,
    570949736] : List ℕ).getD i.val 0).testBit j.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem matrix_row_degree : ∀ p : Fin 31,
    (Finset.univ.filter fun l => matrix p l = true).card = 6 := by
  intro p
  fin_cases p <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem matrix_col_degree : ∀ l : Fin 31,
    (Finset.univ.filter fun p => matrix p l = true).card = 6 := by
  intro l
  fin_cases l <;> decide

theorem matrix_row_join : ∀ p q : Fin 31, p ≠ q →
    (Finset.univ.filter fun l => matrix p l = true ∧ matrix q l = true).card = 1 :=
  RectangleJointInput.rowJoin
theorem matrix_col_join : ∀ l m : Fin 31, l ≠ m →
    (Finset.univ.filter fun p => matrix p l = true ∧ matrix p m = true).card = 1 :=
  RectangleJointInput.colJoin

-- Number of possible columns when the number of chosen rows is small.
def RowCaps (r c : ℕ) : Prop :=
  (r = 1 → c ≤ 25) ∧ (r = 2 → c ≤ 20) ∧ (r = 3 → c ≤ 16) ∧
  (r = 4 → c ≤ 13) ∧ (r = 5 → c ≤ 11) ∧ (r = 6 → c ≤ 10) ∧
  (r = 7 → c ≤ 8) ∧ (r = 8 → c ≤ 7)

private theorem small_side {r c : ℕ} (small : r ≤ 8) (caps : RowCaps r c) :
    r*c ≤ 60 ∧ (56 < r*c → r = 6 ∧ c = 10) := by
  rcases caps with ⟨c1,c2,c3,c4,c5,c6,c7,c8⟩
  interval_cases r
  · simp
  · have := c1 rfl; omega
  · have := c2 rfl; omega
  · have := c3 rfl; omega
  · have := c4 rfl; omega
  · have := c5 rfl; omega
  · have := c6 rfl; omega
  · have := c7 rfl; omega
  · have := c8 rfl; omega

-- Exchanging rows and columns preserves area. Only the two orientations of
-- the 6 by 10 shape can have area greater than 56.
theorem area_and_large_shapes {r c : ℕ} (minSide : r ≤ 8 ∨ c ≤ 8)
    (rows : RowCaps r c) (cols : RowCaps c r) :
    r*c ≤ 60 ∧ (56 < r*c → (r = 6 ∧ c = 10) ∨ (r = 10 ∧ c = 6)) := by
  rcases minSide with row | col
  · obtain ⟨bound,shape⟩ := small_side row rows
    exact ⟨bound,fun h => .inl (shape h)⟩
  · obtain ⟨bound,shape⟩ := small_side col cols
    rw [Nat.mul_comm] at bound shape
    exact ⟨bound,fun h => .inr (shape h).symm⟩

theorem area_le_60 {r c : ℕ} (minSide : r ≤ 8 ∨ c ≤ 8)
    (rows : RowCaps r c) (cols : RowCaps c r) : r*c ≤ 60 :=
  (area_and_large_shapes minSide rows cols).1

theorem area_le_56_of_odd_width {r c : ℕ} (minSide : r ≤ 8 ∨ c ≤ 8)
    (rows : RowCaps r c) (cols : RowCaps c r) (oddWidth : c % 2 = 1) :
    r*c ≤ 56 := by
  by_contra! large
  rcases (area_and_large_shapes minSide rows cols).2 large with ⟨_,h⟩ | ⟨_,h⟩ <;>
    rw [h] at oddWidth <;> contradiction

open scoped BigOperators
open RectangleJointDonor.Area.Moments
open RectangleJointDonor.Area.Large (hit tally transpose empty_le_eight_of_seven empty_le_seven_of_eight)

private theorem abstract_row_caps (I : Fin 31 → Fin 31 → Bool) (A B : Finset (Fin 31))
    (row : rowDegree I) (col : rowDegree (transpose I))
    (joint : uniqueJoin I) (jointCol : uniqueJoin (transpose I))
    (rect : EmptyRectangle I A B) : RowCaps A.card B.card := by
  obtain ⟨s1,s2,s3,s4,s5,s6⟩ := cap_small I A B row joint rect
  have zeros : B.card ≤ tally (hit I A) 0 := by
    apply Finset.card_le_card
    intro l lm
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ l,occupancy_zero I A B rect l lm⟩
  have first : ∑ l : Fin 31, hit I A l = 6*A.card := first_moment I A row
  have second : ∑ l : Fin 31, (hit I A l)^2 = A.card*(A.card+5) := second_moment I A row joint
  have transposed (L : Finset (Fin 31)) :
      (∑ p : Fin 31, hit (transpose I) L p = 6*L.card) ∧
      (∑ p : Fin 31, (hit (transpose I) L p)^2 = L.card*(L.card+5)) :=
    ⟨first_moment (transpose I) L col,second_moment (transpose I) L col jointCol⟩
  refine ⟨s1,s2,s3,s4,s5,s6,?_,?_⟩
  · intro h
    exact zeros.trans (empty_le_eight_of_seven I A row col joint h first second transposed)
  · intro h
    exact zeros.trans (empty_le_seven_of_eight I A row col joint h first second transposed)

private theorem matrix_caps (A B : Finset (Fin 31)) (rect : EmptyRectangle matrix A B) :
    (A.card ≤ 8 ∨ B.card ≤ 8) ∧ RowCaps A.card B.card ∧ RowCaps B.card A.card := by
  have reverse : EmptyRectangle (transpose matrix) B A :=
    fun l lm p pm => rect p pm l lm
  have minSide := no_nine_by_nine matrix A B matrix_row_degree matrix_row_join rect
  refine ⟨minSide.imp (fun h => by omega) (fun h => by omega),?_,?_⟩
  · exact abstract_row_caps matrix A B matrix_row_degree matrix_col_degree matrix_row_join matrix_col_join rect
  · exact abstract_row_caps (transpose matrix) B A matrix_col_degree matrix_row_degree matrix_col_join matrix_row_join reverse

theorem matrix_area_le_60 (A B : Finset (Fin 31))
    (rect : ∀ p ∈ A, ∀ l ∈ B, matrix p l = false) : A.card * B.card ≤ 60 := by
  obtain ⟨small,rs,cs⟩ := matrix_caps A B rect
  exact area_le_60 small rs cs
end Area

-- Reflection in the span of the rectangle row vectors fixes their total weight.
abbrev V := Fin 31
abbrev E := EuclideanSpace ℝ V
abbrev Box := Finset V × Finset V
noncomputable def basisVector (j : V) : E := EuclideanSpace.basisFun V ℝ j
theorem basis_apply (j k : V) : basisVector j k = if k=j then 1 else 0 := by
  simp [basisVector,EuclideanSpace.basisFun_apply,PiLp.single_apply,eq_comm]
theorem trace_reflect (K : Submodule ℝ E) :
    ∑ j : V, (K.reflection (basisVector j)) j = 2*(Module.finrank ℝ K : ℝ)-31 := by
  classical
  let P := K.orthogonalProjectionOnto.toLinearMap
  have comp : P.comp K.subtype = LinearMap.id := by
    ext x
    simp [P]
  have fe : K.reflection.toLinearEquiv.toLinearMap = (2:ℝ) • (K.subtype.comp P) - LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (2 : ℕ) • K.starProjection x - x = (2 : ℝ) • (K.orthogonalProjectionOnto x : E) - x
    rw [two_smul,two_smul]
    rfl
  have tr := LinearMap.trace_comp_comm' P K.subtype
  rw [comp,LinearMap.trace_id] at tr
  have diagon : ∀ (f : E →ₗ[ℝ] E), (∑ j : V, (f (basisVector j)) j) = LinearMap.trace ℝ E f := by
    intro f
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun V ℝ).toBasis]
    simp [Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply,basisVector]
  change (∑ j : V, (K.reflection.toLinearEquiv.toLinearMap (basisVector j)) j) = _
  rw [diagon K.reflection.toLinearEquiv.toLinearMap,fe]
  simp [tr,LinearMap.trace_id]
-- The incidence vectors have norm eleven, and their column sums are the scaled basis.
open scoped BigOperators
abbrev matrix := Area.matrix
def zeros (j : V) := Finset.univ.filter (fun i => matrix i j = false)
def code (i j : V) : ℤ := if matrix i j then -4 else 1
noncomputable def q (i : V) : E := WithLp.toLp 2 (fun j => (code i j : ℝ))
theorem q_apply (i j : V) : q i j = (code i j : ℝ) := rfl
theorem norm_table : ∀ i : V, (∑ j : V, (code i j)^2) = 121 := by
  intro i
  fin_cases i <;> decide
set_option maxRecDepth 20000 in
theorem column_table : ∀ j k : V, ∑ i ∈ zeros j, code i k = if k=j then 25 else 0 := by
  intro j
  fin_cases j <;> decide
theorem count_table : ∀ j : V, (zeros j).card=25 := by decide +kernel
theorem norm_q (i : V) : ‖q i‖=11 := by
  rw [EuclideanSpace.norm_eq]
  have n : (∑ j : V, (q i j)^2) = (121:ℝ) := by
    simp only [q_apply]; exact_mod_cast norm_table i
  simp only [Real.norm_eq_abs,sq_abs]
  rw [n, show (121 : ℝ) = (11 : ℝ)^2 by norm_num, Real.sqrt_sq_eq_abs]
  norm_num

noncomputable def ev (j : V) : E →ₗ[ℝ] ℝ := (EuclideanSpace.basisFun V ℝ).toBasis.coord j
theorem ev_apply (j : V) (v : E) : ev j v = v j := rfl
theorem column_sum (j : V) : ∑ i ∈ zeros j, q i = (25:ℝ) • basisVector j := by
  ext k
  change ev k (∑ i ∈ zeros j, q i) = ev k ((25:ℝ) • basisVector j)
  rw [map_sum,map_smul]
  simp only [ev_apply,q_apply,basis_apply,smul_eq_mul]
  split_ifs with eq
  · have t := column_table j k
    rw [ite_eq_left eq] at t
    simp; exact_mod_cast t
  · have t := column_table j k
    rw [ite_eq_right eq] at t
    simp; exact_mod_cast t

noncomputable def w (K : Submodule ℝ E) (i j : V) : ℝ := 11 - (K.reflection (q i)) j
theorem w_ge (K : Submodule ℝ E) (i j : V) : 0 ≤ w K i j := by
  have lt := PiLp.norm_apply_le (K.reflection (q i)) j
  rw [LinearIsometryEquiv.norm_map,norm_q,Real.norm_eq_abs] at lt
  exact sub_nonneg.mpr ((le_abs_self _).trans lt)

theorem w_column (K : Submodule ℝ E) (j : V) :
    ∑ i ∈ zeros j, w K i j = 275-25*(K.reflection (basisVector j)) j := by
  let linear := (ev j).comp K.reflection.toLinearEquiv.toLinearMap
  have col := congrArg linear (column_sum j)
  rw [map_sum,map_smul] at col
  change (∑ i ∈ zeros j, (K.reflection (q i)) j) = (25:ℝ) * (K.reflection (basisVector j)) j at col
  simp [w,Finset.sum_sub_distrib,count_table,col]
  norm_num
theorem w_total (K : Submodule ℝ E) :
    ∑ j : V, ∑ i ∈ zeros j, w K i j = 9300-50*(Module.finrank ℝ K : ℝ) := by
  simp_rw [w_column]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,trace_reflect]
  simp; ring
-- Each rectangle pays ten times its area. Covering all zero entries pays at least
-- 9300 minus fifty times the dimension of the span.
open scoped BigOperators
noncomputable def rowVector (R : Box) := ∑ i ∈ R.1, q i
noncomputable def boxCharge (K : Submodule ℝ E) (R : Box) : ℝ :=
  ∑ j ∈ R.2, ∑ i ∈ R.1, w K i j
def plain (R : Box) := ∀ i∈R.1, ∀ j∈R.2, matrix i j=false

theorem charge_eq (K : Submodule ℝ E) (R : Box) (hr : rowVector R∈K) (good : plain R) :
    boxCharge K R = 10*(R.1.card:ℝ)*(R.2.card:ℝ) := by
  classical
  have part (j : V) (hj : j∈R.2) : ∑ i ∈ R.1, w K i j = 10*(R.1.card:ℝ) := by
    have hx := congrArg (ev j) (K.reflection_mem_subspace_eq_self hr)
    simp only [rowVector,map_sum] at hx
    change ∑ i ∈ R.1, (K.reflection (q i)) j = ∑ i ∈ R.1, q i j at hx
    have units : ∑ i ∈ R.1, q i j = R.1.card := by
      calc
        _ = ∑ _i ∈ R.1, (1:ℝ) := Finset.sum_congr rfl (fun i hi => by simp [q_apply,code,good i hi j hj])
        _ = _ := by simp
    unfold w; rw [Finset.sum_sub_distrib,hx,units]; simp; ring
  unfold boxCharge
  rw [Finset.sum_congr rfl part]
  simp; ring

noncomputable def cellCharge (K : Submodule ℝ E) (R : Box) (i j : V) : ℝ :=
  if i∈R.1 ∧ j∈R.2 then w K i j else 0

theorem cc_nonneg (K : Submodule ℝ E) (R : Box) (i j : V) : 0≤cellCharge K R i j := by
  unfold cellCharge; split <;> simp [w_ge]
theorem cc_total (K : Submodule ℝ E) (R : Box) :
    ∑ j : V, ∑ i : V, cellCharge K R i j = boxCharge K R := by
  classical
  have col (j : V) : (∑ i : V, cellCharge K R i j) =
      if j∈R.2 then ∑ i ∈ R.1, w K i j else 0 := by
    by_cases hj : j∈R.2
    · simp [cellCharge,hj]
    · simp [cellCharge,hj]
  simp only [col,← Finset.sum_filter]
  simp [boxCharge]

theorem cover_charge {k : ℕ} (K : Submodule ℝ E) (R : Fin k → Box)
    (covers : ∀ i j, matrix i j=false → ∃ t, i∈(R t).1 ∧ j∈(R t).2) :
    (∑ j : V, ∑ i ∈ zeros j, w K i j) ≤ ∑ t, boxCharge K (R t) := by
  classical
  have single (i j : V) (h : i∈zeros j) : w K i j ≤ ∑ t, cellCharge K (R t) i j := by
    obtain ⟨t, ht⟩ := covers i j (Finset.mem_filter.mp h).2
    have le := Finset.single_le_sum (f:=fun s : Fin k => cellCharge K (R s) i j)
      (fun s _ => cc_nonneg K (R s) i j) (Finset.mem_univ t)
    simpa [cellCharge,ht] using le
  have byCol (j : V) : ∑ i ∈ zeros j, w K i j ≤ ∑ t, ∑ i : V, cellCharge K (R t) i j := by
    calc
      _ ≤ ∑ i ∈ zeros j, ∑ t, cellCharge K (R t) i j := Finset.sum_le_sum (fun i hi => single i j hi)
      _ = ∑ t, ∑ i ∈ zeros j, cellCharge K (R t) i j := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum (fun t _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => cc_nonneg K (R t) i j))
  calc
    _ ≤ ∑ j : V, ∑ t, ∑ i : V, cellCharge K (R t) i j := Finset.sum_le_sum (fun j _ => byCol j)
    _ = ∑ t, ∑ j : V, ∑ i : V, cellCharge K (R t) i j := Finset.sum_comm
    _ = _ := by simp only [cc_total]

theorem area_lower {k : ℕ} (R : Fin k → Box) (allgood : ∀ t, plain (R t))
    (covers : ∀ i j, matrix i j=false → ∃ t, i∈(R t).1 ∧ j∈(R t).2) :
    930 ≤ 5*k + ∑ t, (R t).1.card * (R t).2.card := by
  classical
  let K := Submodule.span ℝ (Set.range (fun t => rowVector (R t)))
  have dim : Module.finrank ℝ K ≤ k := by
    simpa [K, Set.finrank] using (finrank_range_le_card (R:=ℝ) (fun t => rowVector (R t)))
  have ch (t : Fin k) := charge_eq K (R t) (Submodule.subset_span (Set.mem_range_self t)) (allgood t)
  have cover := cover_charge K R covers
  simp only [w_total,ch,mul_assoc,← Finset.mul_sum] at cover
  have dk : (Module.finrank ℝ K:ℝ) ≤ k := by exact_mod_cast dim
  have res : (930:ℝ) ≤ 5 * (k:ℝ) + ∑ t, ((R t).1.card:ℝ) * (R t).2.card := by linarith
  exact_mod_cast res


end RectangleJointDonor
namespace RectangleReadPairs
theorem rowCount : ∀ p : Fin 31, (Finset.univ.filter fun l => incident p l).card = 6 :=
  RectangleJointDonor.Area.matrix_row_degree
theorem columnCount : ∀ l : Fin 31, (Finset.univ.filter fun p => incident p l).card = 6 :=
  RectangleJointDonor.Area.matrix_col_degree
theorem commonLineCount : ∀ p q : Fin 31, p ≠ q →
    (Finset.univ.filter fun l => incident p l ∧ incident q l).card = 1 :=
  RectangleJointDonor.Area.matrix_row_join
theorem commonPointCount : ∀ l m : Fin 31, l ≠ m →
    (Finset.univ.filter fun p => incident p l ∧ incident p m).card = 1 :=
  RectangleJointDonor.Area.matrix_col_join
end RectangleReadPairs

namespace RectangleReadPairs
theorem listCover {P L : Type*} (inc : P → L → Prop)
    (C : List (Finset P × Finset L))
    (zero : ∀ r ∈ C, ZeroRectangle inc r)
    (cover : ∀ p l, ¬inc p l → ∃ r ∈ C, p ∈ r.1 ∧ l ∈ r.2) :
    (∀ i : Fin C.length, ZeroRectangle inc (C.get i)) ∧ CoversZeros inc C.get := by
  have zer (i : Fin C.length) : ZeroRectangle inc (C.get i) :=
    zero _ (List.getElem_mem i.isLt)
  have cov : CoversZeros inc C.get := by
    intro p l absent
    obtain ⟨r, hr, rp, rl⟩ := cover p l absent
    obtain ⟨i, hi, value⟩ := List.mem_iff_getElem.mp hr
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · change p ∈ C[i].1
      rwa [value]
    · change l ∈ C[i].2
      rwa [value]
  exact ⟨zer,cov⟩


end RectangleReadPairs
namespace RectangleJoint

open RectangleReadPairs
open scoped BigOperators

variable {P L : Type*}

def rowThin (inc : P → L → Prop) (r : Finset P × Finset L) : Prop :=
  ∃ l, ∀ p ∈ r.1, inc p l

def colThin (inc : P → L → Prop) (r : Finset P × Finset L) : Prop :=
  ∃ p, ∀ l ∈ r.2, inc p l

/-- A common line and the individual lines through the chosen points
exclude exactly five additional lines per point. -/
theorem thin_shore_bound [Fintype L] [DecidableEq L] (inc : P → L → Prop)
    [DecidableRel inc] (total : Fintype.card L = 31)
    (degree : ∀ p, (Finset.univ.filter fun l => inc p l).card = 6)
    (unique : ∀ p q l m, p ≠ q → inc p l → inc q l → inc p m → inc q m → l = m)
    {r : Finset P × Finset L} (zero : ZeroRectangle inc r)
    (nonempty : r.1.Nonempty) (thin : rowThin inc r) :
    r.2.card + 5*r.1.card ≤ 30 := by
  obtain ⟨c, hc⟩ := thin
  obtain ⟨p₀, hp₀⟩ := nonempty
  let others (p : P) := (Finset.univ.filter fun l => inc p l).erase c
  have othersCard (p : P) (hp : p ∈ r.1) : (others p).card = 5 := by
    have hpc : c ∈ (Finset.univ.filter fun l => inc p l) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc p hp⟩
    change ((Finset.univ.filter fun l => inc p l).erase c).card = 5
    rw [Finset.card_erase_of_mem hpc, degree]
  have separated : (r.1 : Set P).PairwiseDisjoint others := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro l hlp hlq
    have hpc := hc p hp
    have hqc := hc q hq
    have hpl : inc p l := (Finset.mem_filter.mp (Finset.mem_erase.mp hlp).2).2
    have hql : inc q l := (Finset.mem_filter.mp (Finset.mem_erase.mp hlq).2).2
    exact (Finset.mem_erase.mp hlp).1 (unique p q l c hpq hpl hql hpc hqc)
  let excluded := r.1.biUnion others
  have count : excluded.card = 5*r.1.card := by
    change (r.1.biUnion others).card = 5*r.1.card
    rw [Finset.card_biUnion separated]
    calc
      ∑ p ∈ r.1, (others p).card = ∑ _p ∈ r.1, 5 := Finset.sum_congr rfl othersCard
      _ = _ := by simp [Nat.mul_comm]
  have avoiding : Disjoint r.2 excluded := by
    apply Finset.disjoint_left.mpr
    intro l hl he
    obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.mp he
    exact zero p hp l hl (Finset.mem_filter.mp (Finset.mem_erase.mp hp').2).2
  have sub : r.2 ∪ excluded ⊆ (Finset.univ : Finset L).erase c := by
    intro l hl
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rcases Finset.mem_union.mp hl with hl | hl
    · intro heq
      exact zero p₀ hp₀ l hl (heq.symm ▸ hc p₀ hp₀)
    · obtain ⟨p, _, hp'⟩ := Finset.mem_biUnion.mp hl
      exact (Finset.mem_erase.mp hp').1
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint avoiding, count,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, total] at bound
  exact bound

private theorem area_of_shore {s t : Nat} (bound : t+5*s ≤ 30) : s*t ≤ 45 := by
  have cap : s < 7 := by omega
  interval_cases s <;> omega

variable {r : Finset (Fin 31) × Finset (Fin 31)}

theorem row_thin_shore (zero : ZeroRectangle incident r)
    (nonempty : r.1.Nonempty) (thin : rowThin incident r) :
    r.2.card + 5*r.1.card ≤ 30 :=
  thin_shore_bound incident (Fintype.card_fin 31) rowCount
    (orderFiveRowGeometry incident rowCount commonLineCount).2.1 zero nonempty thin

theorem col_thin_shore (zero : ZeroRectangle incident r)
    (nonempty : r.2.Nonempty) (thin : colThin incident r) :
    r.1.card + 5*r.2.card ≤ 30 := by
  let inc := fun l p => incident p l
  have zeroSwap : ZeroRectangle inc r.swap := fun l hl p hp => zero p hp l hl
  exact thin_shore_bound inc (Fintype.card_fin 31) columnCount
    (orderFiveRowGeometry inc columnCount commonPointCount).2.1 zeroSwap nonempty thin

theorem row_thin_area (zero : ZeroRectangle incident r) (thin : rowThin incident r) :
    r.1.card*r.2.card ≤ 45 := by
  by_cases hn : r.1.Nonempty
  · exact area_of_shore (row_thin_shore zero hn thin)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem col_thin_area (zero : ZeroRectangle incident r) (thin : colThin incident r) :
    r.1.card*r.2.card ≤ 45 := by
  by_cases hn : r.2.Nonempty
  · exact Nat.mul_comm _ _ ▸ area_of_shore (col_thin_shore zero hn thin)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem both_thin_area (zero : ZeroRectangle incident r) (row : rowThin incident r)
    (col : colThin incident r) : r.1.card*r.2.card ≤ 25 := by
  by_cases hs : r.1.Nonempty
  · by_cases ht : r.2.Nonempty
    · have hs' := Finset.card_pos.mpr hs
      have ht' := Finset.card_pos.mpr ht
      have left := row_thin_shore zero hs row
      have right := col_thin_shore zero ht col
      have h1 : r.1.card ≤ 5 := by omega
      have h2 : r.2.card ≤ 5 := by omega
      exact Nat.mul_le_mul h1 h2
    · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end RectangleJoint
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
namespace RectangleJoint

private theorem degree_bound (d : ℕ) : 6 * d ≤ d * (d-1) + 12 := by
  by_cases large : 4 ≤ d
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le large
    rw [show 4 + k - 1 = 3 + k by omega]
    nlinarith [Nat.zero_le (k * k)]
  · interval_cases d <;> decide

theorem incidence_upper {P L : Type*} [DecidableEq P] (inc : P → L → Prop)
    [DecidableRel inc]
    (unique : ∀ p q l m, p ≠ q → inc p l → inc q l → inc p m → inc q m → l = m)
    (X : Finset P) (Y : Finset L) :
    6 * ((X ×ˢ Y).filter (fun e => inc e.1 e.2)).card ≤ X.card * (X.card-1) + 12 * Y.card := by
  let neighbors (l : L) := X.filter (fun p => inc p l)
  let pairs (l : L) := (neighbors l).offDiag
  have disjoint : (Y : Set L).PairwiseDisjoint pairs := by
    intro l _ m _ lm
    apply Finset.disjoint_left.mpr
    intro e hl hm
    obtain ⟨pl, ql, pq⟩ := Finset.mem_offDiag.mp hl
    obtain ⟨pm, qm, _⟩ := Finset.mem_offDiag.mp hm
    exact lm (unique e.1 e.2 l m pq (Finset.mem_filter.mp pl).2 (Finset.mem_filter.mp ql).2
      (Finset.mem_filter.mp pm).2 (Finset.mem_filter.mp qm).2)
  have subset : Y.biUnion pairs ⊆ X.offDiag := by
    intro e he
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp he
    exact Finset.offDiag_mono (Finset.filter_subset (fun p => inc p l) X) hl
  have off_count (S : Finset P) : S.offDiag.card = S.card * (S.card-1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have sumPairs : (∑ l ∈ Y, (pairs l).card) ≤ X.card * (X.card-1) := by
    rw [← Finset.card_biUnion disjoint, ← off_count]
    exact Finset.card_le_card subset
  have sumNeighbors : ((X ×ˢ Y).filter (fun e => inc e.1 e.2)).card = ∑ l ∈ Y, (neighbors l).card := by
    simp only [neighbors, Finset.card_filter]
    rw [Finset.sum_product_right]
  calc
    6 * ((X ×ˢ Y).filter (fun e => inc e.1 e.2)).card =
        ∑ l ∈ Y, 6 * (neighbors l).card := by rw [sumNeighbors, Finset.mul_sum]
    _ ≤ ∑ l ∈ Y, ((pairs l).card + 12) := by
      apply Finset.sum_le_sum
      intro l _
      simpa only [pairs, off_count] using degree_bound (neighbors l).card
    _ = (∑ l ∈ Y, (pairs l).card) + 12 * Y.card := by
      rw [Finset.sum_add_distrib]
      simp [Nat.mul_comm]
    _ ≤ X.card * (X.card-1) + 12 * Y.card := Nat.add_le_add_right sumPairs _

private theorem common_line_unique :
    ∀ p q l m : Fin 31, p ≠ q → RectangleReadPairs.incident p l →
      RectangleReadPairs.incident q l → RectangleReadPairs.incident p m →
      RectangleReadPairs.incident q m → l = m :=
  (RectangleReadPairs.orderFiveRowGeometry RectangleReadPairs.incident
    RectangleReadPairs.rowCount RectangleReadPairs.commonLineCount).2.1

private theorem zero_lower (X Y : Finset (Fin 31)) :
    6 * (X.card * Y.card) ≤ X.card * (X.card-1) + 12 * Y.card +
      6 * ((X ×ˢ Y).filter (fun e => ¬ RectangleReadPairs.incident e.1 e.2)).card := by
  have upper := incidence_upper RectangleReadPairs.incident common_line_unique X Y
  have total := Finset.card_filter_add_card_filter_not (s := X ×ˢ Y)
    (fun e => RectangleReadPairs.incident e.1 e.2)
  rw [Finset.card_product] at total
  omega

theorem submatrix_zeros (X Y : Finset (Fin 31)) (hX : X.card = 11) (hY : Y.card = 11) :
    81 ≤ ((X ×ˢ Y).filter (fun e => ¬ RectangleReadPairs.incident e.1 e.2)).card := by
  have lower := zero_lower X Y
  rw [hX, hY] at lower
  omega

theorem submatrix_zeros_eight (X Y : Finset (Fin 31)) (hX : X.card = 8) (hY : Y.card = 8) :
    39 ≤ ((X ×ˢ Y).filter (fun e => ¬ RectangleReadPairs.incident e.1 e.2)).card := by
  have lower := zero_lower X Y
  rw [hX, hY] at lower
  omega

end RectangleJoint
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

#print axioms RectangleJoint.many_high_reads
#print axioms RectangleJoint.closed_enlargement_many_high_reads
