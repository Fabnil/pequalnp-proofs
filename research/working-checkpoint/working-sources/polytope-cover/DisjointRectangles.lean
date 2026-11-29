import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace PEqualNP.ResolutionCover.DisjointRectangles

open scoped BigOperators

/-- Each ground element is absent, in the first set, or in the second set. -/
abbrev Pair (n : Nat) := Fin n → Fin 3

def D (n : Nat) : Finset (Pair n) := Finset.univ

def cross {n : Nat} (a b : Pair n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i = 1 ∧ b i = 2)

def Valid {n : Nat} (R : Finset (Pair n)) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, (cross a b).card ≠ 1

theorem card_D (n : Nat) : (D n).card = 3^n := by
  rw [D,Finset.card_univ,Fintype.card_pi_const,Fintype.card_fin]

private theorem cross_tail {n : Nat} (a b : Pair (n+1))
    (skip : ¬ (a 0 = 1 ∧ b 0 = 2)) :
    (cross a b).card = (cross (Fin.tail a) (Fin.tail b)).card := by
  have eq : cross a b = (cross (Fin.tail a) (Fin.tail b)).map (Fin.succEmb n) := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
    · constructor
      · intro h
        exact (skip (by
          simpa only [cross,Finset.mem_filter,Finset.mem_univ,true_and] using h)).elim
      · intro h
        obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
        exact (Fin.succ_ne_zero j hj).elim
    · change (Fin.succEmb n j) ∈ cross a b ↔
        (Fin.succEmb n j) ∈ (cross (Fin.tail a) (Fin.tail b)).map (Fin.succEmb n)
      rw [Finset.mem_map']
      change j.succ ∈ (Finset.univ.filter (fun i : Fin (n+1) => a i = 1 ∧ b i = 2)) ↔
        j ∈ (Finset.univ.filter (fun i : Fin n => a i.succ = 1 ∧ b i.succ = 2))
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [eq,Finset.card_map]

private theorem cross_extensions {n : Nat} (a : Pair n) :
    (cross (Fin.cons 1 a) (Fin.cons 2 a)).card = 1 := by
  have eq : cross (Fin.cons 1 a) (Fin.cons 2 a) = {0} := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
    · simp [cross]
    · simp only [cross,Finset.mem_filter,Finset.mem_univ,true_and,Fin.cons_succ,
        Finset.mem_singleton]
      exact iff_of_false (fun h => (by decide : (1 : Fin 3) ≠ 2) (h.1.symm.trans h.2))
        (Fin.succ_ne_zero _)
  rw [eq,Finset.card_singleton]

private noncomputable def side {n : Nat} (R : Finset (Pair (n+1))) (c : Fin 3) :
    Finset (Pair (n+1)) := by
  classical
  exact R.filter (fun a => a 0 = c ∨ (a 0 = 0 ∧ Fin.cons c (Fin.tail a) ∉ R))

private theorem mem_side {n : Nat} {R : Finset (Pair (n+1))} {c : Fin 3} {a : Pair (n+1)} :
    a ∈ side R c ↔ a ∈ R ∧ (a 0 = c ∨ (a 0 = 0 ∧ Fin.cons c (Fin.tail a) ∉ R)) := by
  classical
  exact Finset.mem_filter

private theorem tail_inj {n : Nat} (R : Finset (Pair (n+1))) (c : Fin 3) :
    Set.InjOn Fin.tail (↑(side R c) : Set (Pair (n+1))) := by
  intro a ha b hb ht
  have ma := mem_side.mp (show a ∈ side R c from ha)
  have mb := mem_side.mp (show b ∈ side R c from hb)
  have same (h : a 0 = b 0) : a = b := by
    calc
      a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
      _ = Fin.cons (b 0) (Fin.tail b) := by rw [h,ht]
      _ = b := Fin.cons_self_tail b
  rcases ma.2 with ac | ⟨az,absentA⟩ <;> rcases mb.2 with bc | ⟨bz,absentB⟩
  · exact same (ac.trans bc.symm)
  · exfalso
    apply absentB
    rw [← ac,← ht,Fin.cons_self_tail]
    exact ma.1
  · exfalso
    apply absentA
    rw [← bc,ht,Fin.cons_self_tail]
    exact mb.1
  · exact same (az.trans bz.symm)

private theorem tail_valid {n : Nat} {R S : Finset (Pair (n+1))}
    (incl : S ⊆ R) (h : Valid R)
    (skip : ∀ a ∈ S, ∀ b ∈ S, ¬ (a 0 = 1 ∧ b 0 = 2)) :
    Valid (S.image Fin.tail) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  rw [← cross_tail a b (skip a ha b hb)]
  exact h a (incl ha) b (incl hb)

private theorem side_left_valid {n : Nat} {R : Finset (Pair (n+1))} (h : Valid R) :
    Valid ((side R 1).image Fin.tail) := by
  apply tail_valid (fun _ hm => (mem_side.mp hm).1) h
  intro _ _ b hb conflict
  rcases (mem_side.mp hb).2 with one | ⟨zero,_⟩
  · exact (by decide : (1 : Fin 3) ≠ 2) (one.symm.trans conflict.2)
  · exact (by decide : (0 : Fin 3) ≠ 2) (zero.symm.trans conflict.2)

private theorem side_right_valid {n : Nat} {R : Finset (Pair (n+1))} (h : Valid R) :
    Valid ((side R 2).image Fin.tail) := by
  apply tail_valid (fun _ hm => (mem_side.mp hm).1) h
  intro a ha _ _ conflict
  rcases (mem_side.mp ha).2 with two | ⟨zero,_⟩
  · exact (by decide : (2 : Fin 3) ≠ 1) (two.symm.trans conflict.1)
  · exact (by decide : (0 : Fin 3) ≠ 1) (zero.symm.trans conflict.1)

private theorem head_cases : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide

private theorem sides_cover {n : Nat} {R : Finset (Pair (n+1))} (h : Valid R) :
    R ⊆ side R 1 ∪ side R 2 := by
  classical
  intro a ha
  rcases head_cases (a 0) with zero | one | two
  · by_cases left : Fin.cons 1 (Fin.tail a) ∈ R
    · have noRight : Fin.cons 2 (Fin.tail a) ∉ R := by
        intro right
        exact h _ left _ right (cross_extensions (Fin.tail a))
      exact Finset.mem_union_right _ (mem_side.mpr ⟨ha,Or.inr ⟨zero,noRight⟩⟩)
    · exact Finset.mem_union_left _ (mem_side.mpr ⟨ha,Or.inr ⟨zero,left⟩⟩)
  · exact Finset.mem_union_left _ (mem_side.mpr ⟨ha,Or.inl one⟩)
  · exact Finset.mem_union_right _ (mem_side.mpr ⟨ha,Or.inl two⟩)

/-- Kaibel–Weltge, Theorem 1: a family with no cross-intersection of size one has
at most two to the power of the ground-set size many disjoint pairs. -/
theorem card_valid_le {n : Nat} (R : Finset (Pair n)) (h : Valid R) :
    R.card ≤ 2^n := by
  induction n with
  | zero =>
    calc
      R.card ≤ (D 0).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2^0 := by simp [card_D]
  | succ n ih =>
    have left : (side R 1).card ≤ 2^n := by
      have bound := ih _ (side_left_valid h)
      rwa [Finset.card_image_of_injOn (tail_inj R 1)] at bound
    have right : (side R 2).card ≤ 2^n := by
      have bound := ih _ (side_right_valid h)
      rwa [Finset.card_image_of_injOn (tail_inj R 2)] at bound
    calc
      R.card ≤ (side R 1 ∪ side R 2).card := Finset.card_le_card (sides_cover h)
      _ ≤ (side R 1).card + (side R 2).card := Finset.card_union_le _ _
      _ ≤ 2^n + 2^n := Nat.add_le_add left right
      _ = 2^(n+1) := by rw [pow_succ,Nat.mul_succ,Nat.mul_one]

/-- A cover of all disjoint pairs by valid families has size at least `(3/2)^n`,
stated without rounding or division. -/
theorem covering_count {n k : Nat} (R : Fin k → Finset (Pair n))
    (valid : ∀ i, Valid (R i)) (covers : ∀ a : Pair n, ∃ i, a ∈ R i) :
    3^n ≤ k * 2^n := by
  have full : D n ⊆ Finset.univ.biUnion R := by
    intro a _
    obtain ⟨i,hi⟩ := covers a
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  calc
    3^n = (D n).card := (card_D n).symm
    _ ≤ (Finset.univ.biUnion R).card := Finset.card_le_card full
    _ ≤ ∑ i, (R i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, 2^n := Finset.sum_le_sum fun i _ => card_valid_le (R i) (valid i)
    _ = k * 2^n := by simp

private theorem cross_diagonal {n : Nat} (p : Pair n) : (cross p p).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have both : p i = 1 ∧ p i = 2 := by
    simpa only [cross,Finset.mem_filter,Finset.mem_univ,true_and] using hi
  exact (by decide : (1 : Fin 3) ≠ 2) (both.1.symm.trans both.2)

/-- Any nonnegative factorization of the correlation slack pattern has at least `(3/2)^n`
factors. The row and column tests use the left and right subsets of the ternary pairs. -/
theorem cross_slack_factorization_lower {n k : Nat}
    (u : Pair n → Fin k → ℝ) (v : Fin k → Pair n → ℝ)
    (unonneg : ∀ p i, 0 ≤ u p i) (vnonneg : ∀ i p, 0 ≤ v i p)
    (factor : ∀ p q, (∑ i, u p i * v i q) = (((cross p q).card : ℝ) - 1)^2) :
    3^n ≤ k * 2^n := by
  classical
  let R (i : Fin k) : Finset (Pair n) := Finset.univ.filter (fun p => 0 < u p i ∧ 0 < v i p)
  have mem (i : Fin k) (p : Pair n) : p ∈ R i ↔ 0 < u p i ∧ 0 < v i p := by
    simp only [R,Finset.mem_filter,Finset.mem_univ,true_and]
  apply covering_count R
  · intro i p hp q hq one
    have positive : 0 < ∑ j, u p j * v j q :=
      Finset.sum_pos' (fun j _ => mul_nonneg (unonneg p j) (vnonneg j q))
        ⟨i,Finset.mem_univ _,mul_pos ((mem i p).mp hp).1 ((mem i q).mp hq).2⟩
    rw [factor p q,one] at positive
    simp at positive
  · intro p
    have one : (∑ i, u p i * v i p) = 1 := by
      rw [factor p p,cross_diagonal]
      simp [pow_two]
    have nonzero : (∑ i, u p i * v i p) ≠ 0 := one.trans_ne one_ne_zero
    obtain ⟨i,_,hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
    exact ⟨i,(mem i p).mpr
      ⟨lt_of_le_of_ne (unonneg p i) (left_ne_zero_of_mul hnz).symm,
       lt_of_le_of_ne (vnonneg i p) (right_ne_zero_of_mul hnz).symm⟩⟩

end PEqualNP.ResolutionCover.DisjointRectangles
