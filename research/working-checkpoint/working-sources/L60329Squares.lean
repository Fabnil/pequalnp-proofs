import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60329_aux

open scoped BigOperators

def lows {n : Nat} (b : Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun x => b ∉ x

theorem mem_lows {n : Nat} {b : Fin n} {x : Finset (Fin n)} :
    x ∈ lows b ↔ b ∉ x := by
  simp [lows]

def overlap {n : Nat} (w : Finset (Fin n) → Nat) (b : Fin n) : Nat :=
  ∑ x ∈ lows b, min (w x) (w (insert b x))

private def squareBase {n : Nat} (b j : Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun x => b ∉ x ∧ j ∉ x

private theorem mem_squareBase {n : Nat} {b j : Fin n} {x : Finset (Fin n)} :
    x ∈ squareBase b j ↔ b ∉ x ∧ j ∉ x := by
  simp [squareBase]

private theorem squareBase_comm {n : Nat} (b j : Fin n) : squareBase b j = squareBase j b := by
  ext x
  simp only [mem_squareBase, and_comm]

theorem sum_lows_split {n : Nat} {A : Type*} [AddCommMonoid A]
    (b j : Fin n) (different : b ≠ j) (f : Finset (Fin n) → A) :
    ∑ x ∈ lows b, f x = ∑ x ∈ squareBase b j, (f x + f (insert j x)) := by
  have low : (lows b).filter (fun x => j ∉ x) = squareBase b j := by
    ext x
    simp [mem_squareBase, mem_lows]
  have high :
      (∑ x ∈ squareBase b j, f (insert j x)) =
        ∑ x ∈ (lows b).filter (fun x => j ∈ x), f x := by
    refine Finset.sum_bij (fun x _ => insert j x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      have hb := (mem_squareBase.mp hx).1
      exact Finset.mem_filter.mpr ⟨mem_lows.mpr (by simp [different, hb]), by simp⟩
    · intro x hx y hy same
      have hxj := (mem_squareBase.mp hx).2
      have hyj := (mem_squareBase.mp hy).2
      simpa only [Finset.erase_insert hxj, Finset.erase_insert hyj] using
        congrArg (fun z : Finset (Fin n) => z.erase j) same
    · intro y hy
      obtain ⟨hyb, hyj⟩ := Finset.mem_filter.mp hy
      have hb := mem_lows.mp hyb
      refine ⟨y.erase j, mem_squareBase.mpr ⟨?_, by simp⟩, Finset.insert_erase hyj⟩
      exact fun h => hb (Finset.mem_of_mem_erase h)
  rw [Finset.sum_add_distrib, high, ← low]
  simpa using (Finset.sum_filter_add_sum_filter_not (lows b) (fun x => j ∉ x) f).symm

private def squareTerm {n : Nat} (w : Finset (Fin n) → Nat) (b j : Fin n)
    (x : Finset (Fin n)) : Nat :=
  min (w x) (w (insert b x)) + min (w (insert j x)) (w (insert b (insert j x)))

private theorem overlap_as_squares {n : Nat} (w : Finset (Fin n) → Nat) (b j : Fin n)
    (different : b ≠ j) : overlap w b = ∑ x ∈ squareBase b j, squareTerm w b j x :=
  sum_lows_split b j different (fun x => min (w x) (w (insert b x)))

private theorem square_params {n : Nat} (w : Finset (Fin n) → Nat) {b j : Fin n}
    (different : b ≠ j) {K : Nat} (constant : ∀ x ∈ lows b, w x + w (insert b x) = K)
    {x : Finset (Fin n)} (hx : x ∈ squareBase b j) :
    w x ≤ K ∧ w (insert j x) ≤ K ∧
      w (insert b x) = K - w x ∧ w (insert b (insert j x)) = K - w (insert j x) := by
  have hb := (mem_squareBase.mp hx).1
  have before := constant x (mem_lows.mpr hb)
  have after := constant (insert j x) (mem_lows.mpr (by simp [different, hb]))
  omega

private theorem square_term_le {n : Nat} (w : Finset (Fin n) → Nat) {b j : Fin n}
    (different : b ≠ j) {K : Nat} (constant : ∀ x ∈ lows b, w x + w (insert b x) = K)
    {x : Finset (Fin n)} (hx : x ∈ squareBase b j) : squareTerm w b j x ≤ squareTerm w j b x := by
  obtain ⟨hu, hv, ucomp, vcomp⟩ := square_params w different constant hx
  unfold squareTerm
  rw [Finset.insert_comm j b x, ucomp, vcomp]
  exact square_le K (w x) (w (insert j x)) hu hv

private theorem square_term_eq_iff {n : Nat} (w : Finset (Fin n) → Nat) {b j : Fin n}
    (different : b ≠ j) {K : Nat} (constant : ∀ x ∈ lows b, w x + w (insert b x) = K)
    {x : Finset (Fin n)} (hx : x ∈ squareBase b j) :
    squareTerm w b j x = squareTerm w j b x ↔
      (2 * w x ≤ K ∧ K ≤ 2 * w (insert j x)) ∨
        (2 * w (insert j x) ≤ K ∧ K ≤ 2 * w x) := by
  obtain ⟨hu, hv, ucomp, vcomp⟩ := square_params w different constant hx
  unfold squareTerm
  rw [Finset.insert_comm j b x, ucomp, vcomp]
  exact square_eq_iff K (w x) (w (insert j x)) hu hv

theorem overlap_le_of_constant {n : Nat} (w : Finset (Fin n) → Nat) {b j : Fin n}
    (different : b ≠ j) {K : Nat} (constant : ∀ x ∈ lows b, w x + w (insert b x) = K) :
    overlap w b ≤ overlap w j := by
  rw [overlap_as_squares w b j different, overlap_as_squares w j b different.symm,
    squareBase_comm j b]
  exact Finset.sum_le_sum fun _ hx => square_term_le w different constant hx

theorem overlap_eq_iff_of_constant {n : Nat} (w : Finset (Fin n) → Nat) {b j : Fin n}
    (different : b ≠ j) {K : Nat} (constant : ∀ x ∈ lows b, w x + w (insert b x) = K) :
    overlap w j = overlap w b ↔ ∀ x ∈ lows b, j ∉ x →
      (2 * w x ≤ K ∧ K ≤ 2 * w (insert j x)) ∨
        (2 * w (insert j x) ≤ K ∧ K ≤ 2 * w x) := by
  rw [overlap_as_squares w b j different, overlap_as_squares w j b different.symm,
    squareBase_comm j b]
  have pointwise := Finset.sum_eq_sum_iff_of_le
    (fun _ hx => square_term_le w different constant hx)
  constructor
  · intro sums x hb hj
    have hx := mem_squareBase.mpr ⟨mem_lows.mp hb, hj⟩
    exact (square_term_eq_iff w different constant hx).mp (pointwise.mp sums.symm x hx)
  · intro cond
    symm
    apply pointwise.mpr
    intro x hx
    obtain ⟨hb, hj⟩ := mem_squareBase.mp hx
    exact (square_term_eq_iff w different constant hx).mpr (cond x (mem_lows.mpr hb) hj)

end PEqualNP.Outside.L_meta_60329_aux
