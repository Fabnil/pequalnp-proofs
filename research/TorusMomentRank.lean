import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

open scoped BigOperators

namespace PEqualNP.TorusApprox

abbrev Cube (n : ℕ) := Fin n → Bool

variable {R : Type*} [AddCommGroup R]

/-- The moment of the coefficient table against the monomial on the selected coordinates. -/
def moment {n : ℕ} (f : Cube n → R) (s : Finset (Fin n)) : R :=
  ∑ x : Cube n, if (∀ i ∈ s, x i = true) then f x else 0

private def face {A : Type*} {n : ℕ} (f : Cube (n+1) → A) (b : Bool) : Cube n → A :=
  fun x => f (Fin.cons b x)

private def liftCoordinates {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n+1)) :=
  s.map (Fin.succEmb n)

private theorem sum_faces {A : Type*} [AddCommMonoid A] {n : ℕ}
    (f : Cube (n+1) → A) :
    (∑ x : Cube (n+1), f x) =
      (∑ x : Cube n, face f false x) + (∑ x : Cube n, face f true x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
    Fintype.sum_prod_type]
  simp [face, add_comm]

private theorem lift_test {n : ℕ} (s : Finset (Fin n)) (b : Bool) (x : Cube n) :
    (∀ i ∈ liftCoordinates s, (Fin.cons b x : Cube (n+1)) i = true) ↔ ∀ j ∈ s, x j = true := by
  constructor
  · intro h j hj
    simpa using h ((Fin.succEmb n) j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
  · intro h i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    simpa using h j hj

private theorem zero_not_lifted {n : ℕ} (s : Finset (Fin n)) :
    (0 : Fin (n+1)) ∉ liftCoordinates s := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero j hj

private theorem moment_lift {n : ℕ} (f : Cube (n+1) → R) (s : Finset (Fin n)) :
    moment f (liftCoordinates s) = moment (face f false) s + moment (face f true) s := by
  unfold moment
  rw [sum_faces]
  simp [face, lift_test]

private theorem moment_lift_with_head {n : ℕ} (f : Cube (n+1) → R)
    (s : Finset (Fin n)) :
    moment f (insert 0 (liftCoordinates s)) = moment (face f true) s := by
  unfold moment
  rw [sum_faces]
  simp [face, lift_test]

private theorem moment_zero_table {n : ℕ} (s : Finset (Fin n)) :
    moment (0 : Cube n → R) s = 0 := by
  simp [moment]

noncomputable def supportCount {n : ℕ} (f : Cube n → R) : ℕ :=
  open Classical in ∑ x : Cube n, if f x = 0 then 0 else 1

private theorem support_faces {n : ℕ} (f : Cube (n+1) → R) :
    supportCount f = supportCount (face f false) + supportCount (face f true) := by
  unfold supportCount
  rw [sum_faces]
  rfl

private theorem support_pos {n : ℕ} (f : Cube n → R) (h : f ≠ 0) :
    1 ≤ supportCount f := by
  classical
  obtain ⟨x, h⟩ : ∃ x, f x ≠ 0 := by
    by_contra! zero
    exact h (funext zero)
  unfold supportCount
  calc
    1 = (if f x = 0 then 0 else 1) := by simp [h]
    _ ≤ _ := Finset.single_le_sum (f := fun y : Cube n => if f y = 0 then 0 else 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

/-- A nonzero table annihilating every monomial below degree k has
at least 2^k nonzero entries. This is valid in any additive group. -/
theorem support_of_vanishing_moments {n k : ℕ} (f : Cube n → R) (nonzero : f ≠ 0)
    (vanishes : ∀ s : Finset (Fin n), s.card < k → moment f s = 0) :
    2 ^ k ≤ supportCount f := by
  classical
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa using support_pos f nonzero
    | succ k =>
      have total := vanishes ∅ (by simp)
      have table_zero : f = 0 := by
        funext x
        have eq : moment f ∅ = ∑ y : Cube 0, f y := by simp [moment]
        have sum : (∑ y : Cube 0, f y) = f x := by
          apply Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
          intro y _ hy
          exact (hy (Subsingleton.elim y x)).elim
        exact (eq.trans sum).symm.trans total
      exact (nonzero table_zero).elim
  | succ n ih =>
    cases k with
    | zero => simpa using support_pos f nonzero
    | succ k =>
      have lifted (s : Finset (Fin n)) (hs : s.card < k+1) :
          moment (face f false) s + moment (face f true) s = 0 := by
        rw [← moment_lift]
        exact vanishes _ (by simpa [liftCoordinates] using hs)
      have nonzero_face : face f false ≠ 0 ∨ face f true ≠ 0 := by
        by_contra! both
        apply nonzero
        funext x
        have hx : f (Fin.cons (x 0) (Fin.tail x)) = f x :=
          congrArg f (Fin.cons_self_tail x)
        cases hb : x 0 with
        | false =>
          rw [← hx, hb]
          exact congrFun both.1 (Fin.tail x)
        | true =>
          rw [← hx, hb]
          exact congrFun both.2 (Fin.tail x)
      rw [support_faces]
      by_cases left : face f false = 0
      · have right : face f true ≠ 0 := nonzero_face.resolve_left (not_not_intro left)
        have right_vanishes (s : Finset (Fin n)) (hs : s.card < k+1) :
            moment (face f true) s = 0 := by
          simpa [left, moment_zero_table] using lifted s hs
        exact (ih _ right right_vanishes).trans (Nat.le_add_left _ _)
      · by_cases right : face f true = 0
        · have left_vanishes (s : Finset (Fin n)) (hs : s.card < k+1) :
              moment (face f false) s = 0 := by
            simpa [right, moment_zero_table] using lifted s hs
          exact (ih _ left left_vanishes).trans (Nat.le_add_right _ _)
        · have right_vanishes (s : Finset (Fin n)) (hs : s.card < k) :
              moment (face f true) s = 0 := by
            rw [← moment_lift_with_head]
            apply vanishes
            rw [Finset.card_insert_of_notMem (zero_not_lifted s)]
            simpa [liftCoordinates] using Nat.succ_lt_succ hs
          have left_vanishes (s : Finset (Fin n)) (hs : s.card < k) :
              moment (face f false) s = 0 := by
            simpa [right_vanishes s hs] using lifted s (Nat.lt_succ_of_lt hs)
          rw [pow_succ, Nat.mul_two]
          exact Nat.add_le_add (ih _ left left_vanishes) (ih _ right right_vanishes)

/-- Integer moment annihilators have at least the same ℓ¹ mass. -/
theorem integer_mass_of_vanishing_moments {n k : ℕ} (f : Cube n → ℤ) (nonzero : f ≠ 0)
    (vanishes : ∀ s : Finset (Fin n), s.card < k → moment f s = 0) :
    2 ^ k ≤ ∑ x : Cube n, (f x).natAbs := by
  classical
  refine (support_of_vanishing_moments f nonzero vanishes).trans ?_
  unfold supportCount
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : f x = 0
  · simp [hx]
  · rw [ite_eq_right hx]
    exact Int.natAbs_pos.mpr hx

end PEqualNP.TorusApprox
