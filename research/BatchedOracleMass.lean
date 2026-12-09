import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow

namespace PEqualNP.Research.BatchedOracleMass

open scoped BigOperators

variable {X I W : Type} [DecidableEq X]

def mass (w : X → ℝ) (domain : Finset X) : ℝ :=
  ∑ x ∈ domain, w x

noncomputable def restrict (domain : Finset X) (test : I × W → Finset X)
    (bindings : Finset (I × W)) : Finset X := by
  classical
  exact domain.filter fun x => ∀ b ∈ bindings, x ∈ test b

private theorem restrict_empty (domain : Finset X) (test : I × W → Finset X) :
    restrict domain test ∅ = domain := by
  classical
  ext x
  simp [restrict]

variable [DecidableEq I] [DecidableEq W]

private theorem restrict_insert (domain : Finset X) (test : I × W → Finset X)
    (bindings : Finset (I × W)) (b : I × W) :
    restrict domain test (insert b bindings) =
      restrict domain test bindings ∩ test b := by
  classical
  ext x
  simp only [restrict, Finset.mem_filter, Finset.mem_insert, Finset.mem_inter]
  constructor
  · rintro ⟨inside, accepted⟩
    exact ⟨⟨inside, fun i hi => accepted i (Or.inr hi)⟩, accepted b (Or.inl rfl)⟩
  · rintro ⟨⟨inside, accepted⟩, boundary⟩
    exact ⟨inside, fun i hi => hi.elim (fun eq => eq ▸ boundary) (accepted i)⟩

variable [Fintype I] [Fintype W]

/-- One batch of tests admits a common positive-witness domain. Adding any
witness of an unanswered query to that domain costs a factor of at least scale. -/
theorem exists_weighted_batch (w : X → ℝ) (nonnegative : ∀ x, 0 ≤ w x)
    (domain : Finset X) (test : I × W → Finset X) (scale : ℝ) (weight : 1 ≤ scale) :
    ∃ bindings : Finset (I × W),
      (bindings.image Prod.fst).card = bindings.card ∧
      mass w domain ≤ scale ^ Fintype.card I * mass w (restrict domain test bindings) ∧
      ∀ i ∉ bindings.image Prod.fst, ∀ z : W,
        scale * mass w (restrict domain test bindings ∩ test (i, z)) ≤
          mass w (restrict domain test bindings) := by
  classical
  let legal : Finset (Finset (I × W)) :=
    (Finset.univ : Finset (I × W)).powerset.filter fun s => (s.image Prod.fst).card = s.card
  let score (s : Finset (I × W)) := scale ^ s.card * mass w (restrict domain test s)
  have empty : (∅ : Finset (I × W)) ∈ legal := by simp [legal]
  obtain ⟨bindings, inside, best⟩ := Finset.exists_max_image legal score ⟨∅, empty⟩
  have unique : (bindings.image Prod.fst).card = bindings.card :=
    (Finset.mem_filter.mp inside).2
  have positive : 0 < scale := lt_of_lt_of_le zero_lt_one weight
  have limited : bindings.card ≤ Fintype.card I := by
    rw [← unique]
    exact Finset.card_le_univ _
  have nonneg : 0 ≤ mass w (restrict domain test bindings) :=
    Finset.sum_nonneg fun x _ => nonnegative x
  refine ⟨bindings, unique, ?_, ?_⟩
  · calc
      mass w domain ≤ score bindings := by
        simpa [score, restrict_empty] using best ∅ empty
      _ ≤ scale ^ Fintype.card I * mass w (restrict domain test bindings) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ weight limited) nonneg
  · intro i notAsked z
    have fresh : (i, z) ∉ bindings := fun mem =>
      notAsked (Finset.mem_image_of_mem Prod.fst mem)
    have canAdd : insert (i, z) bindings ∈ legal := by
      simp [legal, Finset.image_insert, notAsked, fresh, unique]
    have compare := best (insert (i, z) bindings) canAdd
    change scale ^ (insert (i, z) bindings).card * _ ≤ scale ^ bindings.card * _ at compare
    rw [Finset.card_insert_of_notMem fresh, restrict_insert, pow_succ, mul_assoc] at compare
    exact le_of_mul_le_mul_left compare (pow_pos positive _)

noncomputable def productMass {A B : Type} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (event : A × B → Prop) : ℝ := by
  classical
  exact ∑ x : A × B, if event x then u x.1 * v x.2 else 0

/-- Replacing a coordinate by a fixed value costs its probability. -/
theorem erase_mass_eq {A B : Type} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (normalized : ∑ y, v y = 1)
    (event : A × B → Prop) (zero : B) :
    v zero * productMass u v (fun x => event (x.1, zero)) =
      productMass u v (fun x => event x ∧ x.2 = zero) := by
  classical
  simp only [productMass, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have all :
      (∑ y : B, if event (x, zero) then u x * v y else 0) =
        if event (x, zero) then u x else 0 := by
    by_cases h : event (x, zero)
    · simp only [h, ite_true]
      rw [← Finset.mul_sum, normalized, mul_one]
    · simp [h]
  have one :
      (∑ y : B, if event (x, y) ∧ y = zero then u x * v y else 0) =
        if event (x, zero) then u x * v zero else 0 := by
    calc
      _ = ∑ y : B, if y = zero then (if event (x, zero) then u x * v zero else 0) else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases equal : y = zero
        · subst y
          simp
        · simp [equal]
      _ = _ := by simp
  rw [all, one]
  by_cases h : event (x, zero) <;> simp [h, mul_comm]

theorem erase_mass_le {A B : Type} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (normalized : ∑ y, v y = 1)
    (u_nonneg : ∀ x, 0 ≤ u x) (v_nonneg : ∀ y, 0 ≤ v y)
    (event : A × B → Prop) (zero : B) :
    v zero * productMass u v (fun x => event (x.1, zero)) ≤
      productMass u v event := by
  classical
  rw [erase_mass_eq u v normalized event zero]
  unfold productMass
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : event x
  · by_cases hz : x.2 = zero <;> simp [h, hz, mul_nonneg (u_nonneg _) (v_nonneg _)]
  · simp [h]

end PEqualNP.Research.BatchedOracleMass
