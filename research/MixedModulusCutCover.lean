import Mathlib

open scoped BigOperators

namespace MixedModulusCutCover

variable {Coordinate Observation Symbol : Type*} [Fintype Coordinate]
  [Fintype Observation] [DecidableEq Observation] [Fintype Symbol] [DecidableEq Symbol]

noncomputable def fibreSum (sig : Coordinate → Observation → Symbol)
    (x : Coordinate → ℤ) (profile : Observation → Symbol) : ℤ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => sig i = profile), x i

theorem linearForm_eq_sum_signature (sig : Coordinate → Observation → Symbol)
    (weight : Observation → Symbol → ℤ) (x : Coordinate → ℤ) (j : Observation) :
    (∑ i, weight j (sig i j) * x i) =
      ∑ profile, weight j (profile j) * fibreSum sig x profile := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ sig (fun i => weight j (sig i j) * x i)]
  apply Finset.sum_congr rfl
  intro profile _
  rw [fibreSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem equal_observations_of_equal_fibreSums
    (sig : Coordinate → Observation → Symbol) (weight : Observation → Symbol → ℤ)
    {x x' : Coordinate → ℤ}
    (h : ∀ profile, fibreSum sig x profile = fibreSum sig x' profile) :
    (fun j => ∑ i, weight j (sig i j) * x i) =
      fun j => ∑ i, weight j (sig i j) * x' i := by
  funext j
  rw [linearForm_eq_sum_signature sig weight x j, linearForm_eq_sum_signature sig weight x' j]
  exact Finset.sum_congr rfl fun profile _ => by rw [h profile]

theorem card_profiles (Observation Symbol : Type*) [Fintype Observation] [DecidableEq Observation]
    [Fintype Symbol] :
    Fintype.card (Observation → Symbol) = Fintype.card Symbol ^ Fintype.card Observation := by
  classical
  exact Fintype.card_fun

theorem card_le_sum_nonzero_covers
    {Point Index : Type*} [DecidableEq Point]
    {Value : Index → Type*} [∀ j, Zero (Value j)]
    [∀ j, DecidableEq (Value j)] (pieces : Finset Index) (target : Finset Point)
    (f : (j : Index) → Point → Value j)
    (covered : ∀ x ∈ target, ∃ j ∈ pieces, f j x ≠ 0) :
    target.card ≤ ∑ j ∈ pieces, (target.filter (fun x => f j x ≠ 0)).card := by
  classical
  have subset : target ⊆ pieces.biUnion (fun j => target.filter (fun x => f j x ≠ 0)) := by
    intro x hx
    obtain ⟨j, hj, h⟩ := covered x hx
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hx, h⟩⟩
  exact (Finset.card_le_card subset).trans Finset.card_biUnion_le

def modSixExample (a : Fin 2) (b : Fin 3) : Bool :=
  decide (a = (if b = 0 then 1 else 0))

theorem modSixExample_surjective_first :
    ∀ (a : Fin 2) (answer : Bool), ∃ b : Fin 3, modSixExample a b = answer := by
  decide

theorem modSixExample_surjective_second :
    ∀ (b : Fin 3) (answer : Bool), ∃ a : Fin 2, modSixExample a b = answer := by
  decide

theorem modSixExample_no_one_coordinate_support (answer : Bool)
    {Value₁ Value₂ : Type*} [Zero Value₁] [Zero Value₂]
    (u : Fin 2 → Value₁) (v : Fin 3 → Value₂)
    (h : ∀ a b, modSixExample a b = answer → u a = 0 ∧ v b = 0) :
    (∀ a, u a = 0) ∧ (∀ b, v b = 0) := by
  refine ⟨?_, ?_⟩
  · intro a
    obtain ⟨b, hb⟩ := modSixExample_surjective_first a answer
    exact (h a b hb).1
  · intro b
    obtain ⟨a, ha⟩ := modSixExample_surjective_second b answer
    exact (h a b ha).2

end MixedModulusCutCover

#print axioms MixedModulusCutCover.linearForm_eq_sum_signature
#print axioms MixedModulusCutCover.equal_observations_of_equal_fibreSums
#print axioms MixedModulusCutCover.card_profiles
#print axioms MixedModulusCutCover.card_le_sum_nonzero_covers
#print axioms MixedModulusCutCover.modSixExample_surjective_first
#print axioms MixedModulusCutCover.modSixExample_surjective_second
#print axioms MixedModulusCutCover.modSixExample_no_one_coordinate_support
