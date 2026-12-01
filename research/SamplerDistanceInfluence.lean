import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.SamplerDistanceInfluence

variable {Seed Direction Port : Type} [Fintype Seed] [Fintype Direction] [Fintype Port]

abbrev Word (Port : Type) := Port → Bool

def diff (a b : Bool) : ℕ := if a = b then 0 else 1

def distance (a b : Word Port) : ℕ := ∑ i, diff (a i) (b i)

/-- All counts are unnormalized and include one directed edge per seed and direction. -/
def changes (step : Direction → Seed → Seed) (f : Seed → Bool) : ℕ :=
  ∑ x, ∑ j, diff (f x) (f (step j x))

noncomputable def validDeparture (valid : Word Port → Bool) (a b : Word Port) : ℕ := by
  classical
  exact if valid a = true ∧ a ≠ b then 1 else 0

noncomputable def departures (step : Direction → Seed → Seed) (sample : Seed → Word Port)
    (valid : Word Port → Bool) : ℕ :=
  ∑ x, ∑ j, validDeparture valid (sample x) (sample (step j x))

private theorem distance_mul_validDeparture_le {δ : ℕ} {valid : Word Port → Bool}
    (separated : ∀ a b, valid a = true → valid b = true → a ≠ b → δ ≤ distance a b)
    (a b : Word Port) :
    δ * validDeparture valid a b ≤ distance a b + δ * diff (valid a) (valid b) := by
  classical
  by_cases departure : valid a = true ∧ a ≠ b
  · rw [validDeparture, ite_eq_left departure, Nat.mul_one]
    cases finish : valid b
    · simp [diff, departure.1]
    · simpa [diff, departure.1, finish] using separated a b departure.1 finish departure.2
  · simp [validDeparture, departure]

/-- Leaving a valid fiber either changes a codeword by at least its distance
or changes the validity bit. This applies to arbitrary transition systems. -/
theorem distance_mul_departures_le (step : Direction → Seed → Seed)
    (sample : Seed → Word Port) (valid : Word Port → Bool) {δ : ℕ}
    (separated : ∀ a b, valid a = true → valid b = true → a ≠ b → δ ≤ distance a b) :
    δ * departures step sample valid ≤
      (∑ i, changes step (fun x => sample x i)) + δ * changes step (valid ∘ sample) := by
  have distances :
      (∑ x, ∑ j, distance (sample x) (sample (step j x))) =
        ∑ i, changes step (fun x => sample x i) := by
    unfold distance changes
    calc
      _ = ∑ x, ∑ i, ∑ j, diff (sample x i) (sample (step j x) i) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  calc
    δ * departures step sample valid =
        ∑ x, ∑ j, δ * validDeparture valid (sample x) (sample (step j x)) := by
          simp [departures, Finset.mul_sum]
    _ ≤ ∑ x, ∑ j, (distance (sample x) (sample (step j x)) +
        δ * diff (valid (sample x)) (valid (sample (step j x)))) := by
          exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ =>
            distance_mul_validDeparture_le separated (sample x) (sample (step j x))
    _ = _ := by
      simp only [Finset.sum_add_distrib, distances, changes, Function.comp_apply, Finset.mul_sum]

end PEqualNP.ResolutionCover.SliceComparator.SamplerDistanceInfluence
