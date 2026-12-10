import Mathlib

namespace PEqualNP.Research.MaxLookaheadCapacity

open scoped BigOperators

/-- A positive collection of odd fibre sizes with an even average must
include a fibre strictly larger than its average. -/
theorem odd_fibre_exceeds_even_average {n average : ℕ} (hn : 0 < n)
    (fibre : Fin n → ℕ) (odd : ∀ i, Odd (fibre i)) (even : Even average)
    (sum : ∑ i, fibre i = n * average) : ∃ i, average < fibre i := by
  by_contra! bound
  have strict (i : Fin n) : fibre i < average := by
    apply lt_of_le_of_ne (bound i)
    intro equality
    exact Nat.not_odd_iff_even.2 even (equality ▸ odd i)
  let i : Fin n := ⟨0, hn⟩
  have h : (∑ i, fibre i) < ∑ _i : Fin n, average :=
    Finset.sum_lt_sum (fun j _ => (strict j).le) ⟨i, Finset.mem_univ i, strict i⟩
  simp [sum] at h

/-- Disjoint strict pivots in the same higher prefix occupy distinct
extensions of that prefix. This is their abstract capacity limit. -/
theorem pivot_runs_fit {blocks perBlock capacity : ℕ} (run : Fin blocks → Fin perBlock → Fin capacity)
    (within : ∀ i, Function.Injective (run i))
    (between : ∀ i j, i ≠ j → ∀ u v, run i u ≠ run j v) : blocks * perBlock ≤ capacity := by
  let output : Fin blocks × Fin perBlock → Fin capacity := fun x => run x.1 x.2
  have inj : Function.Injective output := by
    intro ⟨i, u⟩ ⟨j, v⟩ heq
    by_cases h : i = j
    · subst j
      exact congrArg (fun w => (i, w)) (within i heq)
    · exact (between i j h u v heq).elim
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective output inj

def rangeSize : List Bool → ℕ
  | [] => 1
  | keep :: rest => if keep then 2 * rangeSize rest else rangeSize rest

/-- A binary prefix decoder with a fixed set of retained positions. A
discarded position is predicted from the previously retained prefix. If
it disagrees, subsequent outputs are filled by the disagreeing bit. -/
def orderedDeletion (predict : ℕ → List Bool → Bool) : List Bool → List Bool → ℕ → ℕ
  | [], _, _ => 0
  | keep :: rest, prior, x =>
      let half := 2 ^ rest.length
      if x < half then
        if keep then orderedDeletion predict rest (false :: prior) x
        else if predict rest.length prior then 0 else orderedDeletion predict rest prior x
      else
        if keep then rangeSize rest + orderedDeletion predict rest (true :: prior) (x - half)
        else if predict rest.length prior then orderedDeletion predict rest prior (x - half)
          else rangeSize rest - 1

private theorem rangeSize_pos (mask : List Bool) : 0 < rangeSize mask := by
  induction mask with
  | nil => decide
  | cons keep rest ih => cases keep <;> simp [rangeSize, ih]

theorem orderedDeletion_inRange (predict : ℕ → List Bool → Bool) (mask prior : List Bool) (x : ℕ) :
    orderedDeletion predict mask prior x < rangeSize mask := by
  induction mask generalizing prior x with
  | nil => simp [orderedDeletion, rangeSize]
  | cons keep rest ih =>
    have hpos := rangeSize_pos rest
    by_cases hx : x < 2 ^ rest.length
    · cases keep
      · cases hpr : predict rest.length prior
        · simpa [orderedDeletion, rangeSize, hx, hpr] using ih prior x
        · simpa [orderedDeletion, rangeSize, hx, hpr] using hpos
      · have hr := ih (false :: prior) x
        simp [orderedDeletion, rangeSize, hx]
        omega
    · cases keep
      · cases hpr : predict rest.length prior
        · simp [orderedDeletion, rangeSize, hx, hpr]
          omega
        · simpa [orderedDeletion, rangeSize, hx, hpr] using ih prior (x - 2 ^ rest.length)
      · have hr := ih (true :: prior) (x - 2 ^ rest.length)
        simp [orderedDeletion, rangeSize, hx]
        omega

theorem orderedDeletion_monotone (predict : ℕ → List Bool → Bool) (mask prior : List Bool) :
    Monotone (orderedDeletion predict mask prior) := by
  induction mask generalizing prior with
  | nil => intro x y _; simp [orderedDeletion]
  | cons keep rest ih =>
    intro x y hxy
    by_cases hy : y < 2 ^ rest.length
    · have hx : x < 2 ^ rest.length := lt_of_le_of_lt hxy hy
      cases keep
      · cases hpr : predict rest.length prior
        · simpa [orderedDeletion, hx, hy, hpr] using ih prior hxy
        · simp [orderedDeletion, hx, hy, hpr]
      · simpa [orderedDeletion, hx, hy] using ih (false :: prior) hxy
    · by_cases hx : x < 2 ^ rest.length
      · cases keep
        · cases hpr : predict rest.length prior
          · have hr := orderedDeletion_inRange predict rest prior x
            simp [orderedDeletion, hx, hy, hpr]
            omega
          · simp [orderedDeletion, hx, hy, hpr]
        · have hr := orderedDeletion_inRange predict rest (false :: prior) x
          simp [orderedDeletion, hx, hy]
          omega
      · have htail : x - 2 ^ rest.length ≤ y - 2 ^ rest.length := Nat.sub_le_sub_right hxy _
        cases keep
        · cases hpr : predict rest.length prior
          · simp [orderedDeletion, hx, hy, hpr]
          · simpa [orderedDeletion, hx, hy, hpr] using ih prior htail
        · simpa [orderedDeletion, hx, hy] using ih (true :: prior) htail

#print axioms odd_fibre_exceeds_even_average
#print axioms pivot_runs_fit
#print axioms orderedDeletion_inRange
#print axioms orderedDeletion_monotone

end PEqualNP.Research.MaxLookaheadCapacity
