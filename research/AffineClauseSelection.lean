import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.AffineClauseSelection

variable {B G : Type*} [DecidableEq G]

def branchesUsing (live : Finset B) (active : B → Finset G) (gate : G) : Finset B :=
  live.filter fun branch => gate ∈ active branch

def branchesRemaining (live : Finset B) (active : B → Finset G) (gate : G) : Finset B :=
  live.filter fun branch => gate ∉ active branch

/-- Rescaling the tail's affected mass cancels the tail probability. The two
changes to the budget also cancel exactly. -/
theorem queue_weighted_potential_eq (affected other kept budget α p : ℝ) (hne : p ≠ 1) :
    (1-p) * (affected/(1-p) + other + budget - α*p) +
      p * (kept + budget + α*(1-p)) = affected + other + budget - p*(other-kept) := by
  have denom : 1 - p ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [denom]
  ring

/-- Given an upper bound on the surviving mass on heads, one of the two allowed
outcomes has potential at most the pre-step potential. -/
theorem queue_step_potential (affected other kept budget α p : ℝ) (lower : 0 < p) (upper : p < 1)
    (headBound : kept ≤ other) :
    let prior := affected + other + budget
    let tail := affected/(1-p) + other + budget - α*p
    let head := kept + budget + α*(1-p)
    (1-p) * tail + p * head ≤ prior ∧ (tail ≤ prior ∨ head ≤ prior) := by
  intro prior tail head
  have average : (1-p) * tail + p * head ≤ prior := by
    change (1-p) * (affected/(1-p) + other + budget - α*p) +
      p * (kept + budget + α*(1-p)) ≤ affected + other + budget
    rw [queue_weighted_potential_eq _ _ _ _ _ _ (ne_of_lt upper)]
    exact sub_le_self _ (mul_nonneg lower.le (sub_nonneg.mpr headBound))
  refine ⟨average, ?_⟩
  by_contra! no
  have strict : prior < (1-p) * tail + p * head := calc
    prior = (1-p) * prior + p * prior := by ring
    _ < (1-p) * tail + p * head := add_lt_add
      (mul_lt_mul_of_pos_left no.1 (sub_pos.mpr upper)) (mul_lt_mul_of_pos_left no.2 lower)
  exact (not_lt_of_ge average) strict

/-- The queue update on an actual finite family. On tails the affected weights
are rescaled. On heads all affected branches are removed, and other branches
can be removed or have their weights reduced. -/
theorem finite_queue_step_potential (live headLive : Finset B) (active : B → Finset G) (gate : G)
    (weight headWeight : B → ℝ) (budget α p : ℝ) (lower : 0 < p) (upper : p < 1)
    (survives : headLive ⊆ branchesRemaining live active gate)
    (weightNonneg : ∀ branch ∈ live, 0 ≤ weight branch)
    (headBound : ∀ branch ∈ headLive, headWeight branch ≤ weight branch) :
    let prior := (∑ branch ∈ live, weight branch) + budget
    let tail := (∑ branch ∈ live,
      if gate ∈ active branch then weight branch/(1-p) else weight branch) + budget - α*p
    let head := (∑ branch ∈ headLive, headWeight branch) + budget + α*(1-p)
    (1-p) * tail + p * head ≤ prior ∧ (tail ≤ prior ∨ head ≤ prior) := by
  let affected := ∑ branch ∈ branchesUsing live active gate, weight branch
  let other := ∑ branch ∈ branchesRemaining live active gate, weight branch
  have total : affected + other = ∑ branch ∈ live, weight branch :=
    Finset.sum_filter_add_sum_filter_not live (fun branch => gate ∈ active branch) weight
  have onTail : (∑ branch ∈ live,
      if gate ∈ active branch then weight branch/(1-p) else weight branch) = affected/(1-p) + other := by
    rw [Finset.sum_ite, ← Finset.sum_div]
    rfl
  have onHead : (∑ branch ∈ headLive, headWeight branch) ≤ other := by
    refine (Finset.sum_le_sum headBound).trans (Finset.sum_le_sum_of_subset_of_nonneg survives ?_)
    intro branch retained _
    exact weightNonneg branch (Finset.mem_filter.mp retained).1
  simpa only [total, onTail] using queue_step_potential affected other _ budget α p lower upper onHead

end PEqualNP.ResolutionCover.SliceComparator.AffineClauseSelection
