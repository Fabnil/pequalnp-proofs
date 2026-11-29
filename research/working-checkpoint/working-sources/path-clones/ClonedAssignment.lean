import ClonedDiagrams
import MagnitudeBoundedAssignment
import PowerPaths

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly eval baseline)
open Assignment (Input Approximates score)

variable {s : ℕ}

theorem binary_assignment_deficit_le (n : ℕ) (C : Circuit (Input n 1) s)
    (maxOnly : MaxOnly C) (ε : ℝ)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε) (x : Input n 1 → Bool) :
    (deficitDiagram C maxOnly).eval x ≤ (n : ℝ)+2*ε := by
  let w : Input n 1 → ℝ := MonotoneReal.binary (fun i => !(x i))
  have binary (i : Input n 1) : w i = 0 ∨ w i = 1 := by
    cases h : x i <;> simp [w, MonotoneReal.binary, MonotoneReal.bitValue, h]
  have nonnegative (i : Input n 1) : 0 ≤ w i := by
    rcases binary i with zero | one
    · simp [zero]
    · simp [one]
  let id : Fin 1 → Equiv.Perm (Fin n) := fun _ => Equiv.refl _
  have scoreNonneg : 0 ≤ score w id := by
    unfold score
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nonnegative _
  have lower : score w id ≤ eval C w C.output + ε := (approx w binary).1 id
  have baselineUpper : baseline C C.output ≤ (n : ℝ)+ε := by
    simpa only [Nat.cast_one, one_mul] using
      (LevelCircuits.assignment_baseline_bounds n 1 C ε approx).2
  have complementary : MonotoneReal.binary x = fun i => 1-w i := by
    funext i
    cases h : x i <;> norm_num [w, MonotoneReal.binary, MonotoneReal.bitValue, h]
  have exactValue : (deficitDiagram C maxOnly).eval x = baseline C C.output - eval C w C.output := by
    rw [eval_deficitDiagram C maxOnly x, complementary]
    exact AffineMonotone.eval_deficit C maxOnly w C.output
  rw [exactValue]
  linarith only [baselineUpper, lower, scoreNonneg]

/-- The actual distinct path products give an exact bounded-coefficient
diagram for binary assignment. Its counted-gate total is their sum. -/
theorem binary_assignment_path_clone_normalization (n : ℕ) (npos : 0 < n)
    (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ) (accuracy : ε ≤ (n : ℝ)/8)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε) :
    ∃ (k : ℕ) (clones : Finset (Fin k)) (K : Diagram (Input n 1) clones),
      clones.card = ∑ h : ↥C.deficit.nonlinearGates, ((deficitDiagram C maxOnly).pathProducts h).card ∧
      K.WeightsBounded (2*(n : ℝ)) ∧ ∀ x, K.eval x = (deficitDiagram C maxOnly).eval x := by
  let D := deficitDiagram C maxOnly
  have ordered : D.PriorOrdered := deficitDiagram_prior_zero_of_not_lt C maxOnly
  have cutoff : 0 ≤ 2*(n : ℝ) := by positivity
  have sizePositive : 0 < (n : ℝ) := by exact_mod_cast npos
  have sizeAtLeastOne : 1 ≤ (n : ℝ) := by exact_mod_cast npos
  have capAtLeastOne : 1 ≤ 2*(n : ℝ) := by linarith only [sizeAtLeastOne]
  refine ⟨cloneCount D.pathProducts, cloneGates D.pathProducts,
    D.cloneAndCap (2*(n : ℝ)) cutoff, ?_, ?_, ?_⟩
  · exact cloneGates_card D.pathProducts
  · simpa only [max_eq_left capAtLeastOne] using D.cloneAndCap_bounded (2*(n : ℝ)) cutoff
  · intro x
    apply D.eval_cloneAndCap_eq_of_lt ordered (2*(n : ℝ)) cutoff x
    have bound := binary_assignment_deficit_le n C maxOnly ε approx x
    change D.eval x ≤ _ at bound
    linarith only [bound, sizePositive, accuracy]

/-- A common power palette yields a bounded diagram of polynomial size
in the counted gates and exponent bound, uniformly over the base. -/
theorem binary_assignment_power_path_normalization (n : ℕ) (npos : 0 < n)
    (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ) (accuracy : ε ≤ (n : ℝ)/8)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (M : ℝ) (b : ℕ) (positive : 0 < M)
    (weights : (deficitDiagram C maxOnly).PowerDependencies M b) :
    let a := C.deficit.nonlinearGates.card
    ∃ (k : ℕ) (clones : Finset (Fin k)) (K : Diagram (Input n 1) clones),
      clones.card ≤ a*(2*a*b+1) ∧
      K.WeightsBounded (2*(n : ℝ)) ∧ ∀ x, K.eval x = (deficitDiagram C maxOnly).eval x := by
  dsimp only
  obtain ⟨k, clones, K, count, coeff, exactValue⟩ :=
    binary_assignment_path_clone_normalization n npos C maxOnly ε accuracy approx
  refine ⟨k, clones, K, ?_, coeff, exactValue⟩
  rw [count]
  exact (deficitDiagram C maxOnly).sum_pathProducts_card_le M b positive weights

end PEqualNP.ResolutionCover.PathScale
