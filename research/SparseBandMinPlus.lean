import SparseBandMonotoneCompiler
import HammingBandBoundedOptimization

namespace PEqualNP.ResolutionCover.MinPlus

open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.ProofComplexity (Satisfiable)
open MonotoneReal (bitValue)
open PerfectCover (Triple perfectCNF)
open Polytope (point)
open SliceComparator (OnHammingBand HammingBandMonotone hammingWeight
  sparseBandBudget monotone_decides_sparse_band)
open RationalSimulation.OptimalCoverWord (score)
open scoped BigOperators

/-- Exact min-plus evaluation on a sparse Hamming band from ordinary
Boolean circuits for the thresholds of a bounded nondecreasing value. -/
theorem exists_min_plus_of_bounded_sparse_band {n q d M g : ℕ}
    (F : (Fin n → Bool) → ℕ) (G : Fin M → (Fin n → Bool) → Bool)
    (compiled : ∀ j, Cb (Fin n) g (G j))
    (monotone : ∀ ⦃X Y⦄, OnHammingBand q d X → OnHammingBand q d Y → X ≤ Y → F X ≤ F Y)
    (cap : ∀ X, OnHammingBand q d X → F X ≤ M)
    (correct : ∀ X, OnHammingBand q d X → ∀ j, G j X = true ↔ j.val+1 ≤ F X) :
    ∃ (s : ℕ) (C : Circuit (Fin n) s),
      s ≤ n+3+M*(2*sparseBandBudget n (q+d) g+1) ∧ C.BoundedConstants 1 ∧
      ∀ X, OnHammingBand q d X → C.eval (fun i => bitValue (X i)) C.output = (F X : ℝ) := by
  classical
  have thresholdMono (j : Fin M) : HammingBandMonotone q d (G j) := by
    intro X Y insideX insideY ordered
    apply Bool.le_iff_imp.mpr
    intro atX
    have large := (correct X insideX j).mp atX
    exact (correct Y insideY j).mpr (large.trans (monotone insideX insideY ordered))
  have lifted (j : Fin M) : ∃ P : (Fin n → Bool) → Prop,
      MonotoneDecides (sparseBandBudget n (q+d) g) P ∧
      ∀ X, OnHammingBand q d X → (P X ↔ G j X = true) :=
    monotone_decides_sparse_band (compiled j) (thresholdMono j)
  choose P fits agrees using lifted
  let guarded (j : Fin M) (X : Fin n → Bool) : Bool := decide (P j X)
  apply exists_min_plus_of_monotone_thresholds (OnHammingBand q d) F guarded
    (fun j => by simpa only [guarded,decide_eq_true_eq] using fits j) cap
  intro X inside j
  simp only [guarded,decide_eq_true_eq]
  exact (agrees j X inside).trans (correct X inside j)

/-- Each cost-one row contributes at most one to the minimum cover cost. -/
theorem binaryBoardMinimum_le_weight (B : Finset Triple)
    (sat : Satisfiable (perfectCNF B)) (X : Fin (Fintype.card ↥B) → Bool) :
    binaryBoardMinimum B sat (fun t => X (Fintype.equivFin ↥B t)) ≤ hammingWeight X := by
  let e := Fintype.equivFin ↥B
  obtain ⟨_, flags, _, value⟩ := binaryBoardMinimum_spec B sat (fun t => X (e t))
  change binaryBoardMinimum B sat (fun t => X (e t)) ≤ hammingWeight X
  rw [← value]
  calc
    score (fun t => X (e t)) flags ≤ ∑ t : ↥B, (if X (e t) then 1 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro t _
      cases h : X (e t) with
      | false => simp [h]
      | true => cases flags t <;> simp [h]
    _ = ∑ i, (if X i then 1 else 0 : ℕ) := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ _i ∈ Finset.univ.filter (fun i => X i = true), (1 : ℕ) := by
      rw [Finset.sum_filter]
    _ = hammingWeight X := by simp [hammingWeight]

/-- A sparse binary 3DM cost band needs only q+d Boolean thresholds,
independently of the number of rows in the board. -/
theorem exists_min_plus_for_board_cost_on_sparse_band (B : Finset Triple)
    (sat : Satisfiable (perfectCNF B)) {q d g : ℕ}
    (compiled : ∀ j : Fin (q+d), Cb (Fin (Fintype.card ↥B)) g
      (fun X => decide (j.val+1 ≤ binaryBoardMinimum B sat (fun t => X (Fintype.equivFin ↥B t))))) :
    ∃ (s : ℕ) (C : Circuit ↥B s),
      s ≤ Fintype.card ↥B+3+(q+d)*(2*sparseBandBudget (Fintype.card ↥B) (q+d) g+1) ∧
      C.BoundedConstants 1 ∧
      ∀ mask : ↥B → Bool, OnHammingBand q d (fun i => mask ((Fintype.equivFin ↥B).symm i)) →
        C.eval (point mask) C.output = (binaryBoardMinimum B sat mask : ℝ) := by
  let n := Fintype.card ↥B
  let e := Fintype.equivFin ↥B
  let F (X : Fin n → Bool) := binaryBoardMinimum B sat (fun t => X (e t))
  let G (j : Fin (q+d)) (X : Fin n → Bool) := decide (j.val+1 ≤ F X)
  obtain ⟨s, D, small, unit, evalD⟩ :=
    exists_min_plus_of_bounded_sparse_band (q := q) (d := d) F G compiled
      (fun X Y _ _ ordered => binaryBoardMinimum_mono B sat (fun t => ordered (e t)))
      (fun X inside => (binaryBoardMinimum_le_weight B sat X).trans inside.2)
      (fun X _ j => by simp [G])
  refine ⟨s, D.relabelInputs e.symm, small, unit.relabelInputs e.symm, ?_⟩
  intro mask inside
  let X : Fin n → Bool := fun i => mask (e.symm i)
  have value : F X = binaryBoardMinimum B sat mask := by simp [F,X]
  change (D.relabelInputs e.symm).eval (point mask) D.output = _
  rw [D.eval_relabelInputs, show (fun i => point mask (e.symm i)) = fun i => bitValue (X i) from
    rfl, evalD X inside, value]

end PEqualNP.ResolutionCover.MinPlus
