import HammingBandMonotoneCompiler
import HammingBandNumericLift
import FastBalancedCoverWord

namespace PEqualNP.ResolutionCover.MinPlus

open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open MonotoneReal (bitValue)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)
open SliceComparator (OnHammingBand HammingBandMonotone bandExtension bandExtension_eq_of_inside
  bandGateBudget monotone_compiles_hamming_band)
open RationalSimulation.OptimalCoverWord (score score_cast)
open scoped BigOperators

/-- A bounded nondecreasing value on a band of Hamming layers can be
computed in min-plus from ordinary Boolean circuits for its thresholds. -/
theorem exists_min_plus_of_bounded_hamming_band {n q d M g : ℕ}
    (room : q+d ≤ n) (F : (Fin n → Bool) → ℕ)
    (G : Fin M → (Fin n → Bool) → Bool) (compiled : ∀ j, Cb (Fin n) g (G j))
    (monotone : ∀ ⦃X Y⦄, OnHammingBand q d X → OnHammingBand q d Y → X ≤ Y → F X ≤ F Y)
    (cap : ∀ X, OnHammingBand q d X → F X ≤ M)
    (correct : ∀ X, OnHammingBand q d X → ∀ j, G j X = true ↔ j.val+1 ≤ F X) :
    ∃ (s : ℕ) (C : Circuit (Fin n) s),
      s ≤ n+3+M*(2*bandGateBudget n d g+1) ∧ C.BoundedConstants 1 ∧
      ∀ X, OnHammingBand q d X → C.eval (fun i => bitValue (X i)) C.output = (F X:ℝ) := by
  let guarded (j : Fin M) := bandExtension q d (G j)
  have fits (j : Fin M) : MonotoneDecides (bandGateBudget n d g)
      (fun X => guarded j X = true) := by
    apply monotone_compiles_hamming_band room (compiled j)
    intro X Y insideX insideY ordered
    cases atX : G j X with
    | false => simp
    | true =>
      have large := (correct X insideX j).mp atX
      have atY := (correct Y insideY j).mpr (large.trans (monotone insideX insideY ordered))
      simp [atY]
  apply exists_min_plus_of_monotone_thresholds (OnHammingBand q d) F guarded fits cap
  intro X inside j
  change bandExtension q d (G j) X = true ↔ _
  rw [bandExtension_eq_of_inside inside]
  exact correct X inside j

private noncomputable def boardScores (B : Finset Triple) (mask : ↥B → Bool) : Finset ℕ := by
  classical
  exact (Finset.univ.filter (fun flags : ↥B → Bool => Satisfies flags (perfectCNF B))).image
    (score mask)

private theorem mem_boardScores {B : Finset Triple} {mask : ↥B → Bool} {k : ℕ} :
    k ∈ boardScores B mask ↔ ∃ flags, Satisfies flags (perfectCNF B) ∧ score mask flags = k := by
  classical
  simp [boardScores]

private theorem boardScores_nonempty {B : Finset Triple}
    (sat : Satisfiable (perfectCNF B)) (mask : ↥B → Bool) : (boardScores B mask).Nonempty := by
  obtain ⟨flags, valid⟩ := sat
  exact ⟨score mask flags, mem_boardScores.mpr ⟨flags, valid, rfl⟩⟩

/-- Minimum number of cost-one rows among the valid covers of a fixed board. -/
noncomputable def binaryBoardMinimum (B : Finset Triple)
    (sat : Satisfiable (perfectCNF B)) (mask : ↥B → Bool) : ℕ :=
  (boardScores B mask).min' (boardScores_nonempty sat mask)

theorem binaryBoardMinimum_spec (B : Finset Triple)
    (sat : Satisfiable (perfectCNF B)) (mask : ↥B → Bool) :
    (∀ flags, Satisfies flags (perfectCNF B) →
      binaryBoardMinimum B sat mask ≤ score mask flags) ∧
    ∃ flags, Satisfies flags (perfectCNF B) ∧ score mask flags = binaryBoardMinimum B sat mask := by
  refine ⟨fun flags fit => ?_, mem_boardScores.mp ?_⟩
  · exact Finset.min'_le _ _ (mem_boardScores.mpr ⟨flags, fit, rfl⟩)
  · exact Finset.min'_mem _ _

theorem binaryBoardMinimum_real_spec (B : Finset Triple)
    (sat : Satisfiable (perfectCNF B)) (mask : ↥B → Bool) :
    (∀ flags, Satisfies flags (perfectCNF B) →
      (binaryBoardMinimum B sat mask:ℝ) ≤ weightedScore (point mask) (point flags)) ∧
    ∃ flags, Satisfies flags (perfectCNF B) ∧
      (binaryBoardMinimum B sat mask:ℝ) = weightedScore (point mask) (point flags) := by
  obtain ⟨lower, flags, fit, value⟩ := binaryBoardMinimum_spec B sat mask
  refine ⟨fun b good => ?_, flags, fit, ?_⟩
  · rw [← score_cast]
    exact_mod_cast lower b good
  · rw [← score_cast, value]

theorem binaryBoardMinimum_threshold_iff (B : Finset Triple)
    (sat : Satisfiable (perfectCNF B)) (mask : ↥B → Bool) (k : ℕ) :
    k+1 ≤ binaryBoardMinimum B sat mask ↔
      ¬ ∃ flags, Satisfies flags (perfectCNF B) ∧
        weightedScore (point mask) (point flags) ≤ (k:ℝ) := by
  obtain ⟨lower, flags, fit, value⟩ := binaryBoardMinimum_real_spec B sat mask
  constructor
  · rintro above ⟨b, valid, cost⟩
    have below : binaryBoardMinimum B sat mask ≤ k := by exact_mod_cast (lower b valid).trans cost
    omega
  · intro no
    by_contra above
    have below : binaryBoardMinimum B sat mask ≤ k := by omega
    exact no ⟨flags, fit, value.symm.le.trans (by exact_mod_cast below)⟩

theorem binaryBoardMinimum_mono (B : Finset Triple)
    (sat : Satisfiable (perfectCNF B)) : Monotone (binaryBoardMinimum B sat) := by
  intro x y ordered
  obtain ⟨_, flags, valid, scoreY⟩ := binaryBoardMinimum_spec B sat y
  rw [← scoreY]
  apply ((binaryBoardMinimum_spec B sat x).1 flags valid).trans
  apply Finset.sum_le_sum
  intro t _
  have bits := ordered t
  cases hx : x t <;> cases hy : y t <;> cases hf : flags t <;> simp_all
  exact (by decide : ¬ ((true : Bool) ≤ false)) bits

theorem binaryBoardMinimum_le_card (B : Finset Triple)
    (sat : Satisfiable (perfectCNF B)) (mask : ↥B → Bool) :
    binaryBoardMinimum B sat mask ≤ Fintype.card ↥B := by
  obtain ⟨_, flags, _, value⟩ := binaryBoardMinimum_spec B sat mask
  rw [← value]
  calc
    _ ≤ ∑ _t : ↥B, (1 : ℕ) := Finset.sum_le_sum fun t _ => by
      cases mask t && flags t <;> simp
    _ = _ := by simp

/-- On a fixed board, ordinary Boolean threshold circuits for the binary
cover objective suffice for exact min-plus optimization on any fixed band. -/
theorem exists_min_plus_for_board_cost_on_band (B : Finset Triple)
    (sat : Satisfiable (perfectCNF B)) {q d g : ℕ} (room : q+d ≤ Fintype.card ↥B)
    (compiled : ∀ j : Fin (Fintype.card ↥B), Cb (Fin (Fintype.card ↥B)) g
      (fun X => decide (j.val+1 ≤ binaryBoardMinimum B sat (fun t => X (Fintype.equivFin ↥B t))))) :
    ∃ (s : ℕ) (C : Circuit ↥B s),
      s ≤ Fintype.card ↥B+3+(Fintype.card ↥B)*(2*bandGateBudget (Fintype.card ↥B) d g+1) ∧
      C.BoundedConstants 1 ∧
      ∀ mask : ↥B → Bool, OnHammingBand q d (fun i => mask ((Fintype.equivFin ↥B).symm i)) →
        C.eval (point mask) C.output = (binaryBoardMinimum B sat mask:ℝ) := by
  let n := Fintype.card ↥B
  let e := Fintype.equivFin ↥B
  let F (X : Fin n → Bool) := binaryBoardMinimum B sat (fun t => X (e t))
  let G (j : Fin n) (X : Fin n → Bool) := decide (j.val+1 ≤ F X)
  have monotoneF : ∀ ⦃X Y : Fin n → Bool⦄, OnHammingBand q d X → OnHammingBand q d Y →
      X ≤ Y → F X ≤ F Y := by
    intro X Y _ _ ordered
    exact binaryBoardMinimum_mono B sat fun t => ordered (e t)
  obtain ⟨s, D, small, unit, evalD⟩ :=
    exists_min_plus_of_bounded_hamming_band room F G compiled monotoneF
      (fun X _ => binaryBoardMinimum_le_card B sat (fun t => X (e t)))
      (fun X _ j => by simp [G])
  let C := D.relabelInputs e.symm
  refine ⟨s, C, small, unit.relabelInputs e.symm, ?_⟩
  intro mask inside
  let X : Fin n → Bool := fun i => mask (e.symm i)
  have inputs (i : Fin n) : point mask (e.symm i) = bitValue (X i) := rfl
  have value : F X = binaryBoardMinimum B sat mask := by simp [F, X]
  change (D.relabelInputs e.symm).eval (point mask) D.output = _
  rw [D.eval_relabelInputs, show (fun i => point mask (e.symm i)) = fun i => bitValue (X i)
      from funext inputs, evalD X inside, value]

end PEqualNP.ResolutionCover.MinPlus
