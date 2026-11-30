import ThresholdCNF
import PerfectCoverTropicalOptimization

namespace PEqualNP.ResolutionCover.RationalSimulation.ThresholdCNF

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple perfectCNF)
open Polytope (point selectedCoordinates weightedScore)
open BinaryWeights (ApproximatesOneTwo)
open scoped BigOperators

theorem boardScore_le (B : Finset Triple) (x y : ↥B → Bool) :
    boardScore B x y ≤ Fintype.card ↥B + Fintype.card ↥B := by
  have bitSum (f : Port B → Bool) : ∑ i, (f i).toNat ≤ Fintype.card ↥B := calc
    ∑ i, (f i).toNat ≤ ∑ _ : Port B, 1 := by
      apply Finset.sum_le_sum
      intro i _
      cases f i <;> decide
    _ = _ := by simp
  exact Nat.add_le_add (bitSum _) (bitSum _)

theorem boardScore_cast (B : Finset Triple) (x y : ↥B → Bool) :
    (boardScore B x y:ℝ) = weightedScore (fun t => if x t then 2 else 1) (point y) := by
  unfold boardScore score weightedScore
  simp only [Nat.cast_add, Nat.cast_sum, Function.comp_apply]
  have left := (port (B:=B)).symm.sum_comp (fun t => ((y t).toNat:ℝ))
  have right := (port (B:=B)).symm.sum_comp (fun t => ((y t && x t).toNat:ℝ))
  rw [left, right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> norm_num [hx, hy, point, Bool.toNat]

/-- A cover has one chosen row per label in the first shore. -/
theorem boardCoverScore_le (B : Finset Triple) (x y : ↥B → Bool)
    (cover : Satisfies y (perfectCNF B)) :
    boardScore B x y ≤ 2*(B.image (fun t => t 0)).card := by
  classical
  have selected : (selectedCoordinates y).card = (B.image (fun t => t 0)).card :=
    card_selected_eq_of_perfect B y cover
  have cap : (boardScore B x y:ℝ) ≤ 2*((B.image (fun t => t 0)).card:ℝ) := by
    rw [boardScore_cast]
    have reads : weightedScore (fun t => if x t then 2 else 1) (point y) =
        ∑ t ∈ selectedCoordinates y, (if x t then (2:ℝ) else 1) := by
      simp only [weightedScore, point, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
        selectedCoordinates]
    rw [reads]
    calc
      _ ≤ ∑ _t ∈ selectedCoordinates y, (2:ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        cases h : x t <;> norm_num [h]
      _ = _ := by simp [selected,nsmul_eq_mul,mul_comm]
  exact_mod_cast cap

private theorem prefix_sum {m q : ℕ} (fits : q ≤ m) :
    (∑ k : Fin m, if k.val < q then (1:ℝ) else 0) = (q:ℝ) := by
  let e : Fin q ↪ Fin m :=
    ⟨Fin.castLE fits, fun _ _ same => Fin.ext (congrArg (fun i : Fin m => i.val) same)⟩
  have mask : Finset.univ.filter (fun k : Fin m => k.val < q) = Finset.univ.map e := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro within
      exact ⟨⟨k.val, within⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [← Finset.sum_filter, mask]
  simp

noncomputable def thresholdValue (B : Finset Triple) (x : ↥B → Bool)
    (k : Pulse (Fintype.card ↥B)) : ℝ := by
  classical
  exact if ∃ y : ↥B → Bool, Satisfies y (perfectCNF B) ∧ k.val+1 ≤ boardScore B x y
    then 1 else 0

/-- Exact threshold answers for every weight vector determine its optimum by
one sum. The condition that the board is satisfiable supplies a maximizing cover. -/
theorem approximatesOneTwo_zero_of_bounded_threshold_sum (B : Finset Triple)
    (limit : ℕ) (room : limit ≤ Fintype.card ↥B+Fintype.card ↥B)
    (scoreBound : ∀ x y, Satisfies y (perfectCNF B) → boardScore B x y ≤ limit)
    (possible : Satisfiable (perfectCNF B)) (F : (↥B → ℝ) → ℝ)
    (reads : ∀ x : ↥B → Bool, F (fun t => if x t then 2 else 1) =
      ∑ k : Fin limit, thresholdValue B x (k.castLE room)) : ApproximatesOneTwo B F 0 := by
  classical
  intro w binary
  let x : ↥B → Bool := fun t => decide (w t = 2)
  have weights : w = fun t => if x t then 2 else 1 := by
    funext t
    rcases binary t with one | two
    · norm_num [x, one]
    · norm_num [x, two]
  let feasible := Finset.univ.filter (fun y : ↥B → Bool => Satisfies y (perfectCNF B))
  have nonempty : feasible.Nonempty := by
    obtain ⟨y, good⟩ := possible
    exact ⟨y, by simp [feasible, good]⟩
  obtain ⟨best, chosen, maximum⟩ := Finset.exists_max_image feasible (boardScore B x) nonempty
  have good : Satisfies best (perfectCNF B) := (Finset.mem_filter.mp chosen).2
  have scoreOut : F w = (boardScore B x best:ℝ) := by
    rw [weights, reads]
    trans ∑ k : Fin limit, (if k.val<boardScore B x best then (1:ℝ) else 0)
    · apply Finset.sum_congr rfl
      intro k _
      have threshold : (∃ y : ↥B → Bool, Satisfies y (perfectCNF B) ∧
          k.val+1 ≤ boardScore B x y) ↔ k.val<boardScore B x best := by
        constructor
        · rintro ⟨y, valid, large⟩
          exact large.trans (maximum y (by simp [feasible, valid]))
        · exact fun lt => ⟨best, good, lt⟩
      rw [thresholdValue]
      simp only [Fin.val_castLE]
      rw [if_congr threshold rfl rfl]
    · exact prefix_sum (scoreBound x best good)
  constructor
  · intro y valid
    rw [add_zero, scoreOut, weights, ← boardScore_cast]
    exact_mod_cast maximum y (by simp [feasible, valid])
  · refine ⟨best, good, ?_⟩
    rw [add_zero, scoreOut, weights, ← boardScore_cast]

/-- Sum the complete range of possible scores. -/
theorem approximatesOneTwo_zero_of_threshold_sum (B : Finset Triple)
    (possible : Satisfiable (perfectCNF B)) (F : (↥B → ℝ) → ℝ)
    (reads : ∀ x : ↥B → Bool, F (fun t => if x t then 2 else 1) =
      ∑ k : Pulse (Fintype.card ↥B), thresholdValue B x k) : ApproximatesOneTwo B F 0 := by
  apply approximatesOneTwo_zero_of_bounded_threshold_sum B _ le_rfl
    (fun x y _ => boardScore_le B x y) possible F
  intro x
  simpa only [show ∀ i : Pulse (Fintype.card ↥B), i.castLE le_rfl = i from fun _ => rfl]
    using reads x

end PEqualNP.ResolutionCover.RationalSimulation.ThresholdCNF
