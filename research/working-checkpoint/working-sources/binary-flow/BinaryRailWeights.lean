import ApproximateScaledMaxPlusMatching

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open scoped BigOperators

variable {n : Nat} {V : Type}

private def tag (bit : Bool) : Pair n ↪ Pair n × Bool :=
  ⟨fun j => (j, bit), fun _ _ h => congrArg Prod.fst h⟩

private theorem disjoint_tags (D O : Finset (Pair n)) :
    Disjoint (D.map (tag true)) (O.map (tag false)) := by
  apply Finset.disjoint_left.mpr
  intro q hD hO
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hD
  obtain ⟨k, _, same⟩ := Finset.mem_map.mp hO
  have wrong : false = true := congrArg Prod.snd same
  cases wrong

private def railSupport (a : Fin n → Bool) : Finset (Pair n × Bool) :=
  ((selectedCoordinates a).diag.map (tag true)) ∪
    ((selectedCoordinates a).offDiag.map (tag false))

/-- Read the positive rail on the selected diagonal and the negative rail on
the selected off-diagonal; every other weight is zero. -/
noncomputable def binaryRailWeight (a : Fin n → Bool) : Pair n × Bool → ℝ :=
  fun j => if j ∈ railSupport a then 1 else 0

/-- Extend the rail weights by zero to the full board. -/
noncomputable def binaryBoardWeight (tap : Pair n × Bool ↪ V) (a : Fin n → Bool) : V → ℝ := by
  classical
  exact fun v => if v ∈ (railSupport a).map tap then 1 else 0

theorem binaryBoardWeight_values (tap : Pair n × Bool ↪ V) (a : Fin n → Bool) (v : V) :
    binaryBoardWeight tap a v = 0 ∨ binaryBoardWeight tap a v = 1 := by
  classical
  by_cases h : v ∈ (railSupport a).map tap <;> simp [binaryBoardWeight, h]

theorem binaryBoardWeight_score [Fintype V] (tap : Pair n × Bool ↪ V)
    (a : Fin n → Bool) (p : V → ℝ) :
    weightedScore (binaryBoardWeight tap a) p =
      weightedScore (binaryRailWeight a) (readCoordinates tap p) := by
  classical
  simp only [weightedScore, binaryBoardWeight, binaryRailWeight, ite_mul, one_mul,
    zero_mul, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_map]
  rfl

def offDiagonalCount (a : Fin n → Bool) : ℕ := (selectedCoordinates a).offDiag.card

theorem binaryRailWeight_score (a : Fin n → Bool) (X : Pair n × Bool → ℝ)
    (complement : ∀ j, X (j, false) + X (j, true) = 1) :
    weightedScore (binaryRailWeight a) X =
      (offDiagonalCount a : ℝ) + 1 - slack a (fun j => X (j, true)) := by
  let A := selectedCoordinates a
  let D := A.diag
  let O := A.offDiag
  let Y : Pair n → ℝ := fun j => X (j, true)
  have score : weightedScore (binaryRailWeight a) X =
      (∑ j ∈ D, Y j) + ∑ j ∈ O, X (j, false) := by
    simp only [weightedScore, binaryRailWeight, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter, Finset.filter_univ_mem]
    change (∑ j ∈ D.map (tag true) ∪ O.map (tag false), X j) = _
    rw [Finset.sum_union (disjoint_tags D O), Finset.sum_map, Finset.sum_map]
    rfl
  have off : (∑ j ∈ O, X (j, false)) = (O.card : ℝ) - ∑ j ∈ O, Y j := by
    calc
      _ = ∑ j ∈ O, (1 - Y j) := Finset.sum_congr rfl fun j _ => by
        change X (j, false) = 1 - X (j, true)
        linarith [complement j]
      _ = _ := by simp [Finset.sum_sub_distrib]
  have diag : (∑ j ∈ D, Y j) = ∑ i ∈ A, Y (i, i) := by
    change (∑ j ∈ A.diag, Y j) = _
    rw [Finset.sum_diag]
  have square : (∑ j ∈ D, Y j) + (∑ j ∈ O, Y j) = ∑ i ∈ A, ∑ j ∈ A, Y (i, j) := by
    change (∑ j ∈ A.diag, Y j) + (∑ j ∈ A.offDiag, Y j) = _
    rw [← Finset.sum_union (Finset.disjoint_diag_offDiag A), Finset.diag_union_offDiag,
      Finset.sum_product]
  have slack_eq : slack a Y =
      1 - 2 * (∑ i ∈ A, Y (i, i)) + ∑ i ∈ A, ∑ j ∈ A, Y (i, j) := rfl
  change weightedScore (binaryRailWeight a) X = (O.card : ℝ) + 1 - slack a Y
  rw [score, off, slack_eq, ← diag, ← square]
  ring

theorem weightedScore_binary_lipschitz [Fintype V] (w x y : V → ℝ)
    (binary : ∀ i, w i = 0 ∨ w i = 1) :
    weightedScore w x ≤ weightedScore w y + l1Distance x y := by
  unfold weightedScore l1Distance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases binary i with h | h
  · simp [h]
  · simp only [h, one_mul]
    linarith [le_abs_self (x i - y i)]

end PEqualNP.ResolutionCover.Polytope
