import PerfectCoverPolytopes

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open scoped BigOperators

noncomputable def weightedScore {V : Type} [Fintype V] (w x : V → ℝ) : ℝ :=
  ∑ t, w t * x t

private def ternaryIndices {n : Nat} (a : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i = true)

private def ternaryDiag {n : Nat} {V : Type} (tap : Pair n ↪ V) (a : Fin n → Bool) :
    Finset V :=
  (ternaryIndices a).diag.map tap

private def ternaryOffDiag {n : Nat} {V : Type} (tap : Pair n ↪ V) (a : Fin n → Bool) :
    Finset V :=
  (ternaryIndices a).offDiag.map tap

/-- Double the selected diagonal coordinates, zero the selected off-diagonal ones, and
keep weight one on the remaining coordinates. -/
noncomputable def ternaryWeight {n : Nat} {V : Type} (tap : Pair n ↪ V)
    (a : Fin n → Bool) : V → ℝ := by
  classical
  exact fun t => if t ∈ ternaryDiag tap a then 2 else if t ∈ ternaryOffDiag tap a then 0 else 1

theorem ternaryWeight_values {n : Nat} {V : Type} (tap : Pair n ↪ V) (a : Fin n → Bool)
    (t : V) : ternaryWeight tap a t = 0 ∨ ternaryWeight tap a t = 1 ∨
      ternaryWeight tap a t = 2 := by
  classical
  by_cases hd : t ∈ ternaryDiag tap a
  · simp [ternaryWeight, hd]
  · by_cases ho : t ∈ ternaryOffDiag tap a <;> simp [ternaryWeight, hd, ho]

theorem weightedScore_ternaryWeight {n : Nat} {V : Type} [Fintype V]
    (tap : Pair n ↪ V) (a : Fin n → Bool) (x : V → ℝ) :
    weightedScore (ternaryWeight tap a) x =
      weightedScore (fun _ => 1) x + 1 - slack a (readCoordinates tap x) := by
  classical
  let A := ternaryIndices a
  let D := ternaryDiag tap a
  let O := ternaryOffDiag tap a
  have disjoint : Disjoint D O :=
    (Finset.disjoint_map tap).2 (Finset.disjoint_diag_offDiag A)
  have weight_term (t : V) : ternaryWeight tap a t * x t =
      1 * x t + (if t ∈ D then x t else 0) - (if t ∈ O then x t else 0) := by
    change (if t ∈ D then (2 : ℝ) else if t ∈ O then 0 else 1) * x t = _
    by_cases hd : t ∈ D
    · have ho : t ∉ O := fun h => Finset.disjoint_left.mp disjoint hd h
      simp only [ite_eq_left hd, ite_eq_right ho, one_mul, sub_zero]
      ring
    · by_cases ho : t ∈ O <;> simp [hd, ho]
  have score : weightedScore (ternaryWeight tap a) x =
      weightedScore (fun _ => 1) x + (∑ t ∈ D, x t) - (∑ t ∈ O, x t) := by
    unfold weightedScore
    simp only [weight_term, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_univ_mem]
  have diag : (∑ t ∈ D, x t) = ∑ i ∈ A, x (tap (i, i)) := by
    change (∑ t ∈ A.diag.map tap, x t) = _
    rw [Finset.sum_map, Finset.sum_diag]
  have square : (∑ t ∈ D, x t) + (∑ t ∈ O, x t) = ∑ i ∈ A, ∑ j ∈ A, x (tap (i, j)) := by
    change (∑ t ∈ A.diag.map tap, x t) + (∑ t ∈ A.offDiag.map tap, x t) = _
    simp only [Finset.sum_map]
    rw [← Finset.sum_union (Finset.disjoint_diag_offDiag A), Finset.diag_union_offDiag,
      Finset.sum_product]
  have slack_eq : slack a (readCoordinates tap x) =
      1 - 2 * (∑ i ∈ A, x (tap (i, i))) + (∑ i ∈ A, ∑ j ∈ A, x (tap (i, j))) := rfl
  rw [score, slack_eq, ← diag, ← square]
  ring

end PEqualNP.ResolutionCover.Polytope
