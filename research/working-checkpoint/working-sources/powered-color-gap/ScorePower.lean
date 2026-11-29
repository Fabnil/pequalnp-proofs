import TupleBits
import Mathlib.Algebra.Order.Archimedean.Basic

namespace PEqualNP.SparsePartite.Power

open PEqualNP.ResolutionCover
open MonotoneReal (bitValue tupleBits bitValue_tupleBits)
open scoped BigOperators

variable {U : Type} [Fintype U] {r : ℕ}

noncomputable def selectedScore (x selected : U → Bool) : ℝ :=
  ∑ e, bitValue (x e)*bitValue (selected e)

theorem selectedScore_nonneg (x selected : U → Bool) : 0 ≤ selectedScore x selected := by
  apply Finset.sum_nonneg
  intro e _
  simp only [bitValue]
  positivity

/-- Taking all ordered tuples multiplies the selected weight exactly. -/
theorem tuple_score_power (x selected : U → Bool) :
    (∑ u : Fin r → U, bitValue (tupleBits x u)*bitValue (tupleBits selected u)) =
      (selectedScore x selected)^r := by
  classical
  calc
    _ = ∑ u : Fin r → U, ∏ i, bitValue (x (u i))*bitValue (selected (u i)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [bitValue_tupleBits, bitValue_tupleBits, Finset.prod_mul_distrib]
    _ = _ := by
      simpa only [selectedScore, Fintype.piFinset_univ] using
        (Finset.sum_pow' (Finset.univ : Finset U) (fun e => bitValue (x e)*bitValue (selected e)) r).symm

end PEqualNP.SparsePartite.Power

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open MonotoneReal (bitValue binary)
open PEqualNP.SparsePartite.Power (selectedScore)
open scoped BigOperators

variable {k c : ℕ}

theorem selected_score_eq (N : Fin k → Finset (Fin c)) (m : ℕ)
    (x : Test N m → Bool) (choose : Fin k → Fin m) :
    selectedScore x (positive N m choose) =
      (collisionPairCount N : ℝ) - ((lostTests (pairs N m) x choose).card : ℝ) := by
  have count : (∑ e, if positive N m choose e then (1 : ℝ) else 0) = collisionPairCount N := by
    rw [← Finset.sum_filter]
    simp [card_positive_tests N m choose]
  have split : selectedScore x (positive N m choose) +
      (∑ e, if fill (pairs N m) choose (signal e) then 1 - binary x e else 0) =
        ∑ e, if positive N m choose e then (1 : ℝ) else 0 := by
    unfold selectedScore
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    cases picked : fill (pairs N m) choose (signal e) <;> simp [bitValue, binary, positive, picked]
  rw [sum_lostTests, count] at split
  linarith only [split]

/-- A power depending only on the target relative error separates the
two scaled score levels. -/
theorem exists_power_relative_gap (η : ℝ) (etaNonneg : 0 ≤ η) (etaSmall : η < 1) :
    ∃ r : ℕ, 0 < r ∧ (1+η)*(63/64 : ℝ)^r < 1-η := by
  have larger : 0 < 1+η := by linarith only [etaNonneg]
  have smaller : 0 < 1-η := sub_pos.mpr etaSmall
  obtain ⟨r, shrink⟩ := exists_pow_lt_of_lt_one (div_pos smaller larger)
    (by norm_num : (63/64 : ℝ) < 1)
  have gap : (1+η)*(63/64 : ℝ)^r < 1-η := by
    rw [mul_comm, ← lt_div_iff₀ larger]
    exact shrink
  refine ⟨r, Nat.pos_of_ne_zero ?_, gap⟩
  intro rZero
  simp [rZero] at gap
  linarith only [gap, etaNonneg]

end PEqualNP.SparsePartite.Collision
