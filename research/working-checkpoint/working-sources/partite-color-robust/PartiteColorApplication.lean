import PartiteColorTransfer
import PartiteCollisionInstance
import Mathlib.Data.Nat.Log

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open MonotoneReal (binary)

variable {k c : ℕ}

/-- Separation on the pointers and list colorings used by the lifting reduction. -/
def ListSeparates (N : Fin k → Finset (Fin c)) (m budget : ℕ) : Prop :=
  ∃ (t : ℕ) (C : MonotoneReal.Circuit (Test N m) t), t ≤ budget ∧
    (∀ choose : Fin k → Fin m, C.eval (binary (positive N m choose)) C.output = 1) ∧
    ∀ color : Vertex k m → Fin c, (∀ i a, color (i,a) ∈ N i) →
      C.eval (binary (negative N m color)) C.output = 0

def ListLower (N : Fin k → Finset (Fin c)) (m L : ℕ) : Prop :=
  ∀ budget, ListSeparates N m budget → L ≤ budget

theorem list_lower_of_color_separator (N : Fin k → Finset (Fin c)) (m L : ℕ)
    (lower : ListLower N m L) : RealColorLower (pairs N m) c L := by
  intro budget separator
  obtain ⟨t, C, within, yes, no⟩ := separator
  exact lower budget ⟨t, C, within, fun choice => yes _ (positive_feasible N m choice),
    fun color lists => no _ (negative_obstruction N m color lists)⟩

theorem collision_color_family (N : Fin k → Finset (Fin c)) (m h L : ℕ)
    (kPos : 0 < k) (mPos : 0 < m) (hTwo : 2 ≤ h) (cPos : 0 < c) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (q : ℕ),
      2*k*m+k+u ≤ B.card ∧ B.card ≤ 294*2^h*(11*k*m+3*k+8*u) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (ε : ℝ),
        2*ε < CliqueValue.colorDeficit k c →
        BinaryWeights.Approximates B (fun w => AffineMonotone.eval C w C.output) ε →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1 := by
  simpa only [card_test] using sparse_partite_color_family (pairs N m) kPos mPos h c L
    hTwo cPos (list_lower_of_color_separator N m L lower)

theorem partite_power_error_gap (t : ℕ) (tFour : 4 ≤ t) (ε : ℝ) (error : 8*ε ≤ (t : ℝ)^34) :
    2*ε < CliqueValue.colorDeficit (t^19) (t^4) := by
  have tReal : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast tFour
  have tPos : (0 : ℝ) < t := by linarith
  unfold CliqueValue.colorDeficit
  push_cast
  have ratio : ((t : ℝ)^19)^2 / (t : ℝ)^4 = (t : ℝ)^34 := by
    rw [div_eq_iff (ne_of_gt (pow_pos tPos 4))]
    ring
  rw [ratio]
  have grow : (t : ℝ) ≤ (t : ℝ)^15 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) (show 1 ≤ 15 by decide)
  have scale : 4*(t : ℝ)^19 ≤ (t : ℝ)^34 := by
    calc
      _ ≤ (t : ℝ)^15*(t : ℝ)^19 := mul_le_mul_of_nonneg_right (tReal.trans grow) (by positivity)
      _ = _ := by rw [← pow_add]
  have positive : (0 : ℝ) < (t : ℝ)^34 := pow_pos tPos _
  linarith only [error, scale, positive]

/-- Specialize the transfer to polynomial parameters and logarithmic
incidence girth. The list system supplies the collision-count bound and
the promised separator lower bound. -/
theorem collision_power_family (t d L : ℕ) (tFour : 4 ≤ t) (dPos : 0 < d)
    (N : Fin (t^19) → Finset (Fin (t^4))) (few : collisionPairCount N ≤ t^34*d^2)
    (lower : ListLower N (t^5) L) :
    let u := collisionPairCount N*t^5*t^5
    ∃ (B : Finset Triple) (q : ℕ),
      2*t^19*t^5+t^19+u ≤ B.card ∧ B.card ≤ 6468*t^45*d^2 ∧ NoShort (Nat.log 2 t) B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (ε : ℝ),
        8*ε ≤ (t : ℝ)^34 →
        BinaryWeights.Approximates B (fun w => AffineMonotone.eval C w C.output) ε →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1 := by
  have tPos : 0 < t := by omega
  have hTwo : 2 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (b := 2) (by decide) tFour
  obtain ⟨B, q, marks, size, girth, degree, sat, qPos, balanced, bound⟩ :=
    collision_color_family N (t^5) (Nat.log 2 t) L
      (Nat.pow_pos tPos) (Nat.pow_pos tPos) hTwo (Nat.pow_pos tPos) lower
  let u := collisionPairCount N*t^5*t^5
  have inc : u ≤ t^44*d^2 := by
    calc
      u ≤ (t^34*d^2)*t^5*t^5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ few)
      _ = t^44*d^2 := by ring
  have factor : t^44 ≤ t^44*d^2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (t^44) (Nat.pow_pos (n := 2) dPos)
  have entrance : t^19*t^5 ≤ t^44*d^2 := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right tPos (by decide : 19+5 ≤ 44)).trans factor
  have overhead : t^19 ≤ t^44*d^2 :=
    (Nat.pow_le_pow_right tPos (by decide : 19 ≤ 44)).trans factor
  have terms : 11*t^19*t^5+3*t^19+8*u ≤ 22*(t^44*d^2) := by
    rw [Nat.mul_assoc 11]
    omega
  have scale : 2^(Nat.log 2 t) ≤ t := Nat.pow_log_le_self 2 (by omega)
  have overall : B.card ≤ 6468*t^45*d^2 := by
    calc
      B.card ≤ 294*2^(Nat.log 2 t)*(11*t^19*t^5+3*t^19+8*u) := size
      _ ≤ (294*t)*(22*(t^44*d^2)) := Nat.mul_le_mul (Nat.mul_le_mul_left 294 scale) terms
      _ = _ := by ring
  exact ⟨B,q,marks,overall,girth,degree,sat,qPos,balanced, fun s C ε error approx =>
    bound s C ε (partite_power_error_gap t tFour ε error) approx⟩

end PEqualNP.SparsePartite.Collision
