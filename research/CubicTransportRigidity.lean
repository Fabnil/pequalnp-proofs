import Mathlib

namespace PEqualNP.Research.CubicTransportRigidity

/-- `n` active pairs exhaust an ordered output range with only `2 * n` values. -/
theorem active_pairs_exhaust {n x : ℕ} (lo hi : ℕ → ℕ) (hn : 0 < n)
    (within : ∀ i < n, lo i < hi i)
    (across : ∀ i, i + 1 < n → hi i < lo (i + 1))
    (range : ∀ i < n, hi i < 2 * n)
    (before : x ≤ lo 0) : x = 0 := by
  have span : ∀ i < n, lo 0 + 2 * i + 1 ≤ hi i := by
    intro i
    induction i with
    | zero =>
      intro h
      have hw := within 0 h
      omega
    | succ i ih =>
      intro h
      have hw := within (i + 1) h
      have ha := across i h
      have hs := ih (by omega)
      omega
  have hs := span (n - 1) (by omega)
  have hr := range (n - 1) (by omega)
  omega

/-- A complete increasing enumeration of a numerical prefix has its usual labels. -/
theorem ordered_prefix_identity {n : ℕ} (g : ℕ → ℕ)
    (ordered : ∀ i, i + 1 < n → g i < g (i + 1))
    (range : ∀ i < n, g i < n) : ∀ i < n, g i = i := by
  have progress : ∀ i k, i + k < n → g i + k ≤ g (i + k) := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hs := ih (by omega)
      have ho := ordered (i + k) (by omega)
      have ha : i + (k + 1) = i + k + 1 := by omega
      rw [ha]
      omega
  intro i hi
  have h₁ := progress 0 i (by omega)
  have h₂ := progress i (n - 1 - i) (by omega)
  have hs : i + (n - 1 - i) = n - 1 := by omega
  rw [hs] at h₂
  have h₃ := range (n - 1) (by omega)
  simp only [zero_add] at h₁
  omega

def derivative (a b c h hole : Bool) : Bool :=
  (((h && hole) ^^ (a && h)) ^^ (b && hole)) ^^ c

def fourWeight (f : Bool → Bool → Bool) : ℕ :=
  (f false false).toNat + (f false true).toNat +
    (f true false).toNat + (f true true).toNat

/-- A nonzero quadratic product plus lower terms with weight at most one is the indicator
of a single corner. -/
theorem single_active_corner (a b c : Bool) (hc : fourWeight (derivative a b c) ≤ 1) :
    c = (a && b) ∧ ∀ h hole, derivative a b c h hole = ((h ^^ b) && (hole ^^ a)) := by
  revert hc
  cases a <;> cases b <;> cases c <;> decide

theorem toggling_external_bit (a b c h hole : Bool) :
    (derivative a b c h hole).toNat + (derivative a b (!c) h hole).toNat = 1 := by
  cases a <;> cases b <;> cases c <;> cases h <;> cases hole <;> decide

/-- Five consecutive input labels are enough to separate one-sided adjacent relabeling
from a halving operation, even with an offset shared by the two endpoints. -/
theorem neighbors_cannot_halve {u v left right : ℕ} (hs : u + 4 ≤ v)
    (steps : (u ≤ left ∧ left ≤ u + 1 ∧ v ≤ right ∧ right ≤ v + 1) ∨
      (left ≤ u ∧ u ≤ left + 1 ∧ right ≤ v ∧ v ≤ right + 1)) :
    v / 2 + left < u / 2 + right := by
  rcases steps with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;> omega

def affineOnSquare (offset left right : Bool) (a b : Bool) : Bool :=
  (offset ^^ (a && left)) ^^ (b && right)

theorem affine_four_slot_cancellation (offset left right : Bool) :
    (((affineOnSquare offset left right false false ^^
      affineOnSquare offset left right false true) ^^
      affineOnSquare offset left right true false) ^^
      affineOnSquare offset left right true true) = false := by
  cases offset <;> cases left <;> cases right <;> decide

def mixedCoefficient (f : Bool → Bool → Bool) : Bool :=
  ((f false false ^^ f false true) ^^ f true false) ^^ f true true

theorem masked_affine_slope (offset low other sign : Bool) :
    mixedCoefficient (fun a u => (affineOnSquare offset low other a u) && (a ^^ sign)) = other := by
  cases offset <;> cases low <;> cases other <;> cases sign <;> decide

theorem rounding_coefficient (signHigh signHole round : Bool) :
    mixedCoefficient (fun h b =>
      ((((true ^^ h) ^^ signHigh) && (b ^^ signHole)) &&
        (round && (true ^^ signHole))) ^^
      ((((true ^^ h) ^^ signHigh) && (b ^^ signHole)) &&
        (round && signHole))) = round := by
  cases signHigh <;> cases signHole <;> cases round <;> decide

end PEqualNP.Research.CubicTransportRigidity

#print axioms PEqualNP.Research.CubicTransportRigidity.active_pairs_exhaust
#print axioms PEqualNP.Research.CubicTransportRigidity.ordered_prefix_identity
#print axioms PEqualNP.Research.CubicTransportRigidity.single_active_corner
#print axioms PEqualNP.Research.CubicTransportRigidity.toggling_external_bit
#print axioms PEqualNP.Research.CubicTransportRigidity.neighbors_cannot_halve
#print axioms PEqualNP.Research.CubicTransportRigidity.affine_four_slot_cancellation
#print axioms PEqualNP.Research.CubicTransportRigidity.masked_affine_slope
#print axioms PEqualNP.Research.CubicTransportRigidity.rounding_coefficient
