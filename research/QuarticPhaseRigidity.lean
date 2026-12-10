import Mathlib

namespace PEqualNP.Research.QuarticPhaseRigidity

def wedge (a e : ι → Bool) (i j : ι) : Bool := (a i && e j) ^^ (a j && e i)

private theorem outside_zero : ∀ a₀ a₁ e₀ e₁ az ez : Bool,
    ((a₀ && e₁) ^^ (a₁ && e₀)) = true →
    ((a₀ && ez) ^^ (az && e₀)) = false →
    ((a₁ && ez) ^^ (az && e₁)) = false → az = false ∧ ez = false := by
  decide

/-- A nonzero two-form supported at two basis coordinates fixes their span. -/
theorem supported_at_two (a e : ι → Bool) {i j k : ι}
    (pivot : wedge a e i j = true)
    (offFirst : wedge a e i k = false) (offSecond : wedge a e j k = false) :
    a k = false ∧ e k = false :=
  outside_zero _ _ _ _ _ _ pivot offFirst offSecond

/-- Inside that span, preserving the sum leaves identity and swapping. -/
theorem keep_sum_basis : ∀ a₀ a₁ e₀ e₁ : Bool,
    ((a₀ && e₁) ^^ (a₁ && e₀)) = true →
    (a₀ ^^ e₀) = true → (a₁ ^^ e₁) = true →
      ((a₀, a₁, e₀, e₁) = (true, false, false, true) ∨
       (a₀, a₁, e₀, e₁) = (false, true, true, false)) := by
  intro a₀ a₁ e₀ e₁ determinant sum₀ sum₁
  cases a₀ <;> cases a₁ <;> cases e₀ <;> cases e₁ <;> simp_all

def top (x : Fin 8) : Bool := x.val.testBit 2
def middle (x : Fin 8) : Bool := x.val.testBit 1
def tailBit (x : Fin 8) : Bool := x.val.testBit 0

def fromBits (a b h : Bool) : ℕ := 4 * a.toNat + 2 * b.toNat + h.toNat

def copyZero (x : Fin 8) : ℕ :=
  fromBits (top x || middle x) (top x) (!top x && tailBit x)

def copyCut (x : Fin 8) : ℕ :=
  fromBits (top x && middle x) (top x) (top x && tailBit x)

theorem copyCut_mono : Monotone copyCut := by decide

/-- The representative tail row has the same affine difference as every tail row. -/
theorem copyCut_affine_difference : ∀ x : Fin 8,
    (copyZero x ^^^ copyCut x) = fromBits (top x ^^ middle x) false (tailBit x) := by
  decide

theorem copyCut_erases_or_copies : ∀ x : Fin 8,
    (top x = false → copyCut x = 0) ∧
      (top x = true → copyCut x = fromBits (middle x) true (tailBit x)) := by
  decide

def carryZero (x : Fin 8) : ℕ :=
  fromBits (top x && middle x) (top x ^^ middle x) (!middle x && tailBit x)

def carryHigh (x : Fin 8) : ℕ :=
  fromBits (top x || middle x) (top x) (middle x && tailBit x)

def carryCut (x : Fin 8) : ℕ :=
  fromBits (top x && middle x) (top x) (middle x && tailBit x)

theorem carry_companions_mono : Monotone carryHigh ∧ Monotone carryCut := by decide

theorem carryHigh_affine_difference : ∀ x : Fin 8,
    (carryZero x ^^^ carryHigh x) = fromBits (top x ^^ middle x) (middle x) (tailBit x) := by
  decide

theorem carryCut_affine_difference : ∀ x : Fin 8,
    (carryZero x ^^^ carryCut x) = fromBits false (middle x) (tailBit x) := by
  decide

theorem carryHigh_moves_one_hole : ∀ x : Fin 8,
    middle x = true → carryHigh x = fromBits true (top x) (tailBit x) := by
  decide

theorem shared_guard_difference : ∀ b guard : Bool,
    ((!b && guard) ^^ (b && guard)) = guard := by
  decide

/-- Varying increasing layer codes cannot avoid the width cost of extensive resets. -/
theorem extensive_reset_width {m W L : ℕ} (code : ℕ → ℕ → ℕ)
    (spacing : ∀ t, code t 0 + (m - 1) ≤ code t (m - 1))
    (move : ∀ t < L, code t (m - 1) ≤ code (t + 1) 0)
    (fits : code L (m - 1) < W) :
    1 + (L + 1) * (m - 1) ≤ W := by
  have accumulated (t : ℕ) (ht : t ≤ L) : t * (m - 1) ≤ code t 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have grow := (spacing t).trans (move t (Nat.lt_of_succ_le ht))
      have prev := ih (Nat.le_of_succ_le ht)
      rw [Nat.succ_mul]
      omega
  have last := accumulated L le_rfl
  have space := spacing L
  rw [Nat.succ_mul]
  omega

end PEqualNP.Research.QuarticPhaseRigidity

#print axioms PEqualNP.Research.QuarticPhaseRigidity.supported_at_two
#print axioms PEqualNP.Research.QuarticPhaseRigidity.keep_sum_basis
#print axioms PEqualNP.Research.QuarticPhaseRigidity.copyCut_mono
#print axioms PEqualNP.Research.QuarticPhaseRigidity.copyCut_affine_difference
#print axioms PEqualNP.Research.QuarticPhaseRigidity.copyCut_erases_or_copies
#print axioms PEqualNP.Research.QuarticPhaseRigidity.carry_companions_mono
#print axioms PEqualNP.Research.QuarticPhaseRigidity.carryHigh_affine_difference
#print axioms PEqualNP.Research.QuarticPhaseRigidity.carryCut_affine_difference
#print axioms PEqualNP.Research.QuarticPhaseRigidity.carryHigh_moves_one_hole
#print axioms PEqualNP.Research.QuarticPhaseRigidity.shared_guard_difference
#print axioms PEqualNP.Research.QuarticPhaseRigidity.extensive_reset_width
