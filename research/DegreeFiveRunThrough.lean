import Mathlib

namespace PEqualNP.Research.DegreeFiveRunThrough

def replaceLow (x : ℕ) (flag : Bool) : ℕ := 2 * (x / 2) + flag.toNat

theorem replaceLow_mono (flag : Bool) : Monotone (fun x => replaceLow x flag) := by
  intro x y h
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.div_le_div_right h)) _

def freshRight (flag : Bool) (x : ℕ) : ℕ := replaceLow (x / 2) flag

private theorem above_freshRight (flag : Bool) (x : ℕ) :
    freshRight flag x / 2 = x / 2 / 2 := by
  cases flag <;> simp [freshRight, replaceLow, Bool.toNat]
  omega

def runFreshRight (flag : Bool) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => freshRight flag (runFreshRight flag n x)

theorem freshRight_mono (flag : Bool) : Monotone (freshRight flag) := by
  intro x y h
  exact replaceLow_mono flag (Nat.div_le_div_right h)

/-- Fresh bits during the final right shifts do not reach the restored level. -/
theorem runFreshRight_upper (flag : Bool) (n x : ℕ) :
    runFreshRight flag n x / 2 = x / 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runFreshRight, above_freshRight, ih, Nat.div_div_eq_div_mul, ← pow_succ]

def enteringScratch (direction commit marker : Bool) : Bool := if commit then marker else direction

def prepare (direction commit : Bool) (x : ℕ) : ℕ :=
  replaceLow x (enteringScratch direction commit ((x / 2).testBit 0))

private theorem bool_bit_small (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem prepare_mono (direction commit : Bool) : Monotone (prepare direction commit) := by
  intro x y h
  have he := Nat.div_le_div_right (c := 2) h
  unfold prepare replaceLow
  rcases lt_or_eq_of_le he with strict | equal
  · have := bool_bit_small (enteringScratch direction commit ((x / 2).testBit 0))
    omega
  · simp only [equal, le_refl]

/-- Numerical level after the verified carry and copy sequence. -/
def levelAfter (direction commit : Bool) (work : ℤ) (marker : Bool) : ℤ :=
  let scratch := enteringScratch direction commit marker
  let change : ℤ := if direction then (if scratch then 0 else -1) else scratch.toNat
  2 * work + marker.toNat + change

theorem validation_preserves_level (direction : Bool) (work : ℤ) (marker : Bool) :
    levelAfter direction false work marker = 2 * work + marker.toNat := by
  cases direction <;> simp [levelAfter, enteringScratch, Bool.toNat]

theorem commit_rounds_level (direction : Bool) (work : ℤ) (marker : Bool) :
    levelAfter direction true work marker =
      2 * (work + if marker = direction then 0 else if direction then -1 else 1) + direction.toNat := by
  cases direction <;> cases marker <;> simp [levelAfter, enteringScratch, Bool.toNat] <;> omega

def guard (direction marker scratch : Bool) : Bool :=
  if direction then marker || scratch else marker && scratch

def localGuard (direction : Bool) (x : Fin 4) : ℕ :=
  (guard direction (x.val.testBit 1) (x.val.testBit 0)).toNat

theorem localGuard_mono (direction : Bool) : Monotone (localGuard direction) := by
  cases direction <;> decide

def lowerPair (x : ℕ) : Fin 4 := ⟨x % 4, Nat.mod_lt _ (by decide)⟩

def guardUpdate (direction : Bool) (flag : ℕ → Bool) (x : ℕ) : ℕ :=
  4 * (x / 4) + 2 * localGuard direction (lowerPair x) + (flag (x / 4)).toNat

/-- The new flag may be any function of the preserved work register. -/
theorem guardUpdate_mono (direction : Bool) (flag : ℕ → Bool) :
    Monotone (guardUpdate direction flag) := by
  intro x y h
  have he := Nat.div_le_div_right (c := 4) h
  unfold guardUpdate
  rcases lt_or_eq_of_le he with strict | equal
  · have hguard : localGuard direction (lowerPair x) ≤ 1 := bool_bit_small _
    have hflag := bool_bit_small (flag (x / 4))
    omega
  · have hlocal : lowerPair x ≤ lowerPair y := by
      change x % 4 ≤ y % 4
      omega
    have hguard := localGuard_mono direction hlocal
    rw [equal]
    omega

def traceFlag (direction failure : Bool) : Bool := !(direction ^^ failure)

theorem guard_with_flag (direction marker failure : Bool) :
    guard direction marker (traceFlag direction failure) = if failure then direction else marker := by
  cases direction <;> cases marker <;> cases failure <;> rfl

def challenge (direction marker q combined : Bool) : Bool :=
  guard direction (guard direction marker (traceFlag direction q)) (traceFlag direction combined)

theorem challenge_result (direction marker q combined : Bool) :
    challenge direction marker q combined = if q || combined then direction else marker := by
  cases q <;> cases combined <;> simp [challenge, guard_with_flag]

def verify (direction : Bool) (checks : List (Bool × Bool)) (marker : Bool) : Bool :=
  checks.foldl (fun b check => challenge direction b check.1 check.2) marker

theorem verify_result (direction : Bool) (checks : List (Bool × Bool)) (marker : Bool) :
    verify direction checks marker =
      if checks.any (fun check => check.1 || check.2) then direction else marker := by
  induction checks generalizing marker with
  | nil => rfl
  | cons check checks ih =>
    simp only [verify, List.foldl_cons, List.any_cons]
    rw [← verify, ih, challenge_result]
    rcases check with ⟨q, combined⟩
    cases q <;> cases combined <;> simp

/-- Coefficients of a fixed quadratic monomial in the sixteen phase slots. -/
def quadraticRow (l carry copy padM padN prep guard : Bool) (site : Fin 16) : Bool :=
  ![prep, prep, l, false, carry, false, copy, l, false, false, guard, guard,
    padM, false, padN, false] site

set_option maxHeartbeats 1000000 in
theorem scheduler_balance : ∀ l carry copy padM padN prep guard : Bool,
    (List.finRange 16).foldl (fun a i => a ^^ quadraticRow l carry copy padM padN prep guard i)
      false = carry ^^ copy ^^ padM ^^ padN := by
  decide

/-- The cubic scalar is written in both slots of phases four and five. -/
theorem trace_mask_degree_two : ∀ site : Fin 16,
    decide (site.val / 2 = 4 ∨ site.val / 2 = 5) =
      (site.val.testBit 3 && !site.val.testBit 2) := by
  decide

end PEqualNP.Research.DegreeFiveRunThrough

#print axioms PEqualNP.Research.DegreeFiveRunThrough.runFreshRight_upper
#print axioms PEqualNP.Research.DegreeFiveRunThrough.prepare_mono
#print axioms PEqualNP.Research.DegreeFiveRunThrough.validation_preserves_level
#print axioms PEqualNP.Research.DegreeFiveRunThrough.commit_rounds_level
#print axioms PEqualNP.Research.DegreeFiveRunThrough.guardUpdate_mono
#print axioms PEqualNP.Research.DegreeFiveRunThrough.verify_result
#print axioms PEqualNP.Research.DegreeFiveRunThrough.scheduler_balance
#print axioms PEqualNP.Research.DegreeFiveRunThrough.trace_mask_degree_two
