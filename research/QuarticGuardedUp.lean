import Mathlib

namespace PEqualNP.Research.QuarticGuardedUp

abbrev Pair := Bool × Bool

def low (u reset : Bool) (p : Pair) : Pair :=
  (p.1 && p.2, (p.1 && !(p.2 ^^ u)) ^^ (u && reset))

def val (pair : Pair) : ℕ := 2 * pair.1.toNat + pair.2.toNat

def rawPair (x : Fin 4) : Pair := (x.val.testBit 1, x.val.testBit 0)

theorem low_mono (u reset : Bool) : Monotone (fun x => val (low u reset (rawPair x))) := by
  cases u <;> cases reset <;> decide

private theorem bool_small (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

/-- Saturating left prefix with a fresh low pair indexed by that prefix. -/
def leftFresh (cap : ℕ) (flag : ℕ → Bool) (x : ℕ) : ℕ :=
  let group := min (x / 2) cap
  4 * group + 2 * (flag group).toNat

theorem leftFresh_mono (cap : ℕ) (flag : ℕ → Bool) : Monotone (leftFresh cap flag) := by
  intro x y h
  have hpre : min (x / 2) cap ≤ min (y / 2) cap :=
    min_le_min (Nat.div_le_div_right h) le_rfl
  change 4 * min (x / 2) cap + 2 * (flag (min (x / 2) cap)).toNat ≤
    4 * min (y / 2) cap + 2 * (flag (min (y / 2) cap)).toNat
  rcases lt_or_eq_of_le hpre with lt | eq
  · have bound := bool_small (flag (min (x / 2) cap))
    omega
  · simp only [eq, le_refl]

def rightMarker (reset : Bool) (x : ℕ) : Bool := reset || decide (8 ≤ x % 16)

def rightFresh (reset q : Bool) (failure : ℕ → Bool) (x : ℕ) : ℕ :=
  let work := x / 16
  let v := rightMarker reset x
  8 * work + 4 * v.toNat + 2 * (q ^^ v ^^ failure work).toNat

private theorem rightMarker_mono_on_prefix (reset : Bool) {x y : ℕ} (h : x ≤ y)
    (equal : x / 16 = y / 16) : (rightMarker reset x).toNat ≤ (rightMarker reset y).toNat := by
  have hmod : x % 16 ≤ y % 16 := by omega
  unfold rightMarker
  cases reset
  · by_cases hsmall : 8 ≤ x % 16
    · simp [hsmall, hsmall.trans hmod]
    · simp [hsmall]
  · simp

/-- The work test is allowed to depend arbitrarily on the post-shift work field. -/
theorem rightFresh_mono (reset q : Bool) (failure : ℕ → Bool) :
    Monotone (rightFresh reset q failure) := by
  intro x y h
  have hpre := Nat.div_le_div_right (c := 16) h
  change 8 * (x / 16) + 4 * (rightMarker reset x).toNat +
      2 * (q ^^ rightMarker reset x ^^ failure (x / 16)).toNat ≤
    8 * (y / 16) + 4 * (rightMarker reset y).toNat +
      2 * (q ^^ rightMarker reset y ^^ failure (y / 16)).toNat
  rcases lt_or_eq_of_le hpre with lt | eq
  · have hm := bool_small (rightMarker reset x)
    have hf := bool_small (q ^^ rightMarker reset x ^^ failure (x / 16))
    omega
  · have hmark := rightMarker_mono_on_prefix reset h eq
    have hsmall := bool_small (q ^^ rightMarker reset x ^^ failure (x / 16))
    rw [eq] at hsmall ⊢
    by_cases same : rightMarker reset x = rightMarker reset y
    · rw [same]
    · have strict : (rightMarker reset x).toNat < (rightMarker reset y).toNat := by
        cases hx : rightMarker reset x <;> cases hy : rightMarker reset y <;>
          simp_all [Bool.toNat]
      omega

/-- Low pair move during the first left sweep, after the old marker is emitted. -/
def afterLeftCopy (u reset q : Bool) (p : Pair) : Pair := low u reset (p.2, q ^^ p.1)

theorem real_leftCopy_canonical : ∀ u q v : Bool,
    afterLeftCopy u false q (v, false) = (false, false) := by
  decide

theorem dummy_first_two_not_all_true : ∀ u q v b : Bool, !(v && b) = true →
    !(v && (afterLeftCopy u true q (v, b)).1) = true := by
  decide

/-- The second left sweep emits the new high flag after applying the kernel. -/
def copyLeft (u reset q : Bool) (count : ℕ) (pair : Pair) : List Bool :=
  match count with
  | 0 => []
  | n + 1 =>
    let next := low u reset pair
    next.1 :: copyLeft u reset q n (next.2, q ^^ next.1)

theorem real_unmatched_emissions : ∀ u q b : Bool,
    copyLeft u false q 3 (false, b) = [false, false, false] := by
  decide

theorem real_valid_emissions : ∀ q : Bool,
    copyLeft false false q 3 (true, true) = [true, false, false] := by
  decide

theorem real_rejected_emissions : ∀ q : Bool,
    copyLeft false false q 3 (true, false) = [false, q, false] := by
  decide

theorem real_execute_emissions :
    copyLeft true false false 3 (true, true) = [true, true, true] := by
  decide

theorem dummy_emissions_not_all_true : ∀ u q b : Bool,
    copyLeft u true q 3 (true, b) ≠ [true, true, true] := by
  decide

theorem dummy_final_pair : ∀ u d : Bool, low u true (true, d) = (d, !d) := by
  decide

/-- Each value is constant on a single affine half of the phase cube. -/
theorem primitive_pair_masks : ∀ stage : Fin 8,
    decide (stage.val = 0 ∨ stage.val = 3 ∨ stage.val = 5 ∨ stage.val = 6) =
      !(stage.val.testBit 2 ^^ stage.val.testBit 1 ^^ stage.val.testBit 0) := by
  decide

end PEqualNP.Research.QuarticGuardedUp

#print axioms PEqualNP.Research.QuarticGuardedUp.low_mono
#print axioms PEqualNP.Research.QuarticGuardedUp.leftFresh_mono
#print axioms PEqualNP.Research.QuarticGuardedUp.rightFresh_mono
#print axioms PEqualNP.Research.QuarticGuardedUp.real_leftCopy_canonical
#print axioms PEqualNP.Research.QuarticGuardedUp.dummy_first_two_not_all_true
#print axioms PEqualNP.Research.QuarticGuardedUp.real_unmatched_emissions
#print axioms PEqualNP.Research.QuarticGuardedUp.real_valid_emissions
#print axioms PEqualNP.Research.QuarticGuardedUp.real_rejected_emissions
#print axioms PEqualNP.Research.QuarticGuardedUp.real_execute_emissions
#print axioms PEqualNP.Research.QuarticGuardedUp.dummy_emissions_not_all_true
#print axioms PEqualNP.Research.QuarticGuardedUp.dummy_final_pair
#print axioms PEqualNP.Research.QuarticGuardedUp.primitive_pair_masks
