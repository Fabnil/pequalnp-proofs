import Mathlib

namespace PEqualNP.Research.CubicTargetSigned

def physicalCarry (mode input carry : Bool) : Bool :=
  if mode then input || carry else input && carry

def padStep (sign carry : Bool) (mode : Bool × Bool) : Bool :=
  let a := !(sign ^^ mode.1) ^^ mode.2
  (physicalCarry (sign ^^ mode.1) a (carry ^^ sign)) ^^ sign

theorem pad_step_eq (sign carry mode mismatch : Bool) :
    padStep sign carry (mode, mismatch) = (if mismatch then mode else carry) := by
  cases sign <;> cases carry <;> cases mode <;> cases mismatch <;> rfl

theorem pad_fold (sign carry : Bool) (pads : List (Bool × Bool))
    (good : ∀ p ∈ pads, p.2 = true → p.1 = false) :
    pads.foldl (padStep sign) carry = (carry && !pads.any Prod.snd) := by
  induction pads generalizing carry with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨mode, mismatch⟩
    have rest : ∀ p ∈ ps, p.2 = true → p.1 = false := fun p hp =>
      good p (List.mem_cons_of_mem _ hp)
    have head : mismatch = true → mode = false := good (mode, mismatch) (by simp)
    rw [List.foldl_cons, ih _ rest, pad_step_eq]
    cases mismatch <;> simp_all

def unpackValue : List Bool → ℕ
  | [] => 0
  | head :: rest => head.toNat + 2 * unpackValue rest

def workScan (negative : Bool) : List Bool → Bool → List Bool × Bool
  | [], c => ([], c)
  | a :: rest, c =>
      let r := workScan negative rest ((a ^^ negative) && c)
      ((a ^^ c) :: r.1, r.2)

theorem positive_scan (bits : List Bool) (c : Bool) :
    let out := workScan false bits c
    unpackValue out.1 + 2 ^ bits.length * out.2.toNat = unpackValue bits + c.toNat := by
  induction bits generalizing c with
  | nil => simp [workScan, unpackValue]
  | cons a rest ih =>
    cases a <;> cases c <;>
      simp [workScan, unpackValue, pow_succ', Nat.mul_assoc] at * <;>
      omega

theorem negative_scan (bits : List Bool) (c : Bool) :
    let out := workScan true bits c
    unpackValue out.1 + c.toNat = unpackValue bits + 2 ^ bits.length * out.2.toNat := by
  induction bits generalizing c with
  | nil => simp [workScan, unpackValue]
  | cons a rest ih =>
    cases a <;> cases c <;>
      simp [workScan, unpackValue, pow_succ', Nat.mul_assoc] at * <;>
      omega

def localWork (half : ℕ) (sign mode a b : Bool) (t : ℕ) : ℕ :=
  2 * half * (physicalCarry (sign ^^ mode) a b).toNat +
    half * (a ^^ b ^^ sign ^^ mode).toNat +
    if b == sign then t / 2 else if sign then half - 1 else 0

def markedWork (half : ℕ) (sign mode a b : Bool) (t : ℕ) : ℕ :=
  2 * localWork half sign mode a b t + (!b).toNat

/-- The marker strictly separates the scratch order of consecutive `AB` bands,
even at a boundary where the entire old work output coincides. -/
theorem marker_separates (half : ℕ) (sign mode a b c d : Bool) (x y : ℕ)
    (hx : x < 2 * half) (hy : y < 2 * half)
    (ordered : 2 * a.toNat + b.toNat < 2 * c.toNat + d.toNat) :
    markedWork half sign mode a b x < markedWork half sign mode c d y := by
  cases sign <;> cases mode <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [markedWork, localWork, physicalCarry] at * <;> omega

theorem work_ordered_within_band (half : ℕ) (sign mode a b : Bool) (x y : ℕ)
    (ordered : x ≤ y) : localWork half sign mode a b x ≤ localWork half sign mode a b y := by
  cases sign <;> cases mode <;> cases a <;> cases b <;>
    simp [localWork, physicalCarry] <;> omega

theorem active_tail_pair (half : ℕ) (sign mode a : Bool) (x y : ℕ)
    (heq : localWork half sign mode a sign x = localWork half sign mode a sign y) :
    x / 2 = y / 2 := by
  cases sign <;> cases mode <;> cases a <;>
    simp [localWork, physicalCarry] at heq <;> omega

theorem halfcode_positive (m offset u move : ℕ) (even : offset % 2 = 0) (bit : move ≤ 1) :
    m + (offset + 2*u + 1 + move) / 2 = m + offset / 2 + (u + move) := by
  omega

theorem halfcode_negative (m u move : ℕ) (bit : move ≤ 1) (fit : move ≤ u) :
    m + (2*u - move) / 2 = m + (u - move) := by
  omega

end PEqualNP.Research.CubicTargetSigned

#print axioms PEqualNP.Research.CubicTargetSigned.pad_fold
#print axioms PEqualNP.Research.CubicTargetSigned.positive_scan
#print axioms PEqualNP.Research.CubicTargetSigned.negative_scan
#print axioms PEqualNP.Research.CubicTargetSigned.marker_separates
#print axioms PEqualNP.Research.CubicTargetSigned.work_ordered_within_band
#print axioms PEqualNP.Research.CubicTargetSigned.active_tail_pair
#print axioms PEqualNP.Research.CubicTargetSigned.halfcode_positive
#print axioms PEqualNP.Research.CubicTargetSigned.halfcode_negative
