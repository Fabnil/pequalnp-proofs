import Mathlib

namespace PEqualNP.Research.QuarticRankThreshold

def rightPacket (marker scratch x : Nat) : Nat :=
  8 * (x / 16) + 4 * marker + 2 * scratch

theorem rightPacket_fits_half (half x marker scratch : Nat) (hhalf : 8 ∣ half)
    (hx : x < 2 * half) (hm : marker ≤ 1) (hs : scratch ≤ 1) :
    rightPacket marker scratch x < half := by
  obtain ⟨n, rfl⟩ := hhalf
  unfold rightPacket
  omega

/-- Reserve the unused top output bit of an ordered right letter for its input lane. -/
theorem transfer_ordered (half : Nat) (hh : 0 < half) (right : Nat → Nat)
    (horder : Monotone right) (hbound : ∀ x, x < 2 * half → right x < half) :
    Monotone (fun x => half * (x / (2 * half)) + right (x % (2 * half))) := by
  intro x y hxy
  dsimp only
  have hq : x / (2 * half) ≤ y / (2 * half) := Nat.div_le_div_right hxy
  by_cases he : x / (2 * half) = y / (2 * half)
  · have hx := Nat.div_add_mod x (2 * half)
    have hy := Nat.div_add_mod y (2 * half)
    rw [he] at hx ⊢
    exact Nat.add_le_add_left (horder (by omega)) _
  · have hr := hbound (x % (2 * half)) (Nat.mod_lt _ (by omega))
    have hm := Nat.mul_le_mul_left half (show x / (2 * half) + 1 ≤ y / (2 * half) by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega

def kernel (execution reset marker scratch : Bool) : Bool × Bool :=
  (marker && scratch, (marker && (true ^^ scratch ^^ execution)) ^^ (execution && reset))

def emitted (execution reset q : Bool) : Nat → Bool × Bool → List Bool
  | 0, _ => []
  | n + 1, (v, b) =>
    let out := kernel execution reset v b
    out.1 :: emitted execution reset q n (out.2, q ^^ out.1)

/-- After phase 01, the anchor enters the emission phase with marker `reset`. -/
theorem anchor_does_not_advance (u reset q workFailure : Bool) :
    emitted u reset q 3 (reset, q ^^ reset ^^ workFailure) ≠ [true, true, true] := by
  cases u <;> cases reset <;> cases q <;> cases workFailure <;> decide

theorem terminal_emits_three_ones : emitted true false false 3 (true, true) = [true, true, true] := by
  decide

theorem terminal_real_guard_zero (workFailure : Bool) :
    kernel true false false workFailure = (false, false) := by
  cases workFailure <;> decide

theorem final_dummy_canonical (execution : Bool) :
    kernel execution true true true = (true, false) := by
  cases execution <;> decide

theorem terminal_level_bound (p : Nat) (hp : 4 ≤ p) :
    4 * (2 ^ (p - 4) - 1) + 4 = 2 ^ (p - 2) ∧
      2 ^ (p - 2) < (2 : Nat) ^ (p - 1) := by
  have hp1 : p - 1 = p - 2 + 1 := by omega
  have hp2 : p - 2 = p - 4 + 2 := by omega
  have hpositive : 0 < (2 : Nat) ^ (p - 4) := by positivity
  constructor
  · rw [hp2, pow_add]
    norm_num
    omega
  · rw [hp1, pow_succ]
    have hpositive : 0 < (2 : Nat) ^ (p - 2) := by positivity
    omega

#print axioms rightPacket_fits_half
#print axioms transfer_ordered
#print axioms anchor_does_not_advance
#print axioms terminal_emits_three_ones
#print axioms terminal_real_guard_zero
#print axioms final_dummy_canonical
#print axioms terminal_level_bound

end PEqualNP.Research.QuarticRankThreshold
