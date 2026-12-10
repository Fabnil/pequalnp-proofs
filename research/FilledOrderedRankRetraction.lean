import Mathlib

namespace PEqualNP.Research.FilledOrderedRankRetraction

def leftStep (cap fill x : Nat) : Nat := min (x * 2 + fill) cap

def leftRun (cap fill : Nat) : Nat → Nat → Nat
  | 0, x => x
  | h + 1, x => leftStep cap fill (leftRun cap fill h x)

def rightStep (marker fill x : Nat) : Nat := 4 * (x / 8) + 2 * marker + fill

def rightRun (marker fill : Nat) : Nat → Nat → Nat
  | 0, x => x
  | h + 1, x => rightStep marker fill (rightRun marker fill h x)

theorem leftStep_width (k fill x : Nat) :
    leftStep (2 ^ (k + 1) - 2 + fill) fill x = 2 * min x (2 ^ k - 1) + fill := by
  have hk : 0 < 2 ^ k := by positivity
  rw [leftStep, pow_succ]
  by_cases h : x ≤ 2 ^ k - 1
  · rw [Nat.min_eq_left h, Nat.min_eq_left (by omega)]
    omega
  · rw [Nat.min_eq_right (show 2 ^ k - 1 ≤ x by omega), Nat.min_eq_right (by omega)]
    omega

private theorem affine_double (h fill x : Nat) (hf : fill ≤ 1) :
    x * 2 ^ (h + 1) + fill * (2 ^ (h + 1) - 1) =
      (x * 2 ^ h + fill * (2 ^ h - 1)) * 2 + fill := by
  have hp : 0 < 2 ^ h := by positivity
  rw [pow_succ, ← Nat.mul_assoc x (2 ^ h) 2]
  obtain rfl | rfl : fill = 0 ∨ fill = 1 := by omega
  · simp
  · simp only [Nat.one_mul]
    omega

theorem leftRun_succ_eq (cap fill h x : Nat) (hf : fill ≤ 1) :
    leftRun cap fill (h + 1) x = min (x * 2 ^ (h + 1) + fill * (2 ^ (h + 1) - 1)) cap := by
  induction h with
  | zero => norm_num [leftRun, leftStep]
  | succ h ih =>
    rw [leftRun, ih, leftStep, affine_double (h + 1) fill x hf]
    set a := x * 2 ^ (h + 1) + fill * (2 ^ (h + 1) - 1)
    by_cases hlow : a ≤ cap
    · rw [Nat.min_eq_left hlow]
    · rw [Nat.min_eq_right (show cap ≤ a by omega),
        Nat.min_eq_right (show cap ≤ cap * 2 + fill by omega),
        Nat.min_eq_right (show cap ≤ a * 2 + fill by omega)]

private theorem floor_filled_min (a d fill x : Nat) (ha : 0 < a) (hd : 2 ≤ d)
    (hf : fill ≤ 1) :
    min (x * d + fill * (d - 1)) (a * d - 2 + fill) / d = min x (a - 1) := by
  have ha' : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
  have hfac : a * d = (a - 1) * d + d := by
    calc
      a * d = (a - 1 + 1) * d := by rw [ha']
      _ = (a - 1) * d + d := by rw [Nat.add_mul, Nat.one_mul]
  have hfbd : fill * (d - 1) ≤ d - 1 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d - 1) hf
  by_cases hlow : x < a
  · have hprod := Nat.mul_le_mul_right d (show x ≤ a - 1 by omega)
    rw [Nat.min_eq_left (show x ≤ a - 1 by omega)]
    apply (Nat.div_eq_iff (show 0 < d by omega)).2
    constructor
    · exact Nat.le_min.2 ⟨by omega, by omega⟩
    · have hmin := Nat.min_le_left (x * d + fill * (d - 1)) (a * d - 2 + fill)
      omega
  · have hprod := Nat.mul_le_mul_right d (show a ≤ x by omega)
    rw [Nat.min_eq_right (show a * d - 2 + fill ≤ x * d + fill * (d - 1) by omega),
      Nat.min_eq_right (show a - 1 ≤ x by omega)]
    exact (Nat.div_eq_iff (show 0 < d by omega)).2 (by omega)

theorem leftRun_floor (k h fill x : Nat) (hh : 0 < h) (hf : fill ≤ 1) :
    leftRun (2 ^ (k + h) - 2 + fill) fill h x / 2 ^ h = min x (2 ^ k - 1) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have hd : 2 ≤ 2 ^ (h + 1) := by
    rw [pow_succ]
    have hp : 0 < 2 ^ h := by positivity
    omega
  change leftRun (2 ^ (k + (h + 1)) - 2 + fill) fill (h + 1) x / 2 ^ (h + 1) =
    min x (2 ^ k - 1)
  rw [leftRun_succ_eq _ _ _ _ hf, pow_add 2 k (h + 1)]
  exact floor_filled_min _ _ _ _ (by positivity) hd hf

private theorem rightStep_work (marker fill x : Nat) (hm : marker ≤ 1) (hf : fill ≤ 1) :
    rightStep marker fill x / 4 = (x / 4) / 2 := by
  rw [Nat.div_div_eq_div_mul]
  unfold rightStep
  omega

theorem rightRun_work (marker fill h x : Nat) (hm : marker ≤ 1) (hf : fill ≤ 1) :
    rightRun marker fill h x / 4 = (x / 2 ^ h) / 4 := by
  induction h with
  | zero => simp [rightRun]
  | succ h ih =>
    rw [rightRun, rightStep_work _ _ _ hm hf, ih, pow_succ]
    simp only [Nat.div_div_eq_div_mul]
    congr 1
    omega

theorem clamp_work (k h marker fill x : Nat) (hh : 0 < h) (hm : marker ≤ 1)
    (hf : fill ≤ 1) :
    rightRun marker fill h (leftRun (2 ^ (k + h) - 2 + fill) fill h x) / 4 =
      min x (2 ^ k - 1) / 4 := by
  rw [rightRun_work _ _ _ _ hm hf, leftRun_floor k h fill x hh hf]

def canonical (q : Nat) : Nat := 4 * q + 3

def normalizedPrefix (d h fill x : Nat) : Nat :=
  canonical (rightRun 1 fill h (leftRun (2 ^ (d + 2 + h) - 2 + fill) fill h x) / 4)

theorem normalizedPrefix_eq (d h fill x : Nat) (hh : 0 < h) (hf : fill ≤ 1) :
    normalizedPrefix d h fill x = canonical (min x (4 * 2 ^ d - 1) / 4) := by
  have hwidth : 2 ^ (d + 2) = 4 * 2 ^ d := by
    rw [pow_add]
    omega
  rw [normalizedPrefix, clamp_work (d + 2) h 1 fill x hh le_rfl hf, hwidth]

theorem normalizedPrefix_fixes (d h fill q : Nat) (hh : 0 < h) (hf : fill ≤ 1)
    (hq : q < 2 ^ d) : normalizedPrefix d h fill (canonical q) = canonical q := by
  rw [normalizedPrefix_eq d h fill _ hh hf, Nat.min_eq_left (show canonical q ≤ 4 * 2 ^ d - 1 by
    unfold canonical
    omega)]
  congr 1
  unfold canonical
  omega

theorem normalizedPrefix_image (d h fill y : Nat) (hh : 0 < h) (hf : fill ≤ 1) :
    (∃ x, x < 2 ^ (d + 2 + h) ∧ normalizedPrefix d h fill x = y) ↔
      ∃ q, q < 2 ^ d ∧ y = canonical q := by
  constructor
  · rintro ⟨x, _, rfl⟩
    rw [normalizedPrefix_eq d h fill x hh hf]
    refine ⟨min x (4 * 2 ^ d - 1) / 4, ?_, rfl⟩
    have hpos : 0 < 2 ^ d := by positivity
    have hle := Nat.min_le_right x (4 * 2 ^ d - 1)
    omega
  · rintro ⟨q, hq, rfl⟩
    refine ⟨canonical q, ?_, normalizedPrefix_fixes d h fill q hh hf hq⟩
    have hlo : canonical q < 2 ^ (d + 2) := by
      rw [pow_add, canonical]
      omega
    have hfactor : 1 ≤ 2 ^ h := Nat.succ_le_of_lt (by positivity)
    apply hlo.trans_le
    rw [pow_add 2 (d + 2) h]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ (d + 2)) hfactor

#print axioms leftStep_width
#print axioms leftRun_floor
#print axioms clamp_work
#print axioms normalizedPrefix_fixes
#print axioms normalizedPrefix_image

end PEqualNP.Research.FilledOrderedRankRetraction
