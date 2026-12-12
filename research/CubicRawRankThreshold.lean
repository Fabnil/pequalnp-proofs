import Mathlib

namespace PEqualNP.Research.CubicRawRankThreshold

def upperStep (M V : ℕ) : ℕ := if 2 * M ≤ V then V - M else V / 2

theorem upper_iter_low (M V p : ℕ) (hV : V < 2 * M) :
    (upperStep M)^[p] V = V / 2 ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih]
    have h : V / 2 ^ p < 2 * M := lt_of_le_of_lt (Nat.div_le_self _ _) hV
    simp [upperStep, not_le.mpr h, Nat.div_div_eq_div_mul, pow_succ]

theorem upper_before_final_middle (p V : ℕ)
    (lo : 2 * 2 ^ p ≤ V) (hi : V < 3 * 2 ^ p) :
    (upperStep (2 ^ p))^[p + 1] V = 1 := by
  rw [Function.iterate_succ_apply, show upperStep (2 ^ p) V = V - 2 ^ p by
    simp [upperStep, lo]]
  have h : V - 2 ^ p < 2 * 2 ^ p := by omega
  rw [upper_iter_low _ _ _ h]
  apply (Nat.div_eq_iff (by positivity : 0 < 2 ^ p)).2
  omega

theorem upper_after_high (p V : ℕ) (lo : 3 * 2 ^ p ≤ V) (hi : V < 4 * 2 ^ p) :
    (upperStep (2 ^ p))^[p + 2] V = 1 := by
  rw [Function.iterate_succ_apply, upper_before_final_middle]
  all_goals
    simp [upperStep, show 2 * 2 ^ p ≤ V by omega]
    omega

theorem upper_before_final_low (p V : ℕ) (hi : V < 2 * 2 ^ p) :
    (upperStep (2 ^ p))^[p + 1] V = 0 := by
  rw [upper_iter_low _ _ _ hi, pow_succ, Nat.mul_comm]
  exact Nat.div_eq_of_lt hi

def lateCarry (sign a b : Bool) : Bool := if sign then a && b else a || b

def lateBridge (half t : ℕ) (sign a b : Bool) : ℕ :=
  2 * half * (lateCarry sign a b).toNat + half * (a ^^ b ^^ !sign).toNat +
    if b == sign then t / 2 else if sign then half - 1 else 0

theorem negative_from_below (half t : ℕ) (b : Bool) (ht : t < 2 * half) :
    let x := lateBridge half t true false b
    x = half - 1 ∨ half ≤ x ∧ x < 2 * half := by
  cases b
  · exact Or.inl (by simp [lateBridge, lateCarry])
  · right
    simp [lateBridge, lateCarry]
    omega

theorem positive_from_below_after_one (half t : ℕ) :
    lateBridge half t false false true = 2 * half := by
  simp [lateBridge, lateCarry]

theorem positive_from_below (half t : ℕ) (b : Bool) (ht : t < 2 * half) :
    half ≤ lateBridge half t false false b ∧ lateBridge half t false false b ≤ 2 * half := by
  cases b <;> simp [lateBridge, lateCarry] <;> omega

theorem positive_inactive_bridge (half t : ℕ) :
    lateBridge half t false true true = 3 * half := by
  simp [lateBridge, lateCarry]
  omega

theorem negative_inactive_bridge (half t : ℕ) (h : 0 < half) :
    lateBridge half t true true false = 2 * half - 1 := by
  simp [lateBridge, lateCarry]
  omega

theorem positive_active_bridge (half t : ℕ) :
    lateBridge half t false true false = 2 * half + t / 2 := by
  simp [lateBridge, lateCarry]

theorem negative_active_bridge (half t : ℕ) :
    lateBridge half t true true true = 2 * half + t / 2 := by
  simp [lateBridge, lateCarry]

def earlyCarry (sign c a : Bool) : Bool := (a ^^ sign) && c

theorem pending_early (sign : Bool) (n : ℕ) :
    (List.replicate n (!sign)).foldl (earlyCarry sign) true = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have h : earlyCarry sign true (!sign) = true := by cases sign <;> rfl
    rw [h, ih]

theorem pending_late (sign : Bool) (n : ℕ) :
    (List.replicate n sign).foldl (fun b a => lateCarry sign a b) (!sign) = !sign := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have h : lateCarry sign sign (!sign) = !sign := by cases sign <;> rfl
    rw [h, ih]

theorem late_positive_zero_iff (digits : List Bool) (b : Bool) :
    digits.foldl (fun b a => lateCarry false a b) b = false ↔
      b = false ∧ ∀ a ∈ digits, a = false := by
  induction digits generalizing b with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih]
    cases a <;> cases b <;> simp [lateCarry]

theorem late_negative_one_iff (digits : List Bool) (b : Bool) :
    digits.foldl (fun b a => lateCarry true a b) b = true ↔
      b = true ∧ ∀ a ∈ digits, a = true := by
  induction digits generalizing b with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih]
    cases a <;> cases b <;> simp [lateCarry]

/-- Full digit-carry endpoint at the first positive update beyond the compact code. -/
theorem positive_overflow (half t lowDigits highDigits : ℕ) :
    let c := (List.replicate lowDigits true).foldl (earlyCarry false) true
    let b := (List.replicate highDigits false).foldl (fun b a => lateCarry false a b) c
    lateBridge half t false true b = 3 * half := by
  dsimp
  rw [show (List.replicate lowDigits true).foldl (earlyCarry false) true = true from
    pending_early false lowDigits]
  rw [show (List.replicate highDigits false).foldl (fun b a => lateCarry false a b) true = true from
    pending_late false highDigits]
  exact positive_inactive_bridge half t

/-- Full digit-carry endpoint at the first negative update below the compact code. -/
theorem negative_underflow (half t lowDigits highDigits : ℕ) (h : 0 < half) :
    let c := (List.replicate lowDigits false).foldl (earlyCarry true) true
    let b := (List.replicate highDigits true).foldl (fun b a => lateCarry true a b) (!c)
    lateBridge half t true true b = 2 * half - 1 := by
  dsimp
  rw [show (List.replicate lowDigits false).foldl (earlyCarry true) true = true from
    pending_early true lowDigits]
  rw [show (List.replicate highDigits true).foldl (fun b a => lateCarry true a b) (!true) = !true from
    pending_late true highDigits]
  exact negative_inactive_bridge half t h

def clockCorrections (a b sign : Bool) : Bool × Bool :=
  (((! (a ^^ b)) && sign) ^^ (a && b),
   ((! (a ^^ b)) && sign) ^^ (!a && !b))

theorem clock_correction_table (a b sign : Bool) : clockCorrections a b sign =
    if !a && !b then (sign, !sign) else if a && b then (!sign, sign) else (false, false) := by
  cases a <;> cases b <;> cases sign <;> rfl

def forcePad (c mode invert : Bool) : Bool := if invert then mode else c

theorem correction_overrides (a b writerSign c : Bool) :
    let corrections := clockCorrections a b writerSign
    let updated := forcePad (forcePad c false corrections.1) true corrections.2
    updated = if !a && !b then !writerSign else if a && b then writerSign else c := by
  cases a <;> cases b <;> cases writerSign <;> cases c <;> rfl

def driftStep : Option ℕ → Option ℕ
  | some (u + 1) => some u
  | _ => none

theorem drift_iters (n u : ℕ) :
    driftStep^[n] (some u) = if n ≤ u then some (u - n) else none := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : n + 1 ≤ u
    · simp only [show n ≤ u by omega, ite_true, h]
      rw [show u - n = (u - (n + 1)) + 1 by omega]
      rfl
    · simp only [h, ite_false]
      by_cases h' : n ≤ u
      · simp only [h', ite_true, show u - n = 0 by omega]
        rfl
      · simp only [h', ite_false]
        rfl

def rampStep (U : ℕ) : Option ℕ → Option ℕ
  | some u => if u + 1 < U then some (u + 1) else none
  | none => none

theorem ramp_iters (U n u : ℕ) (hu : u < U) :
    (rampStep U)^[n] (some u) = if u + n < U then some (u + n) else none := by
  induction n with
  | zero => simp [hu]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : u + n < U
    · simp only [h, ite_true]
      rfl
    · simp only [h, ite_false, show ¬ u + (n + 1) < U by omega]
      rfl

theorem same_length_ramp (U : ℕ) (hU : 3 < U) :
    (rampStep U)^[U - 3] (some 3) = none ∧
      (rampStep U)^[U - 3] (some 1) = some (U - 2) := by
  rw [ramp_iters _ _ _ hU, ramp_iters _ _ _ (by omega : 1 < U)]
  simp only [show ¬ 3 + (U - 3) < U by omega, ite_false,
    show 1 + (U - 3) < U by omega, ite_true, true_and, Option.some.injEq]
  omega

theorem range_exact_two {α β : Type*} (f : α → β) (low high : α)
    (h : ∀ x, f x = f low ∨ f x = f high) : Set.range f = {f low, f high} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    simpa using h x
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨low, rfl⟩
    · exact ⟨high, rfl⟩

end PEqualNP.Research.CubicRawRankThreshold

#print axioms PEqualNP.Research.CubicRawRankThreshold.upper_iter_low
#print axioms PEqualNP.Research.CubicRawRankThreshold.upper_before_final_middle
#print axioms PEqualNP.Research.CubicRawRankThreshold.upper_after_high
#print axioms PEqualNP.Research.CubicRawRankThreshold.upper_before_final_low
#print axioms PEqualNP.Research.CubicRawRankThreshold.negative_from_below
#print axioms PEqualNP.Research.CubicRawRankThreshold.positive_from_below_after_one
#print axioms PEqualNP.Research.CubicRawRankThreshold.positive_from_below
#print axioms PEqualNP.Research.CubicRawRankThreshold.positive_active_bridge
#print axioms PEqualNP.Research.CubicRawRankThreshold.negative_active_bridge
#print axioms PEqualNP.Research.CubicRawRankThreshold.late_positive_zero_iff
#print axioms PEqualNP.Research.CubicRawRankThreshold.late_negative_one_iff
#print axioms PEqualNP.Research.CubicRawRankThreshold.positive_overflow
#print axioms PEqualNP.Research.CubicRawRankThreshold.negative_underflow
#print axioms PEqualNP.Research.CubicRawRankThreshold.clock_correction_table
#print axioms PEqualNP.Research.CubicRawRankThreshold.correction_overrides
#print axioms PEqualNP.Research.CubicRawRankThreshold.drift_iters
#print axioms PEqualNP.Research.CubicRawRankThreshold.same_length_ramp
#print axioms PEqualNP.Research.CubicRawRankThreshold.range_exact_two
