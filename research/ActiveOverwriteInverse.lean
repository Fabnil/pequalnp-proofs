import Mathlib

namespace PEqualNP.Research.ActiveOverwriteInverse

def forward (half : ℕ) (mode fresh control : Bool) (payload : ℕ) : ℕ :=
  let base := if control then 2 * half else 0
  if mode then
    if payload < half then
      if control then 2 * half - 1 else 0
    else
      base + 2 * (payload - half) + fresh.toNat
  else if payload < half then
    base + 2 * payload + fresh.toNat
  else if control then
    4 * half - 1
  else
    2 * half

def pullback (half : ℕ) (mode fresh : Bool) (threshold : ℕ) : ℕ :=
  if threshold = 0 then 0
  else if threshold = 2 * half then
    if mode then 3 * half else half
  else if threshold ≥ 4 * half then 4 * half
  else
    let base := if threshold < 2 * half then 0 else 2 * half
    let localThreshold := threshold - base
    base + (if mode then half else 0) + (localThreshold + (1 - fresh.toNat)) / 2

theorem pullback_spec (half payload threshold : ℕ) (mode fresh control : Bool)
    (positive : 0 < half) (validPayload : payload < 2 * half)
    (validThreshold : threshold ≤ 4 * half) :
    pullback half mode fresh threshold ≤ (if control then 2 * half else 0) + payload ↔
      threshold ≤ forward half mode fresh control payload := by
  cases mode <;> cases fresh <;> cases control <;>
    simp [pullback, forward, Bool.toNat] <;> split_ifs <;> omega

def roundedStep (fresh : Bool) (distance : ℕ) : ℕ :=
  (distance + (1 - fresh.toNat)) / 2

def roundedRun (fresh : List Bool) (distance : ℕ) : ℕ :=
  fresh.foldl (fun value bit => roundedStep bit value) distance

theorem roundedRun_lower (fresh : List Bool) (distance exponent : ℕ)
    (lower : 2 ^ (fresh.length + exponent) ≤ distance) :
    2 ^ exponent ≤ roundedRun fresh distance := by
  induction fresh generalizing distance with
  | nil =>
    simpa [roundedRun] using lower
  | cons bit rest inductionHypothesis =>
    change 2 ^ exponent ≤ roundedRun rest (roundedStep bit distance)
    apply inductionHypothesis
    simp only [List.length_cons] at lower
    rw [show rest.length + 1 + exponent = rest.length + exponent + 1 by omega,
      pow_succ] at lower
    cases bit <;> simp [roundedStep, Bool.toNat] <;> omega

theorem roundedRun_upper (fresh : List Bool) (distance exponent : ℕ)
    (upper : distance ≤ 2 ^ (fresh.length + exponent)) :
    roundedRun fresh distance ≤ 2 ^ exponent := by
  induction fresh generalizing distance with
  | nil =>
    simpa [roundedRun] using upper
  | cons bit rest inductionHypothesis =>
    change roundedRun rest (roundedStep bit distance) ≤ 2 ^ exponent
    apply inductionHypothesis
    simp only [List.length_cons] at upper
    rw [show rest.length + 1 + exponent = rest.length + exponent + 1 by omega,
      pow_succ] at upper
    cases bit <;> simp [roundedStep, Bool.toNat] <;> omega

theorem roundedRun_short_positive (fresh : List Bool) (distance width : ℕ)
    (short : fresh.length < width) (lower : 2 ^ (width - 1) ≤ distance) :
    0 < roundedRun fresh distance := by
  have exponentBound : fresh.length ≤ width - 1 := by omega
  have weaker : 2 ^ (fresh.length + 0) ≤ distance := by
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) lower
  have positive : 1 ≤ roundedRun fresh distance := by
    simpa using roundedRun_lower fresh distance 0 weaker
  omega

theorem roundedRun_at_width (fresh : List Bool) (distance width : ℕ)
    (length_eq : fresh.length = width) (upper : distance ≤ 2 ^ width) :
    roundedRun fresh distance ≤ 1 := by
  apply roundedRun_upper fresh distance 0
  simpa [length_eq] using upper

theorem roundedRun_zero (fresh : List Bool) : roundedRun fresh 0 = 0 := by
  induction fresh with
  | nil => rfl
  | cons bit rest inductionHypothesis =>
    cases bit <;> exact inductionHypothesis

theorem roundedRun_one (fresh : List Bool) :
    roundedRun fresh 1 = (if true ∈ fresh then 0 else 1) := by
  induction fresh with
  | nil => rfl
  | cons bit rest inductionHypothesis =>
    cases bit
    · change roundedRun rest 1 = (if true ∈ false :: rest then 0 else 1)
      simpa using inductionHypothesis
    · change roundedRun rest 0 = (if true ∈ true :: rest then 0 else 1)
      simp [roundedRun_zero]

end PEqualNP.Research.ActiveOverwriteInverse

#print axioms PEqualNP.Research.ActiveOverwriteInverse.pullback_spec
#print axioms PEqualNP.Research.ActiveOverwriteInverse.roundedRun_short_positive
#print axioms PEqualNP.Research.ActiveOverwriteInverse.roundedRun_at_width
#print axioms PEqualNP.Research.ActiveOverwriteInverse.roundedRun_one
