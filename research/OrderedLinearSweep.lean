import Mathlib

namespace PEqualNP.Research.OrderedLinearSweep

abbrev Small (b : ℕ) := Fin (b + 1)
abbrev Large (b : ℕ) := Fin (2 * b + 1)

inductive Move
  | nextInput
  | nextOutput
  | liftOutput
  | idle
  deriving DecidableEq

def letter {b : ℕ} : Move → Large b → Large b
  | .nextInput, x => ⟨if b < x.val then x.val - 1 else x.val, by split <;> omega⟩
  | .nextOutput, x => ⟨if x.val ≤ b then x.val - 1 else x.val, by split <;> omega⟩
  | .liftOutput, x => ⟨min (x.val + 1) (2 * b), by omega⟩
  | .idle, x => x

theorem letter_monotone (b : ℕ) (op : Move) : Monotone (letter (b := b) op) := by
  intro x y order
  apply Fin.le_iff_val_le_val.mpr
  have ordered := Fin.le_iff_val_le_val.mp order
  cases op <;> simp only [letter]
  · split_ifs <;> omega
  · split_ifs <;> omega
  · omega
  · exact ordered

def run {b : ℕ} : List Move → Large b → Large b
  | [], x => x
  | op :: word, x => run word (letter op x)

theorem run_append {b : ℕ} (w₁ w₂ : List Move) (x : Large b) :
    run (w₁ ++ w₂) x = run w₂ (run w₁ x) := by
  induction w₁ generalizing x with
  | nil => rfl
  | cons op w₁ ih => simpa only [List.cons_append, run] using ih (letter op x)

theorem nextOutput_repeat {b : ℕ} (k : ℕ) (x : Large b) :
    (run (List.replicate k .nextOutput) x).val =
      if x.val ≤ b then x.val - k else x.val := by
  induction k generalizing x with
  | zero => simp [run]
  | succ k ih =>
    rw [List.replicate_succ, run, ih]
    simp only [letter]
    split_ifs <;> omega

theorem liftOutput_repeat {b : ℕ} (k : ℕ) (x : Large b) :
    (run (List.replicate k .liftOutput) x).val = min (x.val + k) (2 * b) := by
  induction k generalizing x with
  | zero => simpa [run] using (min_eq_left (show x.val ≤ 2 * b by omega)).symm
  | succ k ih =>
    rw [List.replicate_succ, run, ih]
    simp only [letter]
    omega

theorem idle_repeat {b : ℕ} (k : ℕ) (x : Large b) :
    run (List.replicate k .idle) x = x := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ, run, letter] using ih

def encode {b : ℕ} (x : Small b) : Large b := ⟨b + x.val, by omega⟩

def sweep (f : ℕ → ℕ) : ℕ → List Move
  | 0 => []
  | i + 1 => sweep f i ++ List.replicate (f (i + 1) - f i) .nextOutput ++ [.nextInput]

theorem sweep_length (f : ℕ → ℕ) (mono : Monotone f) (i : ℕ) :
    (sweep f i).length = i + (f i - f 0) := by
  induction i with
  | zero => simp [sweep]
  | succ i ih =>
    simp only [sweep, List.length_append, List.length_replicate, List.length_singleton, ih]
    have first := mono (Nat.zero_le i)
    have step : f i ≤ f (i + 1) := mono (Nat.le_succ i)
    omega

theorem sweep_value {b : ℕ} (f : ℕ → ℕ) (mono : Monotone f)
    (bounded : ∀ i ≤ b, f i ≤ b) (i : ℕ) (inside : i ≤ b) (x : Small b) :
    (run (sweep f i) (encode x)).val =
      if x.val ≤ i then b - (f i - f x.val) else b + x.val - i := by
  induction i with
  | zero =>
    simp only [sweep, run, encode]
    split_ifs with first
    · have zero : x.val = 0 := by omega
      rw [zero]
      omega
    · omega
  | succ i ih =>
    simp only [sweep, run_append, run, letter]
    rw [nextOutput_repeat, ih (by omega)]
    have step : f i ≤ f (i + 1) := mono (Nat.le_succ i)
    have last : f (i + 1) ≤ b := bounded (i + 1) inside
    by_cases processed : x.val ≤ i
    · have previous := mono processed
      simp only [ite_eq_left processed, ite_eq_left (show x.val ≤ i + 1 by omega)]
      split_ifs <;> omega
    · have rightSide : b < b + x.val - i := by omega
      simp only [ite_eq_right processed, ite_eq_right (not_le_of_gt rightSide), ite_eq_left rightSide]
      by_cases moved : x.val ≤ i + 1
      · have nextSource : x.val = i + 1 := by omega
        simp [nextSource]
        omega
      · simp only [ite_eq_right moved]
        omega

def indexMap {b : ℕ} (f : Small b → Small b) (i : ℕ) : ℕ :=
  (f ⟨min i b, by omega⟩).val

theorem indexMap_monotone {b : ℕ} (f : Small b → Small b) (mono : Monotone f) :
    Monotone (indexMap f) := by
  intro i j ordered
  apply Fin.le_iff_val_le_val.mp (mono ?_)
  exact min_le_min_right b ordered

def compile {b : ℕ} (f : Small b → Small b) : List Move :=
  sweep (indexMap f) b ++ List.replicate (indexMap f b) .liftOutput

theorem compile_length {b : ℕ} (f : Small b → Small b) (mono : Monotone f) :
    (compile f).length ≤ 3 * b := by
  simp only [compile, List.length_append, List.length_replicate, sweep_length _ (indexMap_monotone f mono)]
  have last : indexMap f b ≤ b := by unfold indexMap; omega
  omega

theorem compile_correct {b : ℕ} (f : Small b → Small b) (mono : Monotone f) (x : Small b) :
    run (compile f) (encode x) = encode (f x) := by
  apply Fin.ext
  simp only [compile, run_append, liftOutput_repeat]
  have bound : ∀ i ≤ b, indexMap f i ≤ b := by intro i hi; unfold indexMap; omega
  rw [sweep_value (indexMap f) (indexMap_monotone f mono) bound b (Nat.le_refl b)]
  have inside : x.val ≤ b := by omega
  have ordered := indexMap_monotone f mono inside
  have atX : indexMap f x.val = (f x).val := by simp [indexMap, min_eq_left inside]
  have last := bound b (Nat.le_refl b)
  simp only [ite_eq_left inside, encode]
  rw [← atX]
  omega

def padded {b : ℕ} (padding : ℕ) (f : Small b → Small b) : List Move :=
  compile f ++ List.replicate (padding - (compile f).length) .idle

theorem padded_length {b : ℕ} (padding : ℕ) (room : 3 * b ≤ padding)
    (f : Small b → Small b) (mono : Monotone f) : (padded padding f).length = padding := by
  have fits := compile_length f mono
  simp only [padded, List.length_append, List.length_replicate]
  omega

theorem padded_correct {b : ℕ} (padding : ℕ) (f : Small b → Small b)
    (mono : Monotone f) (x : Small b) : run (padded padding f) (encode x) = encode (f x) := by
  rw [padded, run_append, idle_repeat, compile_correct f mono]

def shiftLeft : ℕ → List Move
  | 0 => []
  | k + 1 => .nextOutput :: .nextInput :: shiftLeft k

theorem shiftLeft_value {b : ℕ} (k : ℕ) (x : Large b) :
    (run (shiftLeft k) x).val = x.val - k := by
  induction k generalizing x with
  | zero => simp [shiftLeft, run]
  | succ k ih =>
    rw [shiftLeft, run, run, ih]
    simp only [letter]
    split_ifs <;> omega

theorem shiftLeft_length (k : ℕ) : (shiftLeft k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shiftLeft, List.length_cons, ih]; omega

def align (b : ℕ) : List Move := shiftLeft b ++ List.replicate b .liftOutput

theorem align_length (b : ℕ) : (align b).length = 3 * b := by
  simp only [align, List.length_append, shiftLeft_length, List.length_replicate]
  omega

theorem align_value {b : ℕ} (x : Large b) : (run (align b) x).val = max x.val b := by
  rw [align, run_append, liftOutput_repeat, shiftLeft_value]
  have inside := x.isLt
  omega

end PEqualNP.Research.OrderedLinearSweep

#print axioms PEqualNP.Research.OrderedLinearSweep.letter_monotone
#print axioms PEqualNP.Research.OrderedLinearSweep.sweep_length
#print axioms PEqualNP.Research.OrderedLinearSweep.sweep_value
#print axioms PEqualNP.Research.OrderedLinearSweep.compile_length
#print axioms PEqualNP.Research.OrderedLinearSweep.compile_correct
#print axioms PEqualNP.Research.OrderedLinearSweep.padded_length
#print axioms PEqualNP.Research.OrderedLinearSweep.padded_correct
#print axioms PEqualNP.Research.OrderedLinearSweep.align_length
#print axioms PEqualNP.Research.OrderedLinearSweep.align_value
