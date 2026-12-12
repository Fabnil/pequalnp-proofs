import Mathlib

namespace PEqualNP.Research.UpwardOffsetFactorization

/-- One ordered elementary move, raising only the designated state. -/
def letter (site x : ℕ) : ℕ := if x = site then x + 1 else x

theorem letter_mono (site : ℕ) : Monotone (letter site) := by
  intro x y ordered
  rcases ordered.eq_or_lt with rfl | strict
  · exact le_rfl
  · unfold letter
    split <;> split <;> omega

def run (word : List ℕ) (x : ℕ) : ℕ :=
  word.foldl (fun y site => letter site y) x

theorem run_append (a b : List ℕ) (x : ℕ) :
    run (a ++ b) x = run b (run a x) := by
  simp only [run, List.foldl_append]

def rise (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => rise a n ++ [a + n]

theorem rise_length (a n : ℕ) : (rise a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rise, ih]

theorem rise_below (a n x : ℕ) (below : x < a) : run (rise a n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rise, run_append, ih]
    have different : x ≠ a + n := by omega
    simp [run, letter, different]

theorem rise_above (a n x : ℕ) (above : a + n ≤ x) : run (rise a n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rise, run_append, ih (by omega)]
    have different : x ≠ a + n := by omega
    simp [run, letter, different]

theorem rise_inside (a n x : ℕ) (lo : a ≤ x) (hi : x ≤ a + n) :
    run (rise a n) x = a + n := by
  induction n with
  | zero => change x = a + 0; omega
  | succ n ih =>
    by_cases inside : x ≤ a + n
    · rw [rise, run_append, ih inside]
      simp [run, letter, Nat.add_assoc]
    · have equal : x = a + (n + 1) := by omega
      rw [equal, rise_above _ _ _ le_rfl]

/-- Process the inputs in descending order, moving them into the next block. -/
def compile (base block : ℕ) (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
      rise (base + n) (base + block + f n - (base + n)) ++ compile base block f n

theorem compile_preserves_above (base block : ℕ) (f : ℕ → ℕ) (n x : ℕ)
    (targets : ∀ j < n, base + block + f j ≤ x) (sources : base + n ≤ x) :
    run (compile base block f n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [compile, run_append, rise_above]
    · exact ih (fun j inside => targets j (by omega)) (by omega)
    · have target := targets n (by omega)
      omega

/-- Starting at the offset code of a source, the fixed word reaches its
new code one whole block later. The same word works for every source. -/
theorem compile_offset (base block n : ℕ) (f : ℕ → ℕ)
    (ordered : Monotone f) (fit : n ≤ block) :
    ∀ j < n, run (compile base block f n) (base + j) = base + block + f j := by
  induction n with
  | zero => intro j inside; omega
  | succ n ih =>
    intro j inside
    have target : base + n ≤ base + block + f n := by omega
    by_cases earlier : j < n
    · rw [compile, run_append, rise_below _ _ _ (by omega)]
      exact ih (by omega) j earlier
    · have equal : j = n := by omega
      subst j
      rw [compile, run_append, rise_inside _ _ _ le_rfl (by omega)]
      rw [show base + n + (base + block + f n - (base + n)) =
        base + block + f n by omega]
      apply compile_preserves_above
      · intro j inside
        exact Nat.add_le_add_left (ordered inside.le) _
      · exact target

theorem compile_length_le (base block n : ℕ) (f : ℕ → ℕ)
    (bounds : ∀ j < n, f j < block) :
    (compile base block f n).length ≤ n * (2 * block) := by
  induction n with
  | zero => simp [compile]
  | succ n ih =>
    have rest := ih (fun j inside => bounds j (by omega))
    have last := bounds n (by omega)
    simp only [compile, List.length_append, rise_length]
    rw [Nat.succ_mul n (2 * block)]
    omega

end PEqualNP.Research.UpwardOffsetFactorization

#print axioms PEqualNP.Research.UpwardOffsetFactorization.letter_mono
#print axioms PEqualNP.Research.UpwardOffsetFactorization.rise_inside
#print axioms PEqualNP.Research.UpwardOffsetFactorization.compile_offset
#print axioms PEqualNP.Research.UpwardOffsetFactorization.compile_length_le

