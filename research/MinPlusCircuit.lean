import Mathlib.Basic.Real.Basic

namespace PEqualNP.ResolutionCover.MinPlus

/-- Every operand reference points to a strictly earlier gate. -/
inductive Gate (V : Type) (j : ℕ) where
  | input (v : V)
  | constant (n : ℕ)
  | minimum (l r : Fin j)
  | add (l r : Fin j)

structure Circuit (V : Type) (s : ℕ) where
  gates : (g : Fin s) → Gate V g.val
  output : Fin s

variable {V : Type} {s : ℕ}

def child (g : Fin s) (a : Fin g.val) : Fin s :=
  ⟨a.val, a.isLt.trans g.isLt⟩

theorem child_lt (g : Fin s) (a : Fin g.val) : (child g a).val < g.val :=
  a.isLt

noncomputable def Circuit.eval (C : Circuit V s) (x : V → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input v => x v
  | .constant n => (n : ℝ)
  | .minimum l r => min (C.eval x (child g l)) (C.eval x (child g r))
  | .add l r => C.eval x (child g l) + C.eval x (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

def Circuit.BoundedConstants (C : Circuit V s) (q : ℕ) : Prop :=
  ∀ (g : Fin s) (n : ℕ), C.gates g = .constant n → n ≤ q

theorem Circuit.eval_nonneg (C : Circuit V s) (x : V → ℝ) (nonneg : ∀ v, 0 ≤ x v)
    (g : Fin s) : 0 ≤ C.eval x g := by
  cases gate : C.gates g with
  | input v =>
    rw [Circuit.eval, gate]
    exact nonneg v
  | constant n =>
    rw [Circuit.eval, gate]
    exact Nat.cast_nonneg n
  | minimum l r =>
    rw [Circuit.eval, gate]
    exact le_min (C.eval_nonneg x nonneg (child g l)) (C.eval_nonneg x nonneg (child g r))
  | add l r =>
    rw [Circuit.eval, gate]
    exact add_nonneg (C.eval_nonneg x nonneg (child g l)) (C.eval_nonneg x nonneg (child g r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- Cap the constants while keeping every wire and the gate count. -/
def Circuit.capConstants (C : Circuit V s) (q : ℕ) : Circuit V s where
  gates g := match C.gates g with
    | .constant n => .constant (min q n)
    | gate => gate
  output := C.output

private theorem capped_sum_le {q a b : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min q (a+b) ≤ min q a + min q b := by
  by_cases aSmall : a ≤ q
  · by_cases bSmall : b ≤ q
    · rw [min_eq_right aSmall, min_eq_right bSmall]
      exact min_le_right _ _
    · rw [min_eq_left (le_of_not_ge bSmall)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min hq ha))
  · rw [min_eq_left (le_of_not_ge aSmall)]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min hq hb))

/-- The replacement preserves outputs below the cap and keeps larger outputs above it. -/
theorem capConstants_eval_bounds (C : Circuit V s) (q : ℕ)
    (x : V → ℝ) (nonneg : ∀ v, 0 ≤ x v) (g : Fin s) :
    min (q : ℝ) (C.eval x g) ≤ (C.capConstants q).eval x g ∧
    (C.capConstants q).eval x g ≤ C.eval x g := by
  rw [Circuit.eval.eq_def (C.capConstants q) x g, Circuit.eval.eq_def C x g]
  cases gate : C.gates g with
  | input v =>
    simp only [Circuit.capConstants, gate]
    exact ⟨min_le_right _ _, le_rfl⟩
  | constant n =>
    simp only [Circuit.capConstants, gate, Nat.cast_min]
    exact ⟨le_rfl, min_le_right _ _⟩
  | minimum l r =>
    simp only [Circuit.capConstants, gate]
    have hl := capConstants_eval_bounds C q x nonneg (child g l)
    have hr := capConstants_eval_bounds C q x nonneg (child g r)
    exact ⟨le_min ((min_le_min le_rfl (min_le_left _ _)).trans hl.1)
      ((min_le_min le_rfl (min_le_right _ _)).trans hr.1), min_le_min hl.2 hr.2⟩
  | add l r =>
    simp only [Circuit.capConstants, gate]
    have hl := capConstants_eval_bounds C q x nonneg (child g l)
    have hr := capConstants_eval_bounds C q x nonneg (child g r)
    have capped := capped_sum_le (Nat.cast_nonneg q)
      (C.eval_nonneg x nonneg (child g l)) (C.eval_nonneg x nonneg (child g r))
    exact ⟨capped.trans (add_le_add hl.1 hr.1), add_le_add hl.2 hr.2⟩
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem Circuit.capConstants_bounded (C : Circuit V s) (q : ℕ) :
    (C.capConstants q).BoundedConstants q := by
  intro g n isConstant
  cases gate : C.gates g with
  | input v => simp [Circuit.capConstants, gate] at isConstant
  | constant k =>
    have value : min q k = n := Gate.constant.inj (by simpa only
      [Circuit.capConstants, gate] using isConstant)
    exact value ▸ min_le_left q k
  | minimum l r => simp [Circuit.capConstants, gate] at isConstant
  | add l r => simp [Circuit.capConstants, gate] at isConstant

/-- A bounded replacement circuit agrees on every nonnegative input at which
the original output is at most the chosen bound. -/
theorem exists_bounded_of_range (C : Circuit V s) (q : ℕ) :
    ∃ D : Circuit V s, D.output = C.output ∧ D.BoundedConstants q ∧
      ∀ x : V → ℝ, (∀ v, 0 ≤ x v) → C.eval x C.output ≤ (q : ℝ) →
        D.eval x D.output = C.eval x C.output := by
  refine ⟨C.capConstants q, rfl, C.capConstants_bounded q, ?_⟩
  intro x nonneg inRange
  have bounds := capConstants_eval_bounds C q x nonneg C.output
  exact bounds.2.antisymm (by simpa only [min_eq_right inRange] using bounds.1)

end PEqualNP.ResolutionCover.MinPlus
