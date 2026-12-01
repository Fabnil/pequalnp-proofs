import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

namespace PEqualNP.GlobalSchaeferTime

/-- A balanced binary tree whose leaves sample designated input bits. -/
inductive AndTree (α : Type*) : ℕ → Type _
  | leaf : α → AndTree α 0
  | branch {depth : ℕ} : AndTree α depth → AndTree α depth → AndTree α (depth + 1)

namespace AndTree

variable {α : Type*}

def eval (sample : α → Bool) : {d : ℕ} → AndTree α d → Bool
  | _, leaf a => sample a
  | _, branch l r => eval sample l && eval sample r

/-- Each internal node advances one level per step. Its initial bit is false. -/
def signal (sample : ℕ → α → Bool) : {d : ℕ} → AndTree α d → ℕ → Bool
  | _, leaf a, t => sample t a
  | _, branch _ _, 0 => false
  | _, branch l r, t + 1 => signal sample l t && signal sample r t

theorem signal_at_latency (sample : ℕ → α → Bool) {d : ℕ}
    (tree : AndTree α d) (t : ℕ) : signal sample tree (t + d) = eval (sample t) tree := by
  induction tree with
  | leaf a => rfl
  | @branch d l r hl hr =>
    change (signal sample l (t + d) && signal sample r (t + d)) =
      (eval (sample t) l && eval (sample t) r)
    rw [hl, hr]

theorem signal_before_latency (sample : ℕ → α → Bool) {d : ℕ}
    (tree : AndTree α d) {t : ℕ} (earlier : t < d) : signal sample tree t = false := by
  induction tree generalizing t with
  | leaf _ => exact (Nat.not_lt_zero t earlier).elim
  | @branch d l r hl _ =>
    cases t with
    | zero => rfl
    | succ t =>
      change (signal sample l t && signal sample r t) = false
      rw [hl (Nat.lt_of_succ_lt_succ earlier)]
      rfl

/-- With zero starting inputs, a first step leaves all internal nodes zero. -/
theorem signal_first_step_zero (sample : ℕ → α → Bool)
    (inputZero : ∀ a, sample 0 a = false) {d : ℕ} (tree : AndTree α (d + 1)) :
    signal sample tree 1 = false := by
  have init : ∀ {d} (node : AndTree α d), signal sample node 0 = false := by
    intro d node
    cases node with
    | leaf a => exact inputZero a
    | branch _ _ => rfl
  cases tree with
  | branch l r =>
    change (signal sample l 0 && signal sample r 0) = false
    rw [init l]
    rfl

end AndTree
end PEqualNP.GlobalSchaeferTime
