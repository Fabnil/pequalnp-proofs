import Mathlib.Analysis.Convex.Function
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace PEqualNP.ResolutionCover.AdaptiveBinaryQueries

variable {V : Type} {s : ℕ} {U : Fin s → Type}

/-- The raw inputs range coordinatewise from one to two. -/
def weightBox (V : Type) : Set (V → ℝ) :=
  Set.Icc (fun _ => 1) (fun _ => 2)

noncomputable def midpoint (w : V → ℝ) : V → ℝ := fun i => (1+w i)/2

/-- An adaptive query sees only the scalar answers of strictly earlier
queries. The coordinates of an oracle's argument may depend on its index. -/
structure Program (V : Type) (s : ℕ) (U : Fin s → Type) where
  query : (g : Fin s) → (Fin g.val → ℝ) → (V → ℝ) → (U g → ℝ)
  oracle : (g : Fin s) → (U g → ℝ) → ℝ
  query_mono : ∀ (g : Fin s) {a b : Fin g.val → ℝ} {w z : V → ℝ},
    a ≤ b → w ≤ z → query g a w ≤ query g b z
  query_convex : ∀ g h i, ConvexOn ℝ (weightBox V) (fun w => query g h w i)
  oracle_mono : ∀ g, Monotone (oracle g)

private def earlier (g : Fin s) (i : Fin g.val) : Fin s :=
  ⟨i.val,i.isLt.trans g.isLt⟩

private theorem earlier_lt (g : Fin s) (i : Fin g.val) : (earlier g i).val < g.val :=
  i.isLt

def Program.eval (P : Program V s U) (w : V → ℝ) (g : Fin s) : ℝ :=
  P.oracle g (P.query g (fun i => P.eval w (earlier g i)) w)
termination_by g.val
decreasing_by exact earlier_lt _ _

def Program.history (P : Program V s U) (w : V → ℝ) (g : Fin s) : Fin g.val → ℝ :=
  fun i => P.eval w (earlier g i)

def Program.arguments (P : Program V s U) (w : V → ℝ) (g : Fin s) : U g → ℝ :=
  P.query g (P.history w g) w

theorem Program.eval_eq (P : Program V s U) (w : V → ℝ) (g : Fin s) :
    P.eval w g = P.oracle g (P.arguments w g) := by
  rw [Program.eval]
  rfl

theorem Program.eval_mono (P : Program V s U) {w z : V → ℝ} (ordered : w ≤ z) (g : Fin s) :
    P.eval w g ≤ P.eval z g := by
  rw [P.eval_eq, P.eval_eq]
  apply P.oracle_mono g
  apply P.query_mono g ?_ ordered
  intro i
  exact P.eval_mono ordered (earlier g i)
termination_by g.val
decreasing_by exact earlier_lt _ _

private theorem blend_midpoint (z : V → ℝ) :
    (1/2:ℝ) • (fun _ : V => (1:ℝ)) + (1/2:ℝ) • z = midpoint z := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, midpoint]
  linarith

/-- With a fixed history, a one-versus-two difference between two midpoint
queries forces the query at the upper corner to be at least three. -/
theorem Program.frozen_top_ge_three (P : Program V s U) (g : Fin s)
    (h : Fin g.val → ℝ) (i : U g) {w z : V → ℝ}
    (wBox : w ∈ weightBox V) (zBox : z ∈ weightBox V)
    (one : P.query g h (midpoint w) i = 1)
    (two : P.query g h (midpoint z) i = 2) :
    3 ≤ P.query g h (fun _ => 2) i := by
  have bottomBox : (fun _ : V => (1:ℝ)) ∈ weightBox V := by
    refine ⟨le_rfl,?_⟩
    intro j
    norm_num
  have bottomMid : (fun _ : V => (1:ℝ)) ≤ midpoint w := by
    intro j
    have lo : 1 ≤ w j := wBox.1 j
    dsimp [midpoint]
    linarith only [lo]
  have bottom := P.query_mono g (a:=h) le_rfl bottomMid i
  have top := P.query_mono g (a:=h) le_rfl zBox.2 i
  have halfNonneg : (0:ℝ) ≤ 1/2 := by norm_num
  have halfTotal : (1/2:ℝ)+1/2=1 := by norm_num
  have convex := (P.query_convex g h i).2 bottomBox zBox halfNonneg halfNonneg halfTotal
  rw [blend_midpoint] at convex
  simp only [smul_eq_mul] at convex
  linarith only [one, two, bottom, top, convex]

private theorem Program.top_ge_three_of_values (P : Program V s U) (g : Fin s) (i : U g)
    {w z : V → ℝ} (wBox : w ∈ weightBox V) (zBox : z ∈ weightBox V)
    (past : P.history (midpoint w) g = P.history (midpoint z) g)
    (one : P.arguments (midpoint w) g i = 1) (two : P.arguments (midpoint z) g i = 2) :
    3 ≤ P.arguments (fun _ => 2) g i := by
  let h := P.history (midpoint w) g
  have twoFrozen : P.query g h (midpoint z) i = 2 := by
    change P.query g (P.history (midpoint w) g) (midpoint z) i = 2
    rw [past]
    exact two
  have below : midpoint w ≤ (fun _ : V => (2:ℝ)) := by
    intro j
    have hi : w j ≤ 2 := wBox.2 j
    dsimp [midpoint]
    linarith only [hi]
  have historyBelow : h ≤ P.history (fun _ => 2) g := by
    intro j
    exact P.eval_mono below (earlier g j)
  exact (P.frozen_top_ge_three g h i wBox zBox one twoFrozen).trans
    (P.query_mono g historyBelow le_rfl i)

/-- A first differing binary query coordinate forces an actual upper-corner
query of at least three, even when the previous queries are adaptive. -/
theorem Program.top_ge_three_of_argument_ne (P : Program V s U) (g : Fin s) (i : U g)
    {w z : V → ℝ} (wBox : w ∈ weightBox V) (zBox : z ∈ weightBox V)
    (past : P.history (midpoint w) g = P.history (midpoint z) g)
    (wBinary : P.arguments (midpoint w) g i = 1 ∨ P.arguments (midpoint w) g i = 2)
    (zBinary : P.arguments (midpoint z) g i = 1 ∨ P.arguments (midpoint z) g i = 2)
    (different : P.arguments (midpoint w) g i ≠ P.arguments (midpoint z) g i) :
    3 ≤ P.arguments (fun _ => 2) g i := by
  rcases wBinary with wOne | wTwo <;> rcases zBinary with zOne | zTwo
  · exact (different (wOne.trans zOne.symm)).elim
  · exact P.top_ge_three_of_values g i wBox zBox past wOne zTwo
  · exact P.top_ge_three_of_values g i zBox wBox past.symm zOne wTwo
  · exact (different (wTwo.trans zTwo.symm)).elim

/-- If the midpoint arguments are binary and every query at the actual
upper corner is strictly below three, the two adaptive query executions agree. -/
theorem Program.collapse_of_top_lt_three (P : Program V s U) (w z : V → ℝ)
    (wBox : w ∈ weightBox V) (zBox : z ∈ weightBox V)
    (top : ∀ g i, P.arguments (fun _ => 2) g i < 3)
    (wBinary : ∀ g i, P.arguments (midpoint w) g i = 1 ∨ P.arguments (midpoint w) g i = 2)
    (zBinary : ∀ g i, P.arguments (midpoint z) g i = 1 ∨ P.arguments (midpoint z) g i = 2)
    (g : Fin s) :
    P.arguments (midpoint w) g = P.arguments (midpoint z) g ∧
      P.eval (midpoint w) g = P.eval (midpoint z) g := by
  have past : P.history (midpoint w) g = P.history (midpoint z) g := by
    funext i
    exact (P.collapse_of_top_lt_three w z wBox zBox top wBinary zBinary (earlier g i)).2
  have same : P.arguments (midpoint w) g = P.arguments (midpoint z) g := by
    funext i
    by_contra different
    exact (not_le_of_gt (top g i))
      (P.top_ge_three_of_argument_ne g i wBox zBox past (wBinary g i) (zBinary g i) different)
  refine ⟨same,?_⟩
  rw [P.eval_eq, P.eval_eq, same]
termination_by g.val
decreasing_by exact earlier_lt _ _

theorem Program.collapse (P : Program V s U) (w z : V → ℝ)
    (wBox : w ∈ weightBox V) (zBox : z ∈ weightBox V)
    (top : ∀ g i, P.arguments (fun _ => 2) g i ≤ 2)
    (wBinary : ∀ g i, P.arguments (midpoint w) g i = 1 ∨ P.arguments (midpoint w) g i = 2)
    (zBinary : ∀ g i, P.arguments (midpoint z) g i = 1 ∨ P.arguments (midpoint z) g i = 2)
    (g : Fin s) :
    P.arguments (midpoint w) g = P.arguments (midpoint z) g ∧
      P.eval (midpoint w) g = P.eval (midpoint z) g :=
  P.collapse_of_top_lt_three w z wBox zBox
    (fun g i => (top g i).trans_lt (by norm_num)) wBinary zBinary g

end PEqualNP.ResolutionCover.AdaptiveBinaryQueries
