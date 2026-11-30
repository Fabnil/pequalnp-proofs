import ClippedInverterArithmetic

/-!
# Explicit sparse real gates

Affine rows list their predecessors and rational coefficients.
The remaining gate types use the fixed functions clamp, min, max and NOT.
-/

namespace PEqualNP.ResolutionCover.ExplicitReal

open BoundedComplement (unitClamp unitClamp_monotone)

abbrev Weight := {a : ℚ // 0 ≤ a}

def unitWeight : Weight := ⟨1, by norm_num⟩

def integerWeight (n : ℕ) : Weight := ⟨(n:ℚ), by positivity⟩

/-- Every entry in an affine row refers to an earlier wire. -/
inductive Gate (V : Type) (j : ℕ) where
  | input (i : V)
  | affine (bias : ℚ) (terms : List (Fin j × Weight))
  | clamp (a : Fin j)
  | minimum (a b : Fin j)
  | maximum (a b : Fin j)
  | neg (a : Fin j)

structure Circuit (V : Type) (s : ℕ) where
  gates : (g : Fin s) → Gate V g.val
  output : Fin s

variable {V : Type} {s j : ℕ}

abbrev child (g : Fin s) (a : Fin g.val) : Fin s := InternalNot.child g a

theorem child_lt (g : Fin s) (a : Fin g.val) : child g a < g := InternalNot.child_lt g a

abbrev ref (g i : Fin s) (earlier : i < g) : Fin g.val := ⟨i.val, earlier⟩

@[simp] theorem child_ref (g i : Fin s) (earlier : i < g) : child g (ref g i earlier) = i := rfl

noncomputable def eval (C : Circuit V s) (w : V → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input i => w i
  | .affine bias terms => (bias : ℝ) +
      (terms.map fun term => (term.2.val : ℝ)*eval C w (child g term.1)).sum
  | .clamp a => unitClamp (eval C w (child g a))
  | .minimum a b => min (eval C w (child g a)) (eval C w (child g b))
  | .maximum a b => max (eval C w (child g a)) (eval C w (child g b))
  | .neg a => 1-eval C w (child g a)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

def Gate.isNot : Gate V j → Bool
  | .neg _ => true
  | _ => false

def Gate.isNonlinear : Gate V j → Bool
  | .clamp _ | .minimum _ _ | .maximum _ _ => true
  | _ => false

/-- Count listed predecessor references, including those read by fixed gates. -/
def Gate.readCount : Gate V j → ℕ
  | .input _ => 0
  | .affine _ refs => refs.length
  | .clamp _ | .neg _ => 1
  | .minimum _ _ | .maximum _ _ => 2

def Circuit.notGates (C : Circuit V s) : Finset (Fin s) :=
  Finset.univ.filter fun g => (C.gates g).isNot = true

def Circuit.nonlinearGates (C : Circuit V s) : Finset (Fin s) :=
  Finset.univ.filter fun g => (C.gates g).isNonlinear = true

@[simp] theorem Circuit.mem_notGates (C : Circuit V s) (g : Fin s) :
    g ∈ C.notGates ↔ (C.gates g).isNot = true := by simp [Circuit.notGates]

@[simp] theorem Circuit.mem_nonlinearGates (C : Circuit V s) (g : Fin s) :
    g ∈ C.nonlinearGates ↔ (C.gates g).isNonlinear = true := by simp [Circuit.nonlinearGates]

def Circuit.readCount (C : Circuit V s) : ℕ :=
  ∑ g : Fin s, (C.gates g).readCount

end PEqualNP.ResolutionCover.ExplicitReal
