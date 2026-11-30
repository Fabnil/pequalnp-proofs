import ExplicitRealBasis
import Mathlib.Data.List.GetD

namespace PEqualNP.ResolutionCover.ExplicitReal.DualRail

open PEqualNP.CircuitLowerBounds (GateOp)
open PEqualNP.MetaComplexity (Monotone2)
open MonotoneReal (bitValue)

/-- The sparse real instructions required to evaluate a Boolean literal circuit. -/
inductive Instr where
  | constant (b : Bool)
  | copy (i : ℕ)
  | minimum (i j : ℕ)
  | maximum (i j : ℕ)

noncomputable def Instr.eval (instr : Instr) (values : List ℝ) : ℝ :=
  match instr with
  | .constant b => bitValue b
  | .copy i => values.getD i 0
  | .minimum i j => min (values.getD i 0) (values.getD j 0)
  | .maximum i j => max (values.getD i 0) (values.getD j 0)

def compileGate (g : PEqualNP.CircuitLowerBounds.Gate) : Instr :=
  match g.op, g.inputs with
  | .and, [] => .constant true
  | .or, [] => .constant false
  | .and, [i] => .copy i
  | .or, [i] => .copy i
  | .and, i :: j :: _ => .minimum i j
  | .or, i :: j :: _ => .maximum i j
  | _, _ => .constant false

def compileLiteral (C : PEqualNP.CircuitLowerBounds.Circuit) : List Instr :=
  C.gates.map compileGate

@[simp] theorem compileLiteral_length (C : PEqualNP.CircuitLowerBounds.Circuit) :
    (compileLiteral C).length = C.size := by
  simp [compileLiteral, PEqualNP.CircuitLowerBounds.Circuit.size]

noncomputable def run (code : List Instr) (initial : List ℝ) : List ℝ :=
  code.foldl (fun w instr => w ++ [instr.eval w]) initial

private theorem read_lift (xs : List Bool) (i : ℕ) :
    (xs.map bitValue).getD i 0 = bitValue (xs.getD i false) := by
  change (xs.map bitValue).getD i (bitValue false) = _
  exact List.getD_map (l := xs) (d := false) (n := i) bitValue

theorem eval_compileGate (g : PEqualNP.CircuitLowerBounds.Gate) (xs : List Bool)
    (basis : g.op = .and ∨ g.op = .or) (arity : g.inputs.length ≤ 2) :
    (compileGate g).eval (xs.map bitValue) =
      bitValue (g.op.eval (g.inputs.map fun i => xs.getD i false)) := by
  rcases g with ⟨op, inputs⟩
  change op = .and ∨ op = .or at basis
  change inputs.length ≤ 2 at arity
  cases inputs with
  | nil => rcases basis with rfl | rfl <;> rfl
  | cons a tail =>
    cases tail with
    | nil =>
      rcases basis with rfl | rfl <;>
        simp only [compileGate, Instr.eval, GateOp.eval, List.map_cons, List.map_nil, read_lift] <;>
        cases xs.getD a false <;> rfl
    | cons b tail =>
      cases tail with
      | nil =>
        rcases basis with rfl | rfl <;>
          simp only [compileGate, Instr.eval, GateOp.eval, List.map_cons, List.map_nil, read_lift] <;>
          cases xs.getD a false <;> cases xs.getD b false <;>
          norm_num [bitValue, List.all, List.any, min_def, max_def]
      | cons c tail => simp at arity

private theorem run_compile_list (gs : List PEqualNP.CircuitLowerBounds.Gate) (xs : List Bool)
    (shape : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) :
    run (gs.map compileGate) (xs.map bitValue) =
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) xs).map bitValue := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    have gateShape := shape g (List.mem_cons_self ..)
    simp only [run, List.map_cons, List.foldl_cons, eval_compileGate g xs gateShape.1 gateShape.2]
    let b := g.op.eval (g.inputs.map fun i => xs.getD i false)
    have appendBit : xs.map bitValue ++ [bitValue b] = (xs ++ [b]).map bitValue := by simp
    rw [appendBit]
    exact ih (xs ++ [b]) (fun op member => shape op (List.mem_cons_of_mem _ member))

/-- Every raw input and every gate tap is preserved, not only the designated output. -/
theorem run_compileLiteral (C : PEqualNP.CircuitLowerBounds.Circuit)
    (mono : Monotone2 C) (xs : List Bool) :
    run (compileLiteral C) (xs.map bitValue) = (C.wires xs).map bitValue :=
  run_compile_list C.gates xs (fun g member => ⟨by simpa using (mono g member).1, (mono g member).2⟩)

theorem read_compileLiteral (C : PEqualNP.CircuitLowerBounds.Circuit)
    (mono : Monotone2 C) (xs : List Bool) (i : ℕ) :
    (run (compileLiteral C) (xs.map bitValue)).getD i 0 = bitValue ((C.wires xs).getD i false) := by
  rw [run_compileLiteral C mono xs]
  exact read_lift _ _

/-- A literal circuit becomes a constant, copy, min, max suffix with the same instruction count. -/
theorem exists_minMax_suffix_of_hasLitSize {n s : ℕ} {f : (Fin n → Bool) → Bool}
    (h : PEqualNP.Represents.HasLitSize n f s) :
    ∃ (code : List Instr) (out : ℕ), code.length ≤ s ∧
      ∀ x : Fin n → Bool,
        (run code ((List.ofFn x ++ List.ofFn fun i => !x i).map bitValue)).getD out 0 = bitValue (f x) := by
  obtain ⟨C, mono, size, computes⟩ := h
  refine ⟨compileLiteral C, C.output, (compileLiteral_length C).trans_le size, ?_⟩
  intro x
  rw [read_compileLiteral C mono _ C.output]
  change bitValue (C.eval (List.ofFn x ++ List.ofFn fun i => !x i)) = bitValue (f x)
  rw [computes x]

end PEqualNP.ResolutionCover.ExplicitReal.DualRail
