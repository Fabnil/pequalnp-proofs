import UnitAffineToSharedMinus

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open RationalSimulation (DescriptionBound)
open scoped BigOperators

variable {V : Type} {s j : ℕ}

private noncomputable def constantParameter (c : ℝ) : ℚ := by
  classical
  exact if c=0 then 0 else if c=1 then 1 else -1

private noncomputable def convertGate : Gate V j → ExplicitReal.Gate V j
  | .input v => .input v
  | .constant c => .affine (constantParameter c) []
  | .maximum l r => .maximum l r
  | .add l r => .affine 0 [(l,ExplicitReal.unitWeight),(r,ExplicitReal.unitWeight)]
  | .scale _ _ _ => .affine 0 []

private noncomputable def convertCircuit (C : Circuit V s) : ExplicitReal.Circuit V s :=
  ⟨fun g => convertGate (C.gates g), C.output⟩

private theorem cast_constantParameter {c : ℝ} (legal : c=0 ∨ c=1 ∨ c= -1) :
    (constantParameter c : ℝ) = c := by
  rcases legal with rfl|rfl|rfl <;> norm_num [constantParameter]

private theorem eval_convertCircuit (C : Circuit V s) (legal : SharedMinusUnit C)
    (w : V → ℝ) (g : Fin s) :
    ExplicitReal.eval (convertCircuit C) w g = eval C w g := by
  have prior (i : Fin g.val) :
      ExplicitReal.eval (convertCircuit C) w (ExplicitReal.child g i) = eval C w (child g i) :=
    eval_convertCircuit C legal w (child g i)
  have gate : (convertCircuit C).gates g = convertGate (C.gates g) := rfl
  conv_lhs => rw [ExplicitReal.eval,gate]
  conv_rhs => rw [eval]
  cases form : C.gates g with
  | input _ => rfl
  | constant c =>
    have bias := legal.basis g
    rw [form] at bias
    change c=0 ∨ c=1 ∨ c= -1 at bias
    simp [convertGate,cast_constantParameter bias]
  | maximum l r => simp [convertGate,prior]
  | add l r => simp [convertGate,prior,ExplicitReal.unitWeight]
  | scale c positive a =>
    have impossible := legal.basis g
    rw [form] at impossible
    exact False.elim impossible
termination_by g.val
decreasing_by exact child_lt _ _

private theorem convert_shape (C : Circuit V s) : ExplicitReal.BinaryMaxAffine (convertCircuit C) := by
  intro g
  cases form : C.gates g <;>
    simp [convertCircuit,convertGate,form,ExplicitReal.Gate.IsBinaryMaxAffine]

private theorem parameter_small (g : Gate V j) (a : ℚ) (mem : a ∈ (convertGate g).parameters) :
    a.den=1 ∧ a.num.natAbs≤1 := by
  cases g with
  | input _ | maximum _ _ => cases mem
  | constant c =>
    have same : a = constantParameter c := by
      simpa [convertGate,ExplicitReal.Gate.parameters] using mem
    subst a
    unfold constantParameter
    split
    · decide
    · split <;> decide
  | add l r =>
    simp [convertGate,ExplicitReal.Gate.parameters,ExplicitReal.unitWeight] at mem
    rcases mem with rfl|rfl <;> decide
  | scale c positive a' =>
    have same : a=0 := by simpa [convertGate,ExplicitReal.Gate.parameters] using mem
    subst a
    decide

private theorem convert_description (C : Circuit V s) : DescriptionBound (convertCircuit C) (3*s+1) := by
  let D := convertCircuit C
  have reads (g : Fin s) : (D.gates g).readCount≤2 := by
    cases form : C.gates g <;>
      simp [D,convertCircuit,convertGate,form,ExplicitReal.Gate.readCount]
  have count (g : Fin s) : (D.gates g).parameters.length≤3 := by
    cases form : C.gates g <;>
      simp [D,convertCircuit,convertGate,form,ExplicitReal.Gate.parameters]
  have total : D.parameters.length≤3*s := by
    rw [ExplicitReal.Circuit.parameters,List.length_flatten,List.map_ofFn,List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin s, 3 := Finset.sum_le_sum fun g _ => count g
      _ = _ := by simp [Nat.mul_comm]
  have small (a : ℚ) (mem : a∈D.parameters) : a.den=1 ∧ a.num.natAbs≤1 := by
    obtain ⟨xs,listed,inside⟩ := List.mem_flatten.mp mem
    obtain ⟨g,rfl⟩ := List.mem_ofFn.mp listed
    exact parameter_small (C.gates g) a inside
  have bits (L : List ℚ) (one : ∀ a∈L, a.den=1) :
      (L.map (fun a => a.den.log2+1)).sum = L.length := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      have head := one a (List.mem_cons_self ..)
      have tail := ih (fun b h => one b (List.mem_cons_of_mem _ h))
      simp [head,tail]
      omega
  refine ⟨by omega,?_,?_,?_⟩
  · change D.readCount ≤ 3*s+1
    unfold ExplicitReal.Circuit.readCount
    calc
      _ ≤ ∑ _ : Fin s, 2 := Finset.sum_le_sum fun g _ => reads g
      _ = 2*s := by simp [Nat.mul_comm]
      _ ≤ _ := by omega
  · change (D.parameters.map (fun a => a.den.log2+1)).sum ≤ 3*s+1
    rw [bits _ (fun a ha => (small a ha).1)]
    omega
  · intro a mem
    exact (small a mem).2.trans Nat.one_le_two_pow

/-- Convert a shared-constant max/add circuit back to the explicit affine
basis without increasing its gate count. -/
theorem exists_unit_affine_of_shared_minus (C : Circuit V s) (shape : SharedMinusUnit C) :
    ∃ D : ExplicitReal.Circuit V s, ExplicitReal.BinaryMaxAffine D ∧ DescriptionBound D (3*s+1) ∧
      ∀ w, ExplicitReal.eval D w D.output = eval C w C.output :=
  ⟨convertCircuit C,convert_shape C,convert_description C,fun w => eval_convertCircuit C shape w C.output⟩

end PEqualNP.ResolutionCover.ScaledMaxPlus
