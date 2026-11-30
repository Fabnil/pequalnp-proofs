import BlockMaxAffineCircuit

namespace PEqualNP.ResolutionCover.SharedMaxAdd

inductive Expr (I : Type) where
  | zero
  | input (i : I)
  | add (left right : Expr I)
  | maximum (left right : Expr I)

namespace Expr

variable {I : Type}

/-- Count every node, including input references and zero leaves. -/
def size : Expr I → ℕ
  | .zero | .input _ => 1
  | .add l r | .maximum l r => 1+l.size+r.size

noncomputable def eval : Expr I → (I → ℝ) → ℝ
  | .zero, _ => 0
  | .input i, x => x i
  | .add l r, x => l.eval x + r.eval x
  | .maximum l r, x => max (l.eval x) (r.eval x)

end Expr

open ExplicitReal
open RationalSimulation (DescriptionBound)
open scoped BigOperators

variable {V I : Type} {s : ℕ}

/-- Extend the circuit by one gate; all earlier indices remain unchanged. -/
def appendGate (P : Circuit V s) (gate : Gate V s) : Circuit V (s+1) where
  gates := Fin.addCases (motive := fun i => Gate V i.val) P.gates
    (fun i => Fin.cases (motive := fun j : Fin 1 => Gate V (s+j.val)) gate
      (fun j => Fin.elim0 j) i)
  output := Fin.last s

theorem appendGate_previous (P : Circuit V s) (gate : Gate V s) (i : Fin s) :
    (appendGate P gate).gates i.castSucc = P.gates i := by
  change (appendGate P gate).gates (i.castAdd 1) = _
  simp only [appendGate, Fin.addCases_left]

theorem appendGate_last (P : Circuit V s) (gate : Gate V s) :
    (appendGate P gate).gates (Fin.last s) = gate := by
  change (appendGate P gate).gates (Fin.natAdd s (0 : Fin 1)) = _
  simp [appendGate]

theorem eval_appendGate_previous (P : Circuit V s) (gate : Gate V s)
    (w : V → ℝ) (i : Fin s) :
    eval (appendGate P gate) w i.castSucc = eval P w i := by
  have prev (a : Fin i.val) :
      eval (appendGate P gate) w (child i.castSucc a) = eval P w (child i a) :=
    eval_appendGate_previous P gate w (child i a)
  conv_lhs => rw [eval, appendGate_previous]
  conv_rhs => rw [eval]
  cases P.gates i
  all_goals simp only [prev]
  rfl
termination_by i.val
decreasing_by exact child_lt _ _

theorem eval_appendGate_last (P : Circuit V s) (gate : Gate V s) (w : V → ℝ) :
    eval (appendGate P gate) w (Fin.last s) =
      match gate with
      | .input v => w v
      | .affine bias terms => (bias : ℝ) +
          (terms.map fun term => (term.2.val : ℝ)*eval P w term.1).sum
      | .clamp a => BoundedComplement.unitClamp (eval P w a)
      | .minimum a b => min (eval P w a) (eval P w b)
      | .maximum a b => max (eval P w a) (eval P w b)
      | .neg a => 1-eval P w a := by
  have prev (a : Fin s) : eval (appendGate P gate) w (child (Fin.last s) a) = eval P w a :=
    eval_appendGate_previous P gate w a
  rw [eval, appendGate_last]
  cases gate with
  | input _ => rfl
  | affine _ _ =>
    simp only [prev]
    rfl
  | clamp _ | minimum _ _ | maximum _ _ | neg _ => simp only [prev]

theorem unit_appendGate (P : Circuit V s) (gate : Gate V s) (unit : UnitMaxAffine P)
    (shape : gate.IsUnitMaxAffine) : UnitMaxAffine (appendGate P gate) := by
  intro g
  refine Fin.addCases (motive := fun i => ((appendGate P gate).gates i).IsUnitMaxAffine)
    ?_ ?_ g
  · intro i
    change ((appendGate P gate).gates i.castSucc).IsUnitMaxAffine
    rw [appendGate_previous]
    exact unit i
  · intro i
    have zero : i=0 := Subsingleton.elim _ _
    subst i
    change ((appendGate P gate).gates (Fin.last s)).IsUnitMaxAffine
    rw [appendGate_last]
    exact shape

private theorem gate_parameter_values {g : Gate V s} (unit : g.IsUnitMaxAffine) :
    ∀ a ∈ g.parameters, a=0 ∨ a=1 := by
  intro a mem
  cases g with
  | affine b refs =>
    obtain ⟨bias,_,coeff⟩ := unit
    rcases List.mem_cons.mp mem with rfl|mem
    · exact Or.inl bias
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      exact Or.inr (coeff r hr)
  | input _ | maximum _ _ | clamp _ | minimum _ _ | neg _ => cases mem

private theorem gate_parameter_length {g : Gate V s} (unit : g.IsUnitMaxAffine) :
    g.parameters.length ≤ 3 := by
  cases g with
  | affine b refs =>
    have length := unit.2.1
    simp only [Gate.parameters, List.length_cons, List.length_map]
    omega
  | input _ | maximum _ _ | clamp _ | minimum _ _ | neg _ => simp [Gate.parameters]

/-- Three description units per gate suffice for a unit max-affine circuit. -/
theorem description_of_unit (C : Circuit V s) (unit : UnitMaxAffine C) :
    DescriptionBound C (3*s) := by
  have per (g : Fin s) : (C.gates g).readCount≤2 := by
    have shape := unit g
    cases form : C.gates g with
    | affine _ refs =>
      rw [form] at shape
      exact shape.2.1
    | input _ | maximum _ _ | clamp _ | minimum _ _ | neg _ => simp [Gate.readCount]
  have totalParam : C.parameters.length≤3*s := by
    have length_flatten (L : List (List ℚ)) : L.flatten.length = (L.map List.length).sum := by
      induction L with
      | nil => rfl
      | cons a L ih => simp only [List.flatten_cons,List.length_append,List.map_cons,List.sum_cons,ih]
    rw [Circuit.parameters,length_flatten,List.map_ofFn,List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin s, 3 := Finset.sum_le_sum fun g _ => gate_parameter_length (unit g)
      _ = _ := by simp [Nat.mul_comm]
  have params (a : ℚ) (mem : a∈C.parameters) : a=0 ∨ a=1 := by
    obtain ⟨l,chosen,inside⟩ := List.mem_flatten.mp mem
    obtain ⟨g,rfl⟩ := List.mem_ofFn.mp chosen
    exact gate_parameter_values (unit g) a inside
  have denom (L : List ℚ) (values : ∀ a∈L, a=0 ∨ a=1) :
      (L.map (fun a => a.den.log2+1)).sum = L.length := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      have tail := ih (fun b mem => values b (List.mem_cons_of_mem _ mem))
      rcases values a (List.mem_cons_self ..) with h|h <;> subst a <;>
        simp [tail] <;> omega
  constructor
  · omega
  · unfold Circuit.readCount
    calc
      _ ≤ ∑ _ : Fin s, 2 := Finset.sum_le_sum fun g _ => per g
      _ = 2*s := by simp [Nat.mul_comm]
      _ ≤ 3*s := by omega
  · rw [denom _ params]
    exact totalParam
  · intro a mem
    rcases params a mem with rfl|rfl <;> simp [Nat.one_le_two_pow]

-- Record preservation of old evaluation indices along with the new output.
-- The right subexpression can then use the same prefix as the left one.
private def Grafts (P : Circuit V s) (taps : I → Fin s) (budget : ℕ)
    (F : (I → ℝ) → ℝ) : Prop :=
  ∃ (t : ℕ) (Q : Circuit V t) (grow : s ≤ t), t ≤ s+budget ∧ UnitMaxAffine Q ∧
    (∀ w i, eval Q w (Fin.castLE grow i) = eval P w i) ∧
    ∀ w, eval Q w Q.output = F (fun i => eval P w (taps i))

private theorem graft_leaf (P : Circuit V s) (taps : I → Fin s) (unit : UnitMaxAffine P)
    (gate : Gate V s) (shape : gate.IsUnitMaxAffine) {F : (I → ℝ) → ℝ}
    (run : ∀ w, eval (appendGate P gate) w (Fin.last s) = F (fun i => eval P w (taps i))) :
    Grafts P taps 1 F :=
  ⟨s+1,appendGate P gate,Nat.le_succ s,le_rfl,unit_appendGate P gate unit shape,
    eval_appendGate_previous P gate,run⟩

private theorem graft_pair (P : Circuit V s) (taps : I → Fin s) (useMaximum : Bool)
    {kl kr : ℕ} {f g : (I → ℝ) → ℝ} (left : Grafts P taps kl f)
    (right : ∀ {t : ℕ} (Q : Circuit V t) (newTaps : I → Fin t),
      UnitMaxAffine Q → Grafts Q newTaps kr g) :
    Grafts P taps (1+kl+kr) (fun x => if useMaximum then max (f x) (g x) else f x + g x) := by
  obtain ⟨t,L,leftLe,leftCap,leftUnit,keepL,outL⟩ := left
  let liftTaps (i : I) : Fin t := Fin.castLE leftLe (taps i)
  obtain ⟨u,R,rightLe,rightCap,rightUnit,keepR,outR⟩ := right L liftTaps leftUnit
  let leftRef : Fin u := Fin.castLE rightLe L.output
  let gate : Gate V u := if useMaximum then .maximum leftRef R.output else
    .affine 0 [(leftRef,unitWeight),(R.output,unitWeight)]
  have shape : gate.IsUnitMaxAffine := by
    cases useMaximum <;> simp [gate,Gate.IsUnitMaxAffine,unitWeight]
  have grow : s ≤ u+1 := leftLe.trans (rightLe.trans (Nat.le_succ u))
  refine ⟨u+1,appendGate R gate,grow,by omega,unit_appendGate R gate rightUnit shape,?_,?_⟩
  · intro w i
    have sameIndex : Fin.castLE grow i = (Fin.castLE rightLe (Fin.castLE leftLe i)).castSucc :=
      Fin.ext rfl
    rw [sameIndex,eval_appendGate_previous,keepR w (Fin.castLE leftLe i),keepL w i]
  · intro w
    have leftVal : eval R w leftRef = f (fun i => eval P w (taps i)) :=
      (keepR w L.output).trans (outL w)
    have sameTaps : (fun i => eval L w (liftTaps i)) = (fun i => eval P w (taps i)) :=
      funext fun i => keepL w (taps i)
    have rightVal : eval R w R.output = g (fun i => eval P w (taps i)) := by
      rw [outR w,sameTaps]
    change eval (appendGate R gate) w (Fin.last u) = _
    rw [eval_appendGate_last]
    cases useMaximum
    · simp [gate,unitWeight,leftVal,rightVal]
    · simp [gate,leftVal,rightVal]

private theorem graft_expr (e : Expr I) (P : Circuit V s) (taps : I → Fin s)
    (unit : UnitMaxAffine P) : Grafts P taps e.size e.eval := by
  induction e generalizing s with
  | zero =>
    apply graft_leaf P taps unit (.affine 0 []) (by simp [Gate.IsUnitMaxAffine])
    intro w
    change eval (appendGate P (.affine 0 [])) w (Fin.last s) = 0
    simp [eval_appendGate_last]
  | input i =>
    apply graft_leaf P taps unit (.affine 0 [(taps i,unitWeight)])
      (by simp [Gate.IsUnitMaxAffine,unitWeight])
    intro w
    change eval (appendGate P (.affine 0 [(taps i,unitWeight)])) w (Fin.last s) = eval P w (taps i)
    simp [eval_appendGate_last,unitWeight]
  | add l r hl hr =>
    exact graft_pair P taps false (hl P taps unit) (fun Q newTaps h => hr Q newTaps h)
  | maximum l r hl hr =>
    exact graft_pair P taps true (hl P taps unit) (fun Q newTaps h => hr Q newTaps h)

/-- Compile a tree by appending gates to a shared prefix. Each leaf or internal
node costs one appended gate, and all input atoms read the existing taps. -/
theorem exists_graft_expr (P : Circuit V s) (unit : UnitMaxAffine P) (taps : I → Fin s)
    (e : Expr I) : ∃ (r : ℕ) (C : Circuit V r), UnitMaxAffine C ∧
    DescriptionBound C (3*(s+e.size)) ∧
    ∀ w, eval C w C.output = e.eval (fun i => eval P w (taps i)) := by
  obtain ⟨r,C,_,cap,shape,_,run⟩ := graft_expr e P taps unit
  have d := description_of_unit C shape
  have le := Nat.mul_le_mul_left 3 cap
  exact ⟨r,C,shape,⟨d.gates.trans le,d.references.trans le,d.denominatorBits.trans le,
    fun a ha => (d.numeratorAbs a ha).trans (Nat.pow_le_pow_right (by decide) le)⟩,run⟩

end PEqualNP.ResolutionCover.SharedMaxAdd
