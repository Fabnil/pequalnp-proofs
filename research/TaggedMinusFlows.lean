import UnitAffineToSharedMinus
import PerfectCoverMonotoneArithmetic

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open scoped BigOperators

variable {V : Type} {s j : ℕ}

private noncomputable def taggedGate (gate : Gate V j) : NewtonFlow.Gate (V ⊕ Bool) j := by
  classical
  exact match gate with
  | .input v => .monomial (Finsupp.single (.inl v) 1)
  | .constant c => .monomial
      (if c=1 then Finsupp.single (.inr true) 1 else
        if c= -1 then Finsupp.single (.inr false) 1 else 0)
  | .maximum l r => .add l r
  | .add l r => .mul l r
  | .scale _ _ _ => .monomial 0

/-- Use the original input coordinates and a distinct tag for each constant sign.
The zero constant is the zero exponent, hence a monomial rather than a zero gate. -/
noncomputable def taggedMinusCircuit (C : Circuit V s) : NewtonFlow.Circuit (V ⊕ Bool) s :=
  ⟨fun g => taggedGate (C.gates g),C.output⟩

@[simp] theorem tagged_output (C : Circuit V s) : (taggedMinusCircuit C).output = C.output := rfl

theorem tagged_additions (C : Circuit V s) :
    NewtonFlow.additions (taggedMinusCircuit C) = C.maximumGates := by
  ext g
  simp only [NewtonFlow.additions,Finset.mem_filter,Finset.mem_univ,true_and,Circuit.mem_maximumGates]
  cases form : C.gates g <;>
    simp [NewtonFlow.isAddition,taggedMinusCircuit,taggedGate,form,Circuit.isMaximum]

private theorem tagged_children (C : Circuit V s) (shape : SharedMinusUnit C) (g : Fin s) :
    (taggedMinusCircuit C).leftChild g = C.leftChild g ∧
    (taggedMinusCircuit C).rightChild g = C.rightChild g := by
  cases form : C.gates g with
  | scale c positive i =>
    have impossible := shape.basis g
    rw [form] at impossible
    exact impossible.elim
  | input _ | constant _ | maximum _ _ | add _ _ =>
    simp [taggedMinusCircuit,taggedGate,NewtonFlow.Circuit.leftChild,NewtonFlow.Circuit.rightChild,
      Circuit.leftChild,Circuit.rightChild,form,NewtonFlow.child,child]

private theorem tagged_gateEq (C : Circuit V s) (shape : SharedMinusUnit C) (z : Flow s) (g : Fin s) :
    NewtonFlow.gateEquations (taggedMinusCircuit C) z g ↔ gateEquations C z g := by
  cases form : C.gates g with
  | scale c positive i =>
    have impossible := shape.basis g
    rw [form] at impossible
    exact impossible.elim
  | input _ | constant _ | maximum _ _ | add _ _ =>
    simp [taggedMinusCircuit,taggedGate,NewtonFlow.gateEquations,gateEquations,form]

private theorem tagged_incoming (C : Circuit V s) (shape : SharedMinusUnit C) (z : Flow s) (g : Fin s) :
    NewtonFlow.incoming (taggedMinusCircuit C) z g = incoming C z g := by
  unfold NewtonFlow.incoming incoming
  apply Finset.sum_congr rfl
  intro p _
  rw [(tagged_children C shape p).1,(tagged_children C shape p).2]

theorem tagged_feasible_iff (C : Circuit V s) (shape : SharedMinusUnit C)
    (root : Fin s) (z : Flow s) :
    NewtonFlow.Feasible (taggedMinusCircuit C) root z ↔ Feasible C root z := by
  constructor
  · rintro ⟨nonneg,localEq,mass⟩
    refine ⟨fun g _ => ⟨nonneg (g,1),nonneg (g,2)⟩,
      fun g => (tagged_gateEq C shape z g).mp (localEq g),?_⟩
    intro g
    simpa only [tagged_incoming C shape] using mass g
  · intro valid
    refine ⟨?_,fun g => (tagged_gateEq C shape z g).mpr (valid.localEq g),?_⟩
    · rintro ⟨g,i⟩
      have amounts := flow_nonneg C root z valid g
      fin_cases i
      · exact amounts.1
      · exact amounts.2.1
      · exact amounts.2.2
    · intro g
      simpa only [tagged_incoming C shape] using valid.mass g

theorem tagged_flowImage_eq_newton (C : Circuit V s) (shape : SharedMinusUnit C) (root : Fin s) :
    NewtonFlow.flowPoint (taggedMinusCircuit C) '' {z | Feasible C root z} =
      (taggedMinusCircuit C).newton root := by
  have same : {z | Feasible C root z} = {z | NewtonFlow.Feasible (taggedMinusCircuit C) root z} :=
    Set.ext fun z => (tagged_feasible_iff C shape root z).symm
  rw [same,NewtonFlow.flowImage_eq_newton]

private theorem tagged_slope_leaf (C : Circuit V s) (g : Fin s) (v : V) :
    C.leafVector g (some v) = (taggedMinusCircuit C).leafExponent g (.inl v) := by
  classical
  cases form : C.gates g with
  | input i =>
    by_cases equal : v=i
    · subst v
      simp [Circuit.leafVector,taggedMinusCircuit,taggedGate,NewtonFlow.Circuit.leafExponent,
        NewtonFlow.Circuit.exponent,form]
    · simp [Circuit.leafVector,taggedMinusCircuit,taggedGate,NewtonFlow.Circuit.leafExponent,
        NewtonFlow.Circuit.exponent,form,equal]
  | constant c =>
    by_cases one : c=1
    · simp [Circuit.leafVector,taggedMinusCircuit,taggedGate,NewtonFlow.Circuit.leafExponent,
        NewtonFlow.Circuit.exponent,form,one]
    · by_cases minus : c= -1 <;>
        norm_num [Circuit.leafVector,taggedMinusCircuit,taggedGate,NewtonFlow.Circuit.leafExponent,
          NewtonFlow.Circuit.exponent,form,one,minus]
  | maximum _ _ | add _ _ | scale _ _ _ =>
    simp [Circuit.leafVector,taggedMinusCircuit,taggedGate,NewtonFlow.Circuit.leafExponent,
      NewtonFlow.Circuit.exponent,form]

theorem tagged_slope (C : Circuit V s) (z : Flow s) (v : V) :
    flowPoint C z (some v) = NewtonFlow.flowPoint (taggedMinusCircuit C) z (.inl v) := by
  simp only [flowPoint,NewtonFlow.flowPoint,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun g _ => congrArg (use z g * ·) (tagged_slope_leaf C g v)

private theorem tagged_bias_leaf (C : Circuit V s) (shape : SharedMinusUnit C) (g : Fin s) :
    C.leafVector g none = (taggedMinusCircuit C).leafExponent g (.inr true) -
      (taggedMinusCircuit C).leafExponent g (.inr false) := by
  classical
  cases form : C.gates g with
  | constant c =>
    have basis := shape.basis g
    rw [form] at basis
    change c=0 ∨ c=1 ∨ c= -1 at basis
    rcases basis with rfl|rfl|rfl <;>
      norm_num [Circuit.leafVector,taggedMinusCircuit,taggedGate,NewtonFlow.Circuit.leafExponent,
        NewtonFlow.Circuit.exponent,form,Finsupp.single_apply]
  | input _ | maximum _ _ | add _ _ | scale _ _ _ =>
    simp [Circuit.leafVector,taggedMinusCircuit,taggedGate,NewtonFlow.Circuit.leafExponent,
      NewtonFlow.Circuit.exponent,form]

theorem tagged_bias (C : Circuit V s) (shape : SharedMinusUnit C) (z : Flow s) :
    flowPoint C z none = NewtonFlow.flowPoint (taggedMinusCircuit C) z (.inr true) -
      NewtonFlow.flowPoint (taggedMinusCircuit C) z (.inr false) := by
  simp only [flowPoint,NewtonFlow.flowPoint,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  rw [←mul_sub,tagged_bias_leaf C shape g]

private theorem tagged_minus_leaf (C : Circuit V s) (g : Fin s)
    (gate : C.gates g = .constant (-1)) : (taggedMinusCircuit C).leafExponent g (.inr false)=1 := by
  classical
  norm_num [taggedMinusCircuit,taggedGate,NewtonFlow.Circuit.leafExponent,
    NewtonFlow.Circuit.exponent,gate,Finsupp.single_apply]

private theorem tagged_minus_leaf_other (C : Circuit V s) (g : Fin s)
    (absent : C.gates g ≠ .constant (-1)) : (taggedMinusCircuit C).leafExponent g (.inr false)=0 := by
  classical
  cases form : C.gates g with
  | constant c =>
    have notMinus : c ≠ -1 := by
      intro same
      apply absent
      rw [form,same]
    by_cases one : c=1 <;>
      simp [taggedMinusCircuit,taggedGate,NewtonFlow.Circuit.leafExponent,
        NewtonFlow.Circuit.exponent,form,one,notMinus]
  | input _ | maximum _ _ | add _ _ | scale _ _ _ =>
    simp [taggedMinusCircuit,taggedGate,NewtonFlow.Circuit.leafExponent,
      NewtonFlow.Circuit.exponent,form]

/-- The negative tag records only the usage of the shared minus-one gate. -/
theorem tagged_minus_use (C : Circuit V s) (shape : SharedMinusUnit C) (z : Flow s) (g : Fin s)
    (gate : C.gates g = .constant (-1)) :
    NewtonFlow.flowPoint (taggedMinusCircuit C) z (.inr false) = use z g := by
  simp only [NewtonFlow.flowPoint,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single g]
  · rw [tagged_minus_leaf C g gate,mul_one]
  · intro p _ different
    have absent : C.gates p ≠ .constant (-1) :=
      fun other => different (shape.unique_negative p g other gate)
    rw [tagged_minus_leaf_other C p absent,mul_zero]
  · simp

theorem tagged_minus_zero_of_absent (C : Circuit V s) (z : Flow s)
    (absent : ∀ g, C.gates g ≠ .constant (-1)) :
    NewtonFlow.flowPoint (taggedMinusCircuit C) z (.inr false) = 0 := by
  simp only [NewtonFlow.flowPoint,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_eq_zero fun g _ => by rw [tagged_minus_leaf_other C g (absent g),mul_zero]

end PEqualNP.ResolutionCover.ScaledMaxPlus
