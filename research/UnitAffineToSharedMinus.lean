import MaxAffineBooleanLift
import ScaledMaxPlusTernaryMatching

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

variable {V : Type} {s : ℕ}

def Gate.IsUnitConstantBasis {j : ℕ} : Gate V j → Prop
  | .constant c => c = 0 ∨ c = 1 ∨ c = -1
  | .scale .. => False
  | _ => True

/-- Addition and maximum with unit constants and a single shared negative leaf. -/
structure SharedMinusUnit (D : Circuit V s) : Prop where
  basis : ∀ g, (D.gates g).IsUnitConstantBasis
  unique_negative : ∀ a b : Fin s,
    D.gates a = .constant (-1) → D.gates b = .constant (-1) → a = b

theorem SharedMinusUnit.naturalScales {D : Circuit V s} (shape : SharedMinusUnit D) :
    NaturalScales D := by
  intro g c positive j gate
  have impossible := shape.basis g
  rw [gate] at impossible
  exact impossible.elim

private abbrev numeralWidth (A : ℕ) := 2*A+3
private abbrev signIndex (negative : Bool) : ℕ := if negative then 2 else 1
private abbrev numeralIndex (negative : Bool) (k : ℕ) : ℕ := 2*k + signIndex negative

private noncomputable def signValue (negative : Bool) : ℝ := if negative then -1 else 1

private noncomputable def numeralGate (j : ℕ) : Gate V j :=
  if h0 : j = 0 then .constant 0
  else if h1 : j = 1 then .constant 1
  else if h2 : j = 2 then .constant (-1)
  else .add ⟨j-2, by omega⟩ ⟨if j%2=1 then 1 else 2, by split <;> omega⟩

private theorem numeralGate_basis (j : ℕ) : (numeralGate (V := V) j).IsUnitConstantBasis := by
  unfold numeralGate
  split_ifs <;> simp [Gate.IsUnitConstantBasis]

private theorem negative_numeralGate (j : ℕ) (negative : numeralGate (V := V) j = .constant (-1)) :
    j = 2 := by
  by_contra other
  by_cases zero : j = 0
  · simp [numeralGate, zero] at negative
  by_cases one : j = 1
  · norm_num [numeralGate, one] at negative
  simp [numeralGate, zero, one, other] at negative

private abbrev prefixWire (t : ℕ) {A : ℕ} (j : Fin (numeralWidth A)) : Fin (numeralWidth A+t) :=
  j.castAdd t

private theorem sign_fits (A : ℕ) (negative : Bool) : signIndex negative < numeralWidth A := by
  cases negative
  · change 1 < 2*A+3
    omega
  · change 2 < 2*A+3
    omega

private theorem eval_zero_leaf {A t : ℕ} (D : Circuit V (numeralWidth A+t))
    (prefixGate : ∀ j : Fin (numeralWidth A), D.gates (prefixWire t j) = numeralGate j.val)
    (w : V → ℝ) : eval D w (prefixWire t (0 : Fin (numeralWidth A))) = 0 := by
  rw [eval, prefixGate]
  simp [numeralGate]

private theorem eval_sign_leaf {A t : ℕ} (D : Circuit V (numeralWidth A+t))
    (prefixGate : ∀ j : Fin (numeralWidth A), D.gates (prefixWire t j) = numeralGate j.val)
    (w : V → ℝ) (negative : Bool) :
    eval D w (prefixWire t (⟨signIndex negative, sign_fits A negative⟩ :
      Fin (numeralWidth A))) = signValue negative := by
  rw [eval, prefixGate]
  cases negative <;> simp [numeralGate, signValue, signIndex]

private theorem eval_numeral {A t : ℕ} (D : Circuit V (numeralWidth A+t))
    (prefixGate : ∀ j : Fin (numeralWidth A), D.gates (prefixWire t j) = numeralGate j.val)
    (w : V → ℝ) (negative : Bool) (k : ℕ) (fits : numeralIndex negative k < numeralWidth A) :
    eval D w (prefixWire t (⟨numeralIndex negative k, fits⟩ : Fin (numeralWidth A))) =
      signValue negative * ((k : ℝ)+1) := by
  induction k with
  | zero => simpa [numeralIndex] using eval_sign_leaf D prefixGate w negative
  | succ k ih =>
    let j : Fin (numeralWidth A) := ⟨numeralIndex negative (k+1), fits⟩
    have signPositive : 0 < signIndex negative := by cases negative <;> decide
    have least : 2 < j.val := by
      change 2 < 2*(k+1)+signIndex negative
      omega
    have tail : j.val-2 = numeralIndex negative k := by
      change 2*(k+1)+signIndex negative-2 = 2*k+signIndex negative
      omega
    have sign : (if j.val%2=1 then (1:ℕ) else 2) = signIndex negative := by
      change (if (2*(k+1)+signIndex negative)%2=1 then (1:ℕ) else 2) = signIndex negative
      cases negative
      · change (if (2*(k+1)+1)%2=1 then (1:ℕ) else 2) = 1
        rw [ite_eq_left (by omega)]
      · change (if (2*(k+1)+2)%2=1 then (1:ℕ) else 2) = 2
        rw [ite_eq_right (by omega)]
    have prevBound : numeralIndex negative k < j.val := by
      change 2*k+signIndex negative < 2*(k+1)+signIndex negative
      omega
    have signBound : signIndex negative < j.val := by
      change signIndex negative < 2*(k+1)+signIndex negative
      omega
    have gate : D.gates (prefixWire t j) =
        .add ⟨numeralIndex negative k, prevBound⟩ ⟨signIndex negative, signBound⟩ := by
      rw [prefixGate]
      simp [numeralGate, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega,
        show j.val ≠ 2 by omega, tail, sign]
    change eval D w (prefixWire t j) = _
    rw [eval, gate]
    change eval D w (prefixWire t (⟨numeralIndex negative k, prevBound.trans j.isLt⟩ :
      Fin (numeralWidth A))) + eval D w (prefixWire t (⟨signIndex negative, signBound.trans j.isLt⟩ :
      Fin (numeralWidth A))) = _
    rw [ih, eval_sign_leaf D prefixGate w negative]
    push_cast
    ring

private def integerRefIn (A : ℕ) (z : ℤ) (fits : z.natAbs ≤ A) : Fin (numeralWidth A) :=
  match z with
  | .ofNat 0 => 0
  | .ofNat (k+1) => ⟨numeralIndex false k, by change k+1 ≤ A at fits; change 2*k+1 < 2*A+3; omega⟩
  | .negSucc k => ⟨numeralIndex true k, by change k+1 ≤ A at fits; change 2*k+2 < 2*A+3; omega⟩

private def integerRef (A : ℕ) (z : ℤ) : Fin (numeralWidth A) :=
  if fits : z.natAbs ≤ A then integerRefIn A z fits else 0

private theorem eval_integer_ref {A t : ℕ} (D : Circuit V (numeralWidth A+t))
    (prefixGate : ∀ j : Fin (numeralWidth A), D.gates (prefixWire t j) = numeralGate j.val)
    (w : V → ℝ) (z : ℤ) (fits : z.natAbs ≤ A) :
    eval D w (prefixWire t (integerRef A z)) = (z:ℝ) := by
  rw [integerRef, dite_eq_left fits]
  cases z with
  | ofNat k =>
    cases k with
    | zero =>
      change eval D w (prefixWire t (0 : Fin (numeralWidth A))) = (Int.ofNat 0:ℝ)
      simpa using eval_zero_leaf D prefixGate w
    | succ k =>
      have indexFits : numeralIndex false k < numeralWidth A := by
        change k+1 ≤ A at fits
        change 2*k+1 < 2*A+3
        omega
      change eval D w (prefixWire t (⟨numeralIndex false k,indexFits⟩ : Fin (numeralWidth A))) = _
      rw [eval_numeral D prefixGate w false k indexFits]
      simp [signValue, Nat.cast_succ]
  | negSucc k =>
    have indexFits : numeralIndex true k < numeralWidth A := by
      change k+1 ≤ A at fits
      change 2*k+2 < 2*A+3
      omega
    change eval D w (prefixWire t (⟨numeralIndex true k,indexFits⟩ : Fin (numeralWidth A))) = _
    rw [eval_numeral D prefixGate w true k indexFits]
    simp [signValue, Int.cast_negSucc, Nat.cast_succ]

private abbrev atSlot (A : ℕ) (g : Fin s) (slot : Fin 2) : Fin (numeralWidth A+s*2) :=
  ⟨numeralWidth A+(slot.val+2*g.val), by have := g.isLt; have := slot.isLt; omega⟩

private def oldRef (A i : ℕ) (slot : Fin 2) (a : Fin i) :
    Fin (numeralWidth A+(slot.val+2*i)) :=
  ⟨numeralWidth A+(1+2*a.val), by have := a.isLt; omega⟩

private def fromPrefix (A i : ℕ) (slot : Fin 2) (a : Fin (numeralWidth A)) :
    Fin (numeralWidth A+(slot.val+2*i)) := a.castAdd _

private def refOrZero (A i : ℕ) (a : Option (Fin i × ExplicitReal.Weight)) :
    Fin (numeralWidth A+(0+2*i)) :=
  match a with
  | none => fromPrefix A i 0 0
  | some ref => oldRef A i 0 ref.1

private def partialRef (A i : ℕ) : Fin (numeralWidth A+(1+2*i)) :=
  ⟨numeralWidth A+(0+2*i), by omega⟩

private def block (A i : ℕ) (op : ExplicitReal.Gate V i) (slot : Fin 2) :
    Gate V (numeralWidth A+(slot.val+2*i)) :=
  match slot with
  | ⟨0,_⟩ => match op with
    | .affine _ terms => .add (refOrZero A i terms[0]?) (refOrZero A i terms[1]?)
    | _ => .add (fromPrefix A i 0 0) (fromPrefix A i 0 0)
  | ⟨1,_⟩ => match op with
    | .input x => .input x
    | .maximum a b => .maximum (oldRef A i 1 a) (oldRef A i 1 b)
    | .affine bias _ => .add (fromPrefix A i 1 (integerRef A bias.num)) (partialRef A i)
    | _ => .add (fromPrefix A i 1 0) (fromPrefix A i 1 0)
  | ⟨k+2,h⟩ => False.elim (by omega)

private abbrev slotEquiv : Fin s × Fin 2 ≃ Fin (s*2) := finProdFinEquiv

private noncomputable def compile (C : ExplicitReal.Circuit V s) (A : ℕ) : Circuit V (numeralWidth A+s*2) where
  gates := Fin.addCases (motive := fun g => Gate V g.val) (fun j => numeralGate j.val)
    (Equiv.piCongrLeft (fun j : Fin (s*2) => Gate V (numeralWidth A+j.val)) slotEquiv
      (fun p => block A p.1.val (C.gates p.1) p.2))
  output := atSlot A C.output 1

private theorem gate_prefix (C : ExplicitReal.Circuit V s) (A : ℕ) (j : Fin (numeralWidth A)) :
    (compile C A).gates (prefixWire (s*2) j) = numeralGate j.val := by
  simp only [compile, Fin.addCases_left]

private theorem gate_block (C : ExplicitReal.Circuit V s) (A : ℕ) (g : Fin s) (slot : Fin 2) :
    (compile C A).gates (atSlot A g slot) = block A g.val (C.gates g) slot := by
  change (compile C A).gates (Fin.natAdd (numeralWidth A) (slotEquiv (g,slot))) = _
  simp only [compile, Fin.addCases_right]
  exact Equiv.piCongrLeft_apply_apply (fun j : Fin (s*2) => Gate V (numeralWidth A+j.val))
    slotEquiv (fun p => block A p.1.val (C.gates p.1) p.2) (g,slot)

private theorem block_basis {i : ℕ} (A : ℕ) (op : ExplicitReal.Gate V i) (slot : Fin 2) :
    (block A i op slot).IsUnitConstantBasis := by
  fin_cases slot <;> cases op <;> trivial

private theorem block_no_constant {i : ℕ} (A : ℕ) (op : ExplicitReal.Gate V i) (slot : Fin 2) :
    block A i op slot ≠ .constant (-1) := by
  fin_cases slot <;> cases op <;> simp [block]

private theorem compile_shape (C : ExplicitReal.Circuit V s) (A : ℕ) :
    SharedMinusUnit (compile C A) := by
  have atTwo (g : Fin (numeralWidth A+s*2)) (gate : (compile C A).gates g = .constant (-1)) :
      g.val = 2 := by
    revert gate
    refine Fin.addCases (motive := fun j => (compile C A).gates j = .constant (-1) → j.val = 2)
      (fun j => ?_) (fun j => ?_) g
    · change (compile C A).gates (prefixWire (s*2) j) = .constant (-1) → j.val = 2
      rw [gate_prefix]
      exact negative_numeralGate j.val
    · obtain ⟨⟨i,slot⟩,rfl⟩ := slotEquiv.surjective j
      change (compile C A).gates (atSlot A i slot) = .constant (-1) → _
      rw [gate_block]
      exact fun impossible => (block_no_constant A (C.gates i) slot impossible).elim
  refine ⟨?_,fun a b hA hB => Fin.ext ((atTwo a hA).trans (atTwo b hB).symm)⟩
  intro g
  refine Fin.addCases (motive := fun j => ((compile C A).gates j).IsUnitConstantBasis)
    (fun j => ?_) (fun j => ?_) g
  · change ((compile C A).gates (prefixWire (s*2) j)).IsUnitConstantBasis
    rw [gate_prefix]
    exact numeralGate_basis j.val
  · obtain ⟨⟨i,slot⟩,rfl⟩ := slotEquiv.surjective j
    change ((compile C A).gates (atSlot A i slot)).IsUnitConstantBasis
    rw [gate_block]
    exact block_basis A (C.gates i) slot

private theorem two_ref_sum {i : ℕ} (terms : List (Fin i × ExplicitReal.Weight))
    (short : terms.length ≤ 2) (unit : ∀ a ∈ terms, a.2.val = 1) (val : Fin i → ℝ) :
    (terms[0]?.elim 0 fun a => val a.1) + (terms[1]?.elim 0 fun a => val a.1) =
      (terms.map fun a => (a.2.val:ℝ)*val a.1).sum := by
  rcases terms with _ | ⟨a,_ | ⟨b,tail⟩⟩
  · simp
  · have ua := unit a (by simp)
    simp [ua]
  · have empty : tail = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at short
      omega
    subst tail
    have ua := unit a (by simp)
    have ub := unit b (by simp)
    simp [ua,ub]

private theorem eval_compile (C : ExplicitReal.Circuit V s) (A : ℕ)
    (binary : ExplicitReal.BinaryMaxAffine C) (integral : ExplicitReal.IntegralUnitParameters C A)
    (w : V → ℝ) (g : Fin s) :
    eval (compile C A) w (atSlot A g 1) = ExplicitReal.eval C w g := by
  let D := compile C A
  have reads (slot : Fin 2) (a : Fin g.val) : eval D w (child (atSlot A g slot)
      (oldRef A g.val slot a)) = ExplicitReal.eval C w (ExplicitReal.child g a) :=
    eval_compile C A binary integral w (ExplicitReal.child g a)
  have readOptional (a : Option (Fin g.val × ExplicitReal.Weight)) :
      eval D w (child (atSlot A g 0) (refOrZero A g.val a)) =
        a.elim 0 (fun r => ExplicitReal.eval C w (ExplicitReal.child g r.1)) := by
    cases a with
    | none => exact eval_zero_leaf D (gate_prefix C A) w
    | some r => exact reads 0 r.1
  have admissible := binary g
  cases op : C.gates g with
  | input x => rw [eval, gate_block, op, ExplicitReal.eval, op]; rfl
  | maximum a b =>
    rw [eval, gate_block, op, ExplicitReal.eval, op]
    exact congrArg₂ max (reads 1 a) (reads 1 b)
  | clamp a | neg a | minimum a b => simp [op, ExplicitReal.Gate.IsBinaryMaxAffine] at admissible
  | affine bias terms =>
    have short : terms.length ≤ 2 := by simpa [op, ExplicitReal.Gate.IsBinaryMaxAffine] using admissible
    have unit := integral.2 g bias terms op
    have small := integral.1 bias (C.mem_parameters g (by rw [op]; simp [ExplicitReal.Gate.parameters]))
    have cast : (bias.num:ℝ) = (bias:ℝ) := by
      exact_mod_cast Rat.intCast_num_of_den_eq_one small.1
    have aux : eval D w (atSlot A g 0) =
        (terms.map fun a => (a.2.val:ℝ)*ExplicitReal.eval C w (ExplicitReal.child g a.1)).sum := by
      change eval (compile C A) w (atSlot A g 0) = _
      rw [eval, gate_block, op]
      change eval D w (child (atSlot A g 0) (refOrZero A g.val terms[0]?)) +
        eval D w (child (atSlot A g 0) (refOrZero A g.val terms[1]?)) = _
      rw [readOptional, readOptional]
      exact two_ref_sum terms short unit (fun a => ExplicitReal.eval C w (ExplicitReal.child g a))
    have biasValue : eval D w (prefixWire (s*2) (integerRef A bias.num)) = (bias:ℝ) :=
      (eval_integer_ref D (gate_prefix C A) w bias.num small.2).trans cast
    rw [eval, gate_block, op, ExplicitReal.eval, op]
    change eval D w (prefixWire (s*2) (integerRef A bias.num)) + eval D w (atSlot A g 0) = _
    rw [biasValue, aux]
termination_by g.val
decreasing_by exact ExplicitReal.child_lt _ _

/-- An integral unit-affine circuit over max compiles to binary addition and
maximum with shared unit constants, on all real input vectors. -/
theorem exists_shared_minus_of_binary_max_affine (C : ExplicitReal.Circuit V s) (A : ℕ)
    (binary : ExplicitReal.BinaryMaxAffine C) (integral : ExplicitReal.IntegralUnitParameters C A) :
    ∃ (t : ℕ) (D : Circuit V t), t ≤ 2*s+2*A+3 ∧ SharedMinusUnit D ∧
      ∀ w, eval D w D.output = ExplicitReal.eval C w C.output := by
  refine ⟨_, compile C A, by dsimp [numeralWidth]; omega, compile_shape C A, ?_⟩
  intro w
  exact eval_compile C A binary integral w C.output

end PEqualNP.ResolutionCover.ScaledMaxPlus
