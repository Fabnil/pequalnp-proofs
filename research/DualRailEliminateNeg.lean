import BooleanCliqueProbe

namespace PEqualNP.ResolutionCover.ExplicitReal.NegationElimination

open BoundedComplement (unitClamp)
open RationalSimulation (DescriptionBound)
open scoped BigOperators

variable {V : Type} {r s : ℕ}

/-- The signed input coordinates and two constants supplied by the prefix. -/
structure SignedTaps (V : Type) (r : ℕ) where
  plus : V → Fin r
  minus : V → Fin r
  zero : Fin r
  minusOne : Fin r

structure SignedTaps.Valid (taps : SignedTaps V r) (P : Circuit V r) (w : V → ℝ) : Prop where
  plusEval : ∀ v, eval P w (taps.plus v) = w v
  minusEval : ∀ v, eval P w (taps.minus v) = -(w v)
  zeroEval : eval P w taps.zero = 0
  minusOneEval : eval P w taps.minusOne = -1

abbrev prefixEmb (r s : ℕ) : Fin r ↪ Fin (r+s*3) := Fin.castAddEmb (s*3)

private abbrev slotEquiv (s : ℕ) : Fin s × Fin 3 ≃ Fin (s*3) := finProdFinEquiv

private abbrev blockLoc (r : ℕ) (g : Fin s) (k : Fin 3) : Fin (r+s*3) :=
  ⟨r+(k.val+3*g.val),by
    have before := g.isLt
    have slot := k.isLt
    omega⟩

abbrev plusLoc (r : ℕ) (g : Fin s) : Fin (r+s*3) := blockLoc r g 1
abbrev minusLoc (r : ℕ) (g : Fin s) : Fin (r+s*3) := blockLoc r g 2

private def prefixRef (j : ℕ) (k : Fin 3) (i : Fin r) : Fin (r+(k.val+3*j)) :=
  i.castAdd (k.val+3*j)

private def previousRef (r : ℕ) {j : ℕ} (k : Fin 3) (a : Fin j) (slot : Fin 3) :
    Fin (r+(k.val+3*j)) :=
  ⟨r+(slot.val+3*a.val),by
    have earlier := a.isLt
    have below := slot.isLt
    omega⟩

private def auxiliaryRef (r j : ℕ) : Fin (r+(2+3*j)) := ⟨r+(0+3*j),by omega⟩

@[simp] private theorem child_prefixRef (g : Fin s) (k : Fin 3) (i : Fin r) :
    child (blockLoc r g k) (prefixRef g.val k i) = prefixEmb r s i := rfl

@[simp] private theorem child_previousRef (g : Fin s) (k : Fin 3) (a : Fin g.val) (slot : Fin 3) :
    child (blockLoc r g k) (previousRef r k a slot) = blockLoc r (child g a) slot := rfl

@[simp] private theorem child_auxiliaryRef (r : ℕ) (g : Fin s) :
    child (minusLoc r g) (auxiliaryRef r g.val) = blockLoc r g 0 := rfl

private def emitAuxiliary (taps : SignedTaps V r) {j : ℕ} (op : Gate V j) :
    Gate V (r+(0+3*j)) :=
  match op with
  | .clamp a => .minimum (previousRef r 0 a 2) (prefixRef j 0 taps.zero)
  | _ => .affine 0 []

private def emitPositive (taps : SignedTaps V r) {j : ℕ} (op : Gate V j) :
    Gate V (r+(1+3*j)) :=
  match op with
  | .input v => .affine 0 [(prefixRef j 1 (taps.plus v), unitWeight)]
  | .affine bias terms => .affine bias (terms.map fun a => (previousRef r 1 a.1 1,a.2))
  | .clamp a => .clamp (previousRef r 1 a 1)
  | .minimum a b => .minimum (previousRef r 1 a 1) (previousRef r 1 b 1)
  | .maximum a b => .maximum (previousRef r 1 a 1) (previousRef r 1 b 1)
  | .neg a => .affine 1 [(previousRef r 1 a 2, unitWeight)]

private def emitNegative (taps : SignedTaps V r) {j : ℕ} (op : Gate V j) :
    Gate V (r+(2+3*j)) :=
  match op with
  | .input v => .affine 0 [(prefixRef j 2 (taps.minus v), unitWeight)]
  | .affine bias terms => .affine (-bias) (terms.map fun a => (previousRef r 2 a.1 2,a.2))
  | .clamp _ => .maximum (auxiliaryRef r j) (prefixRef j 2 taps.minusOne)
  | .minimum a b => .maximum (previousRef r 2 a 2) (previousRef r 2 b 2)
  | .maximum a b => .minimum (previousRef r 2 a 2) (previousRef r 2 b 2)
  | .neg a => .affine (-1) [(previousRef r 2 a 1, unitWeight)]

private def emitBlock (taps : SignedTaps V r) {j : ℕ} (op : Gate V j) (k : Fin 3) :
    Gate V (r+(k.val+3*j)) :=
  match k with
  | ⟨0,_⟩ => emitAuxiliary taps op
  | ⟨1,_⟩ => emitPositive taps op
  | ⟨2,_⟩ => emitNegative taps op
  | ⟨n+3,h⟩ => False.elim (by omega)

@[simp] private theorem block_auxiliary (taps : SignedTaps V r) {j : ℕ} (op : Gate V j) :
    emitBlock taps op 0 = emitAuxiliary taps op := rfl

@[simp] private theorem block_positive (taps : SignedTaps V r) {j : ℕ} (op : Gate V j) :
    emitBlock taps op 1 = emitPositive taps op := rfl

@[simp] private theorem block_negative (taps : SignedTaps V r) {j : ℕ} (op : Gate V j) :
    emitBlock taps op 2 = emitNegative taps op := rfl

private def suffixGates (C : Circuit V s) (taps : SignedTaps V r) :
    (i : Fin (s*3)) → Gate V (r+i.val) :=
  (Equiv.piCongrLeft (fun i : Fin (s*3) => Gate V (r+i.val)) (slotEquiv s))
    (fun p => emitBlock taps (C.gates p.1) p.2)

/-- Append three gates per source gate, retaining the prefix exactly. -/
def graft (P : Circuit V r) (C : Circuit V s) (taps : SignedTaps V r) : Circuit V (r+s*3) where
  gates := Fin.addCases (motive := fun i => Gate V i.val) P.gates (suffixGates C taps)
  output := plusLoc r C.output

theorem graft_gate_prefix (P : Circuit V r) (C : Circuit V s) (taps : SignedTaps V r)
    (i : Fin r) : (graft P C taps).gates (prefixEmb r s i) = P.gates i := by
  change (graft P C taps).gates (i.castAdd (s*3)) = _
  simp only [graft,Fin.addCases_left]

private theorem graft_gate_block (P : Circuit V r) (C : Circuit V s) (taps : SignedTaps V r)
    (g : Fin s) (k : Fin 3) :
    (graft P C taps).gates (blockLoc r g k) = emitBlock taps (C.gates g) k := by
  change (graft P C taps).gates (Fin.natAdd r (slotEquiv s (g,k))) = _
  simp only [graft,Fin.addCases_right]
  exact Equiv.piCongrLeft_apply_apply (fun i : Fin (s*3) => Gate V (r+i.val)) (slotEquiv s)
    (fun p => emitBlock taps (C.gates p.1) p.2) (g,k)

theorem eval_graft_prefix (P : Circuit V r) (C : Circuit V s) (taps : SignedTaps V r)
    (w : V → ℝ) (i : Fin r) :
    eval (graft P C taps) w (prefixEmb r s i) = eval P w i := by
  change eval (graft P C taps) w (i.castAdd (s*3)) = _
  have prior (a : Fin i.val) :
      eval (graft P C taps) w (child (i.castAdd (s*3)) a) = eval P w (child i a) :=
    eval_graft_prefix P C taps w (child i a)
  have gate : (graft P C taps).gates (i.castAdd (s*3)) = P.gates i := graft_gate_prefix P C taps i
  conv_lhs => rw [eval,gate]
  conv_rhs => rw [eval]
  cases P.gates i
  all_goals simp only [prior]
  rfl
termination_by i.val
decreasing_by exact child_lt _ _

private theorem eval_graft_castAdd (P : Circuit V r) (C : Circuit V s) (taps : SignedTaps V r)
    (w : V → ℝ) (i : Fin r) :
    eval (graft P C taps) w (i.castAdd (s*3)) = eval P w i :=
  eval_graft_prefix P C taps w i

private theorem neg_unitClamp (x : ℝ) : max (min (-x) 0) (-1) = -unitClamp x := by
  calc
    _ = max (min (-(0:ℝ)) (-x)) (-(1:ℝ)) := by rw [neg_zero,min_comm]
    _ = max (-(max 0 x)) (-(1:ℝ)) := by rw [min_neg_neg]
    _ = -min 1 (max 0 x) := by rw [max_neg_neg,min_comm]
    _ = _ := rfl

private theorem sum_signed_terms {j : ℕ} (terms : List (Fin j × Weight)) (x : Fin j → ℝ) :
    (terms.map fun a => (a.2.val:ℝ)*(-x a.1)).sum =
      -(terms.map fun a => (a.2.val:ℝ)*x a.1).sum := by
  induction terms with
  | nil => simp
  | cons a terms ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,mul_neg,neg_add]

/-- The two output wires of every block give opposite signed values. -/
theorem eval_graft_rails (P : Circuit V r) (C : Circuit V s) (taps : SignedTaps V r)
    (w : V → ℝ) (valid : taps.Valid P w) (g : Fin s) :
    eval (graft P C taps) w (plusLoc r g) = eval C w g ∧
      eval (graft P C taps) w (minusLoc r g) = -eval C w g := by
  have prior (a : Fin g.val) :=
    eval_graft_rails P C taps w valid (child g a)
  have positive (a : Fin g.val) :
      eval (graft P C taps) w (plusLoc r (child g a)) = eval C w (child g a) := (prior a).1
  have negative (a : Fin g.val) :
      eval (graft P C taps) w (minusLoc r (child g a)) = -eval C w (child g a) := (prior a).2
  have auxiliary (a : Fin g.val) (shape : C.gates g = .clamp a) :
      eval (graft P C taps) w (blockLoc r g 0) = min (-eval C w (child g a)) 0 := by
    rw [eval,graft_gate_block,block_auxiliary,shape]
    simp [emitAuxiliary,negative,eval_graft_castAdd,valid.zeroEval]
  constructor
  · conv_lhs => rw [eval,graft_gate_block,block_positive]
    conv_rhs => rw [eval]
    cases C.gates g with
    | input v => simp [emitPositive,unitWeight,eval_graft_castAdd,valid.plusEval]
    | affine bias terms => simp [emitPositive,List.map_map,Function.comp_def,positive]
    | clamp a => simp [emitPositive,positive]
    | minimum a b => simp [emitPositive,positive]
    | maximum a b => simp [emitPositive,positive]
    | neg a => simp [emitPositive,unitWeight,negative,sub_eq_add_neg]
  · conv_lhs => rw [eval,graft_gate_block,block_negative]
    conv_rhs => arg 1; rw [eval]
    cases shape : C.gates g with
    | input v => simp [emitNegative,unitWeight,eval_graft_castAdd,valid.minusEval]
    | affine bias terms =>
      simp only [emitNegative,List.map_map,Function.comp_def,child_previousRef,negative,Rat.cast_neg]
      rw [sum_signed_terms terms (fun a => eval C w (child g a))]
      ring
    | clamp a =>
      simp only [emitNegative,child_auxiliaryRef,child_prefixRef,auxiliary a shape,
        eval_graft_prefix,valid.minusOneEval]
      exact neg_unitClamp _
    | minimum a b => simp [emitNegative,negative,max_neg_neg]
    | maximum a b => simp [emitNegative,negative,min_neg_neg]
    | neg a => simp [emitNegative,unitWeight,positive] <;> ring
termination_by g.val
decreasing_by exact child_lt _ _

theorem eval_graft_output (P : Circuit V r) (C : Circuit V s) (taps : SignedTaps V r)
    (w : V → ℝ) (valid : taps.Valid P w) :
    eval (graft P C taps) w (graft P C taps).output = eval C w C.output :=
  (eval_graft_rails P C taps w valid C.output).1

private theorem emitBlock_isNot (taps : SignedTaps V r) {j : ℕ} (op : Gate V j) (k : Fin 3) :
    (emitBlock taps op k).isNot = false := by
  fin_cases k <;> cases op <;> rfl

theorem notGates_graft (P : Circuit V r) (C : Circuit V s) (taps : SignedTaps V r) :
    (graft P C taps).notGates = P.notGates.map (prefixEmb r s) := by
  ext g
  refine Fin.addCases (motive := fun h =>
    h ∈ (graft P C taps).notGates ↔ h ∈ P.notGates.map (prefixEmb r s)) ?_ ?_ g
  · intro i
    change prefixEmb r s i ∈ (graft P C taps).notGates ↔
      prefixEmb r s i ∈ P.notGates.map (prefixEmb r s)
    simp only [Finset.mem_map',Circuit.mem_notGates,graft_gate_prefix]
    rfl
  · intro i
    obtain ⟨⟨g,k⟩,rfl⟩ := (slotEquiv s).surjective i
    change blockLoc r g k ∈ (graft P C taps).notGates ↔
      blockLoc r g k ∈ P.notGates.map (prefixEmb r s)
    apply iff_of_false
    · rw [Circuit.mem_notGates,graft_gate_block,emitBlock_isNot]
      decide
    · intro member
      obtain ⟨i,_,equal⟩ := Finset.mem_map.mp member
      have same : i.val = r+(k.val+3*g.val) := congrArg Fin.val equal
      have below := i.isLt
      omega

private theorem sum_graft_gates (P : Circuit V r) (C : Circuit V s) (taps : SignedTaps V r)
    (cost : ∀ {j : ℕ}, Gate V j → ℕ) :
    (∑ g : Fin (r+s*3), cost ((graft P C taps).gates g)) =
      (∑ i : Fin r, cost (P.gates i)) +
        ∑ g : Fin s, (cost (emitAuxiliary taps (C.gates g)) +
          cost (emitPositive taps (C.gates g)) + cost (emitNegative taps (C.gates g))) := by
  rw [Fin.sum_univ_add]
  change (∑ i : Fin r, cost ((graft P C taps).gates (prefixEmb r s i))) +
    (∑ i : Fin (s*3), cost ((graft P C taps).gates (Fin.natAdd r i))) = _
  simp only [graft_gate_prefix]
  congr 1
  rw [← Equiv.sum_comp (slotEquiv s),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  change (∑ k : Fin 3, cost ((graft P C taps).gates (blockLoc r g k))) = _
  simp only [Fin.sum_univ_three,graft_gate_block,block_auxiliary,block_positive,block_negative]

private theorem readCount_graft_le (P : Circuit V r) (C : Circuit V s) (taps : SignedTaps V r) :
    (graft P C taps).readCount ≤ P.readCount+(2*C.readCount+3*s) := by
  unfold Circuit.readCount
  rw [sum_graft_gates P C taps Gate.readCount]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ g : Fin s, (2*(C.gates g).readCount+3) := Finset.sum_le_sum fun g _ => by
      cases C.gates g <;> simp [emitAuxiliary,emitPositive,emitNegative,Gate.readCount]
      omega
    _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum,Nat.mul_comm]

private def denomWidth (a : ℚ) : ℕ := a.den.log2+1

private def gateDenomWidth {j : ℕ} (g : Gate V j) : ℕ := (g.parameters.map denomWidth).sum

private theorem denomWidth_flatten (L : List (List ℚ)) :
    (L.flatten.map denomWidth).sum = (L.map fun l => (l.map denomWidth).sum).sum := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    simp only [List.flatten_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    rw [ih]

private theorem denomWidth_circuit (C : Circuit V s) :
    (C.parameters.map denomWidth).sum = ∑ g : Fin s, gateDenomWidth (C.gates g) := by
  rw [Circuit.parameters,denomWidth_flatten,List.map_ofFn,List.sum_ofFn]
  rfl

private theorem denomWidth_block_le (taps : SignedTaps V r) {j : ℕ} (op : Gate V j) :
    gateDenomWidth (emitAuxiliary taps op) + gateDenomWidth (emitPositive taps op) +
      gateDenomWidth (emitNegative taps op) ≤ 2*gateDenomWidth op+5 := by
  cases op <;> simp [gateDenomWidth,emitAuxiliary,emitPositive,emitNegative,Gate.parameters,
    denomWidth,unitWeight,List.map_map,Function.comp_def]
  omega

private theorem denomWidth_graft_le (P : Circuit V r) (C : Circuit V s) (taps : SignedTaps V r) :
    ((graft P C taps).parameters.map denomWidth).sum ≤
      (P.parameters.map denomWidth).sum+(2*(C.parameters.map denomWidth).sum+5*s) := by
  simp only [denomWidth_circuit,sum_graft_gates P C taps gateDenomWidth]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ g : Fin s, (2*gateDenomWidth (C.gates g)+5) :=
      Finset.sum_le_sum fun g _ => denomWidth_block_le taps (C.gates g)
    _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum,Nat.mul_comm]

private theorem emitBlock_parameters (taps : SignedTaps V r) {j : ℕ} (op : Gate V j) (k : Fin 3)
    {a : ℚ} (member : a ∈ (emitBlock taps op k).parameters) :
    a ∈ op.parameters ∨ -a ∈ op.parameters ∨ a = 0 ∨ a = 1 ∨ a = -1 := by
  fin_cases k <;> cases op <;>
    simp [emitBlock,emitAuxiliary,emitPositive,emitNegative,Gate.parameters,unitWeight,
      List.map_map,Function.comp_def] at member ⊢ <;> try tauto
  · exact .inl member
  · rcases member with rfl | hit
    · simp
    · exact .inl (.inr hit)

theorem graft_descriptionBound (P : Circuit V r) (C : Circuit V s) (taps : SignedTaps V r)
    {Q S : ℕ} (prefixBound : DescriptionBound P Q) (sourceBound : DescriptionBound C S) :
    DescriptionBound (graft P C taps) (Q+7*S) := by
  constructor
  · have hp := prefixBound.gates
    have hc := sourceBound.gates
    omega
  · have hp := prefixBound.references
    have hc := sourceBound.references
    have hs := sourceBound.gates
    have total := readCount_graft_le P C taps
    omega
  · change ((graft P C taps).parameters.map denomWidth).sum ≤ _
    have hp : (P.parameters.map denomWidth).sum ≤ Q := prefixBound.denominatorBits
    have hc : (C.parameters.map denomWidth).sum ≤ S := sourceBound.denominatorBits
    have hs := sourceBound.gates
    have total := denomWidth_graft_le P C taps
    omega
  · have powPrefix : 2^Q ≤ 2^(Q+7*S) := Nat.pow_le_pow_right (by decide) (by omega)
    have powSource : 2^S ≤ 2^(Q+7*S) := Nat.pow_le_pow_right (by decide) (by omega)
    intro a member
    obtain ⟨terms,source,inside⟩ := List.mem_flatten.mp member
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp source
    revert inside
    refine Fin.addCases (motive := fun g =>
      a ∈ ((graft P C taps).gates g).parameters → a.num.natAbs ≤ 2^(Q+7*S)) ?_ ?_ i
    · intro g member
      change a ∈ ((graft P C taps).gates (prefixEmb r s g)).parameters at member
      rw [graft_gate_prefix] at member
      exact (prefixBound.numeratorAbs a (P.mem_parameters g member)).trans powPrefix
    · intro g
      obtain ⟨⟨i,k⟩,rfl⟩ := (slotEquiv s).surjective g
      intro member
      change a ∈ ((graft P C taps).gates (blockLoc r i k)).parameters at member
      rw [graft_gate_block] at member
      rcases emitBlock_parameters taps (C.gates i) k member with old | negated | rfl | rfl | rfl
      · exact (sourceBound.numeratorAbs _ (C.mem_parameters i old)).trans powSource
      · have h := (sourceBound.numeratorAbs _ (C.mem_parameters i negated)).trans powSource
        simpa only [Rat.num_neg_eq_neg_num,Int.natAbs_neg] using h
      · simp
      · simpa using Nat.one_le_two_pow (n := Q+7*S)
      · simpa [Rat.num_neg_eq_neg_num] using Nat.one_le_two_pow (n := Q+7*S)

end PEqualNP.ResolutionCover.ExplicitReal.NegationElimination
