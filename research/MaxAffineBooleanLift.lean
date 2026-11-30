import MaxAffineInputRails
import ExplicitRealCompiler
import BooleanRealLift

namespace PEqualNP.ResolutionCover.ExplicitReal

/-- Parameters are small integers, and each affine reference has coefficient one. -/
def IntegralUnitParameters {V : Type} {s : ℕ} (C : Circuit V s) (A : ℕ) : Prop :=
  (∀ a ∈ C.parameters, a.den=1 ∧ a.num.natAbs≤A) ∧
    ∀ (g : Fin s) (bias : ℚ) (terms : List (Fin g.val × Weight)),
      C.gates g = .affine bias terms → ∀ t ∈ terms, t.2.val=1

end PEqualNP.ResolutionCover.ExplicitReal

namespace PEqualNP.ResolutionCover.ExplicitReal.MaxAffineLift

open DualRail (Instr run exists_minMax_suffix_of_hasLitSize)
open BooleanLift (tappedBits decodeWeights)
open MonotoneReal (bitValue)
open RationalSimulation (DescriptionBound)
open PEqualNP.MetaComplexity (HasCircuitSize)
open PEqualNP.Outside.L_meta_9022_aux.DualB (dualRail)
open scoped BigOperators

variable {V : Type} {s n : ℕ}

private abbrev Lit (x : ℝ) : Prop := x = 0 ∨ x = 1

private theorem getD_lit (xs : List ℝ) (binary : ∀ x ∈ xs, Lit x) (i : ℕ) :
    Lit (xs.getD i 0) := by
  by_cases h : i < xs.length
  · rw [List.getD_eq_getElem _ _ h]
    exact binary _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Or.inl rfl

private theorem run_lit (code : List Instr) (xs : List ℝ) (binary : ∀ x ∈ xs, Lit x) :
    ∀ x ∈ run code xs, Lit x := by
  induction code generalizing xs with
  | nil => exact binary
  | cons op rest ih =>
    have bit : Lit (op.eval xs) := by
      cases op with
      | constant b => cases b <;> simp [Instr.eval, bitValue, Lit]
      | copy i => exact getD_lit xs binary i
      | minimum i j | maximum i j =>
        rcases getD_lit xs binary i with hi | hi <;> rcases getD_lit xs binary j with hj | hj <;>
          simp only [Instr.eval, hi, hj, Lit] <;> norm_num
    exact ih (xs ++ [op.eval xs]) (by
      intro y mem
      rcases List.mem_append.mp mem with old | fresh
      · exact binary y old
      · simpa only [List.mem_singleton.mp fresh] using bit)

private theorem min_lit_eq_max_affine {x y : ℝ} (hx : Lit x) (hy : Lit y) :
    max (-(1 : ℝ) + (x + y)) 0 = min x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private abbrev slotEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (m*2) := finProdFinEquiv

private abbrev atSlot (s : ℕ) {m : ℕ} (i : Fin m) (slot : Fin 2) : Fin (s+m*2) :=
  ⟨s+(slot.val+2*i.val), by have := i.isLt; have := slot.isLt; omega⟩

private def resolve (taps : Fin n → Fin s) (zero : Fin s) (i k : ℕ) : Fin (s+i*2) :=
  if input : k < n then (taps ⟨k, input⟩).castAdd (i*2)
  else if earlier : k-n < i then atSlot s (⟨k-n, earlier⟩ : Fin i) 1
  else zero.castAdd (i*2)

private def beforeSlot (i : ℕ) (slot : Fin 2) (wire : Fin (s+i*2)) : Fin (s+(slot.val+2*i)) :=
  ⟨wire.val, by have := wire.isLt; omega⟩

private def block (taps : Fin n → Fin s) (zero : Fin s) (i : ℕ) (op : Instr) (slot : Fin 2) :
    Gate V (s+(slot.val+2*i)) :=
  match slot with
  | ⟨0, _⟩ => match op with
    | .minimum a b =>
      .affine (-1) [(beforeSlot i 0 (resolve taps zero i a), unitWeight),
        (beforeSlot i 0 (resolve taps zero i b), unitWeight)]
    | _ => .affine 0 []
  | ⟨1, _⟩ => match op with
    | .minimum _ _ => .maximum ⟨s+(0+2*i), by change s+(0+2*i) < s+(1+2*i); omega⟩
        (zero.castAdd (1+2*i))
    | .maximum a b => .maximum (beforeSlot i 1 (resolve taps zero i a))
        (beforeSlot i 1 (resolve taps zero i b))
    | .copy a => .affine 0 [(beforeSlot i 1 (resolve taps zero i a), unitWeight)]
    | .constant b => .affine (if b then 1 else 0) []
  | ⟨k+2, h⟩ => False.elim (by omega)

private def graft (P : Circuit V s) (taps : Fin n → Fin s) (zero : Fin s)
    (code : List Instr) (out : ℕ) : Circuit V (s+code.length*2) where
  gates := Fin.addCases (motive := fun g => Gate V g.val) P.gates
    ((Equiv.piCongrLeft (fun j : Fin (code.length*2) => Gate V (s+j.val)) (slotEquiv code.length))
      (fun p => block taps zero p.1.val (code.get p.1) p.2))
  output := resolve taps zero code.length out

private theorem gate_prefix (P : Circuit V s) (taps : Fin n → Fin s) (zero : Fin s)
    (code : List Instr) (out : ℕ) (g : Fin s) :
    (graft P taps zero code out).gates (g.castAdd (code.length*2)) = P.gates g := by
  simp only [graft, Fin.addCases_left]

private theorem gate_block (P : Circuit V s) (taps : Fin n → Fin s) (zero : Fin s)
    (code : List Instr) (out : ℕ) (i : Fin code.length) (slot : Fin 2) :
    (graft P taps zero code out).gates (atSlot s i slot) = block taps zero i.val (code.get i) slot := by
  change (graft P taps zero code out).gates (Fin.natAdd s (slotEquiv code.length (i, slot))) = _
  simp only [graft, Fin.addCases_right]
  exact Equiv.piCongrLeft_apply_apply (fun j : Fin (code.length*2) => Gate V (s+j.val))
    (slotEquiv code.length)
    (fun p => block taps zero p.1.val (code.get p.1) p.2) (i, slot)

private theorem eval_prefix (P : Circuit V s) (taps : Fin n → Fin s) (zero : Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) (g : Fin s) :
    eval (graft P taps zero code out) w (g.castAdd (code.length*2)) = eval P w g := by
  have prior (a : Fin g.val) :
      eval (graft P taps zero code out) w (child (g.castAdd (code.length*2)) a) =
        eval P w (child g a) := eval_prefix P taps zero code out w (child g a)
  conv_lhs => rw [eval, gate_prefix]
  conv_rhs => rw [eval]
  cases P.gates g <;> simp only [prior]
  rfl
termination_by g.val
decreasing_by exact child_lt _ _

private noncomputable def start (P : Circuit V s) (taps : Fin n → Fin s) (w : V → ℝ) : List ℝ :=
  List.ofFn fun i => eval P w (taps i)

private noncomputable def values (P : Circuit V s) (taps : Fin n → Fin s) (zero : Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) (i : ℕ) (hi : i ≤ code.length) : List ℝ :=
  start P taps w ++ List.ofFn (fun j : Fin i =>
    eval (graft P taps zero code out) w (atSlot s (Fin.castLE hi j) 1))

private theorem read_ofFn {m : ℕ} (f : Fin m → ℝ) (i : Fin m) :
    (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem eval_resolve (P : Circuit V s) (taps : Fin n → Fin s) (zero : Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) (hz : eval P w zero = 0)
    (i : ℕ) (hi : i ≤ code.length) (k : ℕ) :
    eval (graft P taps zero code out) w
        (Fin.castLE (Nat.add_le_add_left (Nat.mul_le_mul_right 2 hi) s) (resolve taps zero i k)) =
      (values P taps zero code out w i hi).getD k 0 := by
  have startLength : (start P taps w).length = n := by simp [start]
  by_cases input : k < n
  · rw [resolve, dite_eq_left input]
    change eval (graft P taps zero code out) w ((taps ⟨k, input⟩).castAdd (code.length*2)) = _
    rw [eval_prefix, values, List.getD_append (start P taps w) _ 0 k (by omega)]
    exact (read_ofFn (fun a => eval P w (taps a)) ⟨k, input⟩).symm
  · by_cases earlier : k-n < i
    · let j : Fin i := ⟨k-n, earlier⟩
      rw [resolve, dite_eq_right input, dite_eq_left earlier]
      change eval (graft P taps zero code out) w (atSlot s (Fin.castLE hi j) 1) = _
      rw [values, List.getD_append_right (start P taps w) _ 0 k (by omega), startLength]
      exact (read_ofFn (fun a : Fin i => eval (graft P taps zero code out) w
        (atSlot s (Fin.castLE hi a) 1)) j).symm
    · rw [resolve, dite_eq_right input, dite_eq_right earlier]
      change eval (graft P taps zero code out) w (zero.castAdd (code.length*2)) = _
      rw [eval_prefix, hz]
      symm
      apply List.getD_eq_default
      simp only [values, List.length_append, List.length_ofFn, startLength]
      omega

private theorem eval_instruction (P : Circuit V s) (taps : Fin n → Fin s) (zero : Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) (hz : eval P w zero = 0) (i : Fin code.length)
    (bits : ∀ k, Lit ((values P taps zero code out w i.val i.isLt.le).getD k 0)) :
    eval (graft P taps zero code out) w (atSlot s i 1) =
      (code.get i).eval (values P taps zero code out w i.val i.isLt.le) := by
  let C := graft P taps zero code out
  let vs := values P taps zero code out w i.val i.isLt.le
  have wire (slot : Fin 2) (k : ℕ) :
      eval C w (child (atSlot s i slot) (beforeSlot i.val slot (resolve taps zero i.val k))) =
        vs.getD k 0 := eval_resolve P taps zero code out w hz i.val i.isLt.le k
  have constant : eval C w (zero.castAdd (code.length*2)) = 0 := by
    exact (eval_prefix P taps zero code out w zero).trans hz
  have unit : (unitWeight.val : ℝ) = 1 := by norm_num [unitWeight]
  rw [eval, gate_block]
  cases op : code.get i with
  | constant b => cases b <;> simp [block, Instr.eval, bitValue, List.map_nil, List.sum_nil]
  | copy k =>
    simp only [block, Instr.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      unit, one_mul, add_zero, Rat.cast_zero, zero_add]
    exact wire 1 k
  | maximum a b => simp only [block, Instr.eval, wire, C, vs]
  | minimum a b =>
    change max (eval C w (atSlot s i 0)) (eval C w (zero.castAdd (code.length*2))) = _
    have aux : eval C w (atSlot s i 0) = -(1 : ℝ) + (vs.getD a 0 + vs.getD b 0) := by
      change eval (graft P taps zero code out) w (atSlot s i 0) = _
      rw [eval, gate_block, op]
      simp only [block, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        unit, one_mul, add_zero, Rat.cast_neg, Rat.cast_one]
      rw [wire 0 a, wire 0 b]
    rw [aux, constant]
    exact min_lit_eq_max_affine (bits a) (bits b)

private theorem run_take_values (P : Circuit V s) (taps : Fin n → Fin s) (zero : Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) (hz : eval P w zero = 0)
    (initial : ∀ x ∈ start P taps w, Lit x) (i : ℕ) (hi : i ≤ code.length) :
    run (code.take i) (start P taps w) = values P taps zero code out w i hi := by
  induction i with
  | zero => simp [run, values]
  | succ i ih =>
    have before : i < code.length := by omega
    let j : Fin code.length := ⟨i, before⟩
    rw [List.take_succ_eq_append_getElem before]
    change run (code.take i ++ [code.get j]) (start P taps w) = _
    have readsBits : ∀ k, Lit ((values P taps zero code out w i before.le).getD k 0) := by
      rw [← ih before.le]
      exact getD_lit _ (run_lit _ _ initial)
    have step : run (code.take i ++ [code.get j]) (start P taps w) =
        run (code.take i) (start P taps w) ++
          [(code.get j).eval (run (code.take i) (start P taps w))] := by simp [run]
    rw [step, ih before.le, ← eval_instruction P taps zero code out w hz j readsBits]
    unfold values
    rw [List.ofFn_succ_last, List.append_assoc]
    rfl

private theorem eval_output (P : Circuit V s) (taps : Fin n → Fin s) (zero : Fin s)
    (code : List Instr) (out : ℕ) (w : V → ℝ) (hz : eval P w zero = 0)
    (initial : ∀ x ∈ start P taps w, Lit x) :
    eval (graft P taps zero code out) w (graft P taps zero code out).output =
      (run code (start P taps w)).getD out 0 := by
  have step := eval_resolve P taps zero code out w hz code.length le_rfl out
  rw [← run_take_values P taps zero code out w hz initial code.length le_rfl, List.take_length] at step
  exact step

private theorem graft_shape (P : Circuit V s) (taps : Fin n → Fin s) (zero : Fin s)
    (code : List Instr) (out : ℕ) (shape : BinaryMaxAffine P) :
    BinaryMaxAffine (graft P taps zero code out) := by
  intro g
  refine Fin.addCases (motive := fun i => ((graft P taps zero code out).gates i).IsBinaryMaxAffine)
    (fun i => ?_) (fun j => ?_) g
  · rw [gate_prefix]
    exact shape i
  · obtain ⟨⟨i, slot⟩, rfl⟩ := (slotEquiv code.length).surjective j
    change ((graft P taps zero code out).gates (atSlot s i slot)).IsBinaryMaxAffine
    rw [gate_block]
    fin_cases slot <;> cases code.get i <;>
      simp [block, Gate.IsBinaryMaxAffine, List.length_cons, List.length_nil]

private theorem sum_gates (P : Circuit V s) (taps : Fin n → Fin s) (zero : Fin s)
    (code : List Instr) (out : ℕ) (cost : ∀ {j : ℕ}, Gate V j → ℕ) :
    (∑ g : Fin (s+code.length*2), cost ((graft P taps zero code out).gates g)) =
      (∑ i : Fin s, cost (P.gates i)) +
        ∑ i : Fin code.length, (cost (block taps zero i.val (code.get i) 0) +
          cost (block taps zero i.val (code.get i) 1)) := by
  rw [Fin.sum_univ_add]
  simp only [gate_prefix]
  congr 1
  rw [← Equiv.sum_comp (slotEquiv code.length), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ slot : Fin 2, cost ((graft P taps zero code out).gates (atSlot s i slot))) = _
  simp only [Fin.sum_univ_two, gate_block]

private def denomCost (a : ℚ) : ℕ := a.den.log2 + 1

private def gateDenomCost {j : ℕ} (g : Gate V j) : ℕ := (g.parameters.map denomCost).sum

private theorem denom_sum (C : Circuit V s) :
    (C.parameters.map denomCost).sum = ∑ g : Fin s, gateDenomCost (C.gates g) := by
  have flatten (L : List (List ℚ)) : (L.flatten.map denomCost).sum =
      (L.map fun l => (l.map denomCost).sum).sum := by
    induction L with
    | nil => rfl
    | cons l L ih => simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih]
  rw [Circuit.parameters, flatten, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem block_parameter_small (taps : Fin n → Fin s) (zero : Fin s) (i : ℕ)
    (op : Instr) (slot : Fin 2) (a : ℚ)
    (member : a ∈ (block (V := V) taps zero i op slot).parameters) :
    a.den=1 ∧ a.num.natAbs≤1 := by
  fin_cases slot <;> cases op <;> simp [block, Gate.parameters, unitWeight] at member
  all_goals first | (subst a; decide) | (rcases member with rfl | rfl <;> decide) |
    (split at member <;> subst a <;> decide)

private theorem graft_description (P : Circuit V s) (taps : Fin n → Fin s) (zero : Fin s)
    (code : List Instr) (out : ℕ) {Q : ℕ} (base : DescriptionBound P Q) :
    DescriptionBound (graft P taps zero code out) (Q+4*code.length) := by
  constructor
  · have := base.gates
    omega
  · unfold Circuit.readCount
    rw [sum_gates]
    have refs : (∑ i : Fin code.length, ((block (V := V) taps zero i.val (code.get i) 0).readCount +
        (block (V := V) taps zero i.val (code.get i) 1).readCount)) ≤ 4*code.length := by
      calc
        _ ≤ ∑ _ : Fin code.length, 4 := Finset.sum_le_sum fun i _ => by
          cases code.get i <;> simp [block, Gate.readCount]
        _ = _ := by simp [Nat.mul_comm]
    exact Nat.add_le_add base.references refs
  · change ((graft P taps zero code out).parameters.map denomCost).sum ≤ _
    rw [denom_sum, sum_gates]
    have suffix : (∑ i : Fin code.length,
        (gateDenomCost (block (V := V) taps zero i.val (code.get i) 0) +
          gateDenomCost (block (V := V) taps zero i.val (code.get i) 1))) ≤ 4*code.length := by
      calc
        _ ≤ ∑ _ : Fin code.length, 4 := Finset.sum_le_sum fun i _ => by
          cases code.get i with
          | constant b => cases b <;> norm_num [block, gateDenomCost, denomCost, Gate.parameters]
          | copy _ | maximum _ _ | minimum _ _ =>
            norm_num [block, gateDenomCost, denomCost, Gate.parameters, unitWeight]
        _ = _ := by simp [Nat.mul_comm]
    rw [← denom_sum]
    exact Nat.add_le_add base.denominatorBits suffix
  · intro a member
    obtain ⟨l, chosen, inside⟩ := List.mem_flatten.mp member
    obtain ⟨g, rfl⟩ := List.mem_ofFn.mp chosen
    revert inside
    refine Fin.addCases (motive := fun i =>
      a ∈ ((graft P taps zero code out).gates i).parameters → a.num.natAbs ≤ 2^(Q+4*code.length))
      (fun i => ?_) (fun j => ?_) g
    · rw [gate_prefix]
      exact fun h => (base.numeratorAbs a (P.mem_parameters i h)).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    · obtain ⟨⟨i, slot⟩, rfl⟩ := (slotEquiv code.length).surjective j
      change a ∈ ((graft P taps zero code out).gates (atSlot s i slot)).parameters → _
      rw [gate_block]
      exact fun h => (block_parameter_small taps zero i.val (code.get i) slot a h).2.trans Nat.one_le_two_pow

private def gate_has_unit_coefficients {j : ℕ} (gate : Gate V j) : Prop :=
  match gate with
  | .affine _ refs => ∀ t ∈ refs, t.2.val=1
  | _ => True

private theorem block_has_unit_coefficients (taps : Fin n → Fin s) (zero : Fin s) (i : ℕ)
    (op : Instr) (slot : Fin 2) :
    gate_has_unit_coefficients (block (V:=V) taps zero i op slot) := by
  fin_cases slot <;> cases op <;> simp [block,gate_has_unit_coefficients,unitWeight]

private theorem graft_integral_unit (P : Circuit V s) (taps : Fin n → Fin s) (zero : Fin s)
    (code : List Instr) (out : ℕ) {A : ℕ} (one : 1≤A) (base : IntegralUnitParameters P A) :
    IntegralUnitParameters (graft P taps zero code out) A := by
  constructor
  · intro a member
    obtain ⟨l,chosen,inside⟩ := List.mem_flatten.mp member
    obtain ⟨g,rfl⟩ := List.mem_ofFn.mp chosen
    revert inside
    refine Fin.addCases (motive := fun i =>
      a ∈ ((graft P taps zero code out).gates i).parameters → a.den=1 ∧ a.num.natAbs≤A)
      (fun i => ?_) (fun j => ?_) g
    · rw [gate_prefix]
      exact fun h => base.1 a (P.mem_parameters i h)
    · obtain ⟨⟨i,slot⟩,rfl⟩ := (slotEquiv code.length).surjective j
      change a ∈ ((graft P taps zero code out).gates (atSlot s i slot)).parameters →
        a.den=1 ∧ a.num.natAbs≤A
      rw [gate_block]
      intro h
      obtain ⟨den,small⟩ := block_parameter_small taps zero i.val (code.get i) slot a h
      exact ⟨den,small.trans one⟩
  · intro g
    refine Fin.addCases (motive := fun j =>
      ∀ (bias : ℚ) (terms : List (Fin j.val × Weight)),
        (graft P taps zero code out).gates j = .affine bias terms → ∀ t ∈ terms, t.2.val=1)
      (fun i => ?_) (fun j => ?_) g
    · rw [gate_prefix]
      exact base.2 i
    · obtain ⟨⟨i,slot⟩,rfl⟩ := (slotEquiv code.length).surjective j
      change ∀ (bias : ℚ) (terms : List (Fin (atSlot s i slot).val × Weight)),
        (graft P taps zero code out).gates (atSlot s i slot) = .affine bias terms →
          ∀ t ∈ terms, t.2.val=1
      rw [gate_block]
      intro bias terms same
      have coefficients := block_has_unit_coefficients (V:=V) taps zero i.val (code.get i) slot
      rw [same] at coefficients
      exact coefficients

/-- Graft a Boolean circuit onto a prefix providing a positive and negative
wire for each Boolean input and a zero wire. The output is Boolean whenever
all input wires are Boolean, even if the wire pairs disagree as literals. -/
theorem exists_boolean_lift_from_rails (P : Circuit V s) (pos neg : Fin n → Fin s)
    (zero : Fin s) {A S g : ℕ} {f : (Fin n → Bool) → Bool} (small : HasCircuitSize n f g)
    (shape : BinaryMaxAffine P) (parameters : IntegralUnitParameters P A) (one : 1 ≤ A)
    (description : DescriptionBound P S) (zero_eval : ∀ w, eval P w zero = 0) :
    ∃ (t : ℕ) (C : Circuit V t), BinaryMaxAffine C ∧ IntegralUnitParameters C A ∧
      DescriptionBound C (S+8*g) ∧
      (∀ (w : V → ℝ) (b : Fin n → Bool),
        (∀ i, eval P w (pos i) = bitValue (b i) ∧ eval P w (neg i) = bitValue (!(b i))) →
        eval C w C.output = bitValue (f b)) ∧
      ∀ w : V → ℝ,
        (∀ i, (eval P w (pos i) = 0 ∨ eval P w (pos i) = 1) ∧
          (eval P w (neg i) = 0 ∨ eval P w (neg i) = 1)) →
        eval C w C.output = 0 ∨ eval C w C.output = 1 := by
  let pins : Fin (n+n) → Fin s := Fin.addCases pos neg
  obtain ⟨code, out, len, correct⟩ := exists_minMax_suffix_of_hasLitSize (dualRail n g f small)
  let C := graft P pins zero code out
  have bound := graft_description P pins zero code out description
  have cost : S+4*code.length ≤ S+8*g := by omega
  refine ⟨_, C, graft_shape P pins zero code out shape,
    graft_integral_unit P pins zero code out one parameters,
    ⟨bound.gates.trans cost, bound.references.trans cost, bound.denominatorBits.trans cost,
      fun a ha => (bound.numeratorAbs a ha).trans (Nat.pow_le_pow_right (by decide) cost)⟩, ?_, ?_⟩
  · intro w b rails
    have starts : start P pins w = (List.ofFn b ++ List.ofFn fun i => !b i).map bitValue := by
      unfold start
      rw [List.ofFn_add]
      simp only [List.map_append, List.map_ofFn]
      apply congrArg₂ List.append
      · apply congrArg List.ofFn
        funext i
        change eval P w (Fin.addCases pos neg (i.castAdd n)) = bitValue (b i)
        rw [Fin.addCases_left]
        exact (rails i).1
      · apply congrArg List.ofFn
        funext i
        change eval P w (Fin.addCases pos neg (Fin.natAdd n i)) = bitValue (!(b i))
        rw [Fin.addCases_right]
        exact (rails i).2
    have initial : ∀ x ∈ start P pins w, Lit x := by
      rw [starts]
      intro _ member
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp member
      cases bit <;> simp [bitValue, Lit]
    change eval (graft P pins zero code out) w (graft P pins zero code out).output = _
    rw [eval_output P pins zero code out w (zero_eval w) initial, starts]
    exact correct b
  · intro w bits
    have initial : ∀ x ∈ start P pins w, Lit x := by
      intro x member
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
      refine Fin.addCases (motive := fun i => Lit (eval P w (pins i))) ?_ ?_ i
      · intro j
        simpa only [pins, Fin.addCases_left] using (bits j).1
      · intro j
        simpa only [pins, Fin.addCases_right] using (bits j).2
    change Lit (eval (graft P pins zero code out) w (graft P pins zero code out).output)
    rw [eval_output P pins zero code out w (zero_eval w) initial]
    exact getD_lit _ (run_lit _ _ initial) out

/-- The fixed-rank Boolean evaluator has unit coefficients and integral
parameters bounded in magnitude by the fixed input total plus two. -/
theorem exists_fixed_sum_boolean_lift_integral {V : Type} [Fintype V] (taps : Fin n → Bool ⊕ V)
    {g : ℕ} {f : (Fin n → Bool) → Bool} (small : HasCircuitSize n f g)
    (k : ℕ) (kCap : k ≤ 2*Fintype.card V) :
    ∃ (s : ℕ) (C : Circuit V s), BinaryMaxAffine C ∧
      IntegralUnitParameters C (k+2) ∧
      DescriptionBound C (MaxAffineInputRails.budget (Fintype.card V)+8*g) ∧
      ∀ w, (∀ v, w v=1 ∨ w v=2) → (∑ v, w v)=(k : ℝ) →
        eval C w C.output = bitValue (f (tappedBits taps (decodeWeights w))) := by
  let P := MaxAffineInputRails.build V k kCap
  let pos (i : Fin n) := (taps i).elim (fun b => if b then P.one else P.zero) P.pos
  let neg (i : Fin n) := (taps i).elim (fun b => if b then P.zero else P.one) P.neg
  obtain ⟨s,C,shape,parameters,description,evaluates,_⟩ :=
    exists_boolean_lift_from_rails P.C pos neg P.zero (A:=k+2) small P.shape
      ⟨P.parameters_small,P.unit_coefficients⟩ (by omega) P.description P.eval_zero
  refine ⟨s,C,shape,parameters,description,?_⟩
  intro w binary total
  let b := tappedBits taps (decodeWeights w)
  apply evaluates w b
  intro i
  cases h : taps i with
  | inl c => cases c <;> simp [pos, neg, b, tappedBits, h, bitValue, P.eval_one, P.eval_zero]
  | inr v =>
    have values : (w v-1 = bitValue (decodeWeights w v)) ∧
        (2-w v = bitValue (!(decodeWeights w v))) := by
      rcases binary v with one | two <;> norm_num [decodeWeights, bitValue, *]
    simpa [pos, neg, b, tappedBits, h, P.eval_pos, P.eval_neg w total] using values

/-- On Boolean weights of fixed total, the Boolean evaluator needs only binary
maximum and nonnegative affine rows with at most two arguments. -/
theorem exists_fixed_sum_boolean_lift {V : Type} [Fintype V] (taps : Fin n → Bool ⊕ V)
    {g : ℕ} {f : (Fin n → Bool) → Bool} (small : HasCircuitSize n f g)
    (k : ℕ) (kCap : k ≤ 2*Fintype.card V) :
    ∃ (s : ℕ) (C : Circuit V s), BinaryMaxAffine C ∧
      DescriptionBound C (MaxAffineInputRails.budget (Fintype.card V)+8*g) ∧
      ∀ w, (∀ v, w v=1 ∨ w v=2) → (∑ v, w v)=(k : ℝ) →
        eval C w C.output = bitValue (f (tappedBits taps (decodeWeights w))) := by
  obtain ⟨s,C,shape,_,desc,evaluates⟩ := exists_fixed_sum_boolean_lift_integral taps small k kCap
  exact ⟨s,C,shape,desc,evaluates⟩

end PEqualNP.ResolutionCover.ExplicitReal.MaxAffineLift
