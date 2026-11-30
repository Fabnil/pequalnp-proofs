import MaxAffinePaths
import ExplicitRealSum

namespace PEqualNP.ResolutionCover.ExplicitReal

open RationalSimulation (DescriptionBound)
open scoped BigOperators

/-- All affine biases are zero and each listed coefficient is one. -/
def Gate.IsUnitMaxAffine {V : Type} {j : ℕ} : Gate V j → Prop
  | .input _ | .maximum _ _ => True
  | .affine bias refs => bias=0 ∧ refs.length≤2 ∧ ∀ r ∈ refs, r.2.val=1
  | _ => False

def UnitMaxAffine {V : Type} {r : ℕ} (C : Circuit V r) : Prop :=
  ∀ g, (C.gates g).IsUnitMaxAffine

private theorem unit_binary {V : Type} {r : ℕ} {C : Circuit V r} (unit : UnitMaxAffine C) :
    BinaryMaxAffine C := by
  intro g
  have shape := unit g
  cases form : C.gates g with
  | affine b refs =>
    rw [form] at shape
    exact shape.2.1
  | input _ | maximum _ _ => trivial
  | clamp _ | minimum _ _ | neg _ => simp only [form, Gate.IsUnitMaxAffine] at shape

variable {V : Type} {s t : ℕ}

-- Circuit.add provides the shared two-program wire layout. Only its final
-- gate changes when the two outputs are combined by maximum.
private def finalGate (P : Circuit V s) (Q : Circuit V t) (maximum : Bool) : Gate V (s+t) :=
  if maximum then .maximum (P.output.castAdd t) (Fin.natAdd s Q.output)
  else .affine 0 [(P.output.castAdd t,unitWeight),(Fin.natAdd s Q.output,unitWeight)]

private def join (P : Circuit V s) (Q : Circuit V t) (maximum : Bool) : Circuit V (s+t+1) where
  gates := Fin.addCases (motive := fun g => Gate V g.val)
    (fun i => (P.add Q).gates (i.castAdd 1))
    (fun i => Fin.cases (motive := fun j : Fin 1 => Gate V (s+t+j.val))
      (finalGate (s:=s) (t:=t) P Q maximum) (fun j => Fin.elim0 j) i)
  output := Fin.last (s+t)

private abbrev lhs (t : ℕ) (i : Fin s) : Fin (s+t+1) := (i.castAdd t).castAdd 1
private abbrev rhs (s : ℕ) (i : Fin t) : Fin (s+t+1) := (Fin.natAdd s i).castAdd 1

private def shifted {j : ℕ} (n : ℕ) : Gate V j → Gate V (n+j)
  | .input v => .input v
  | .affine b refs => .affine b (refs.map fun r => (Fin.natAdd n r.1,r.2))
  | .clamp a => .clamp (Fin.natAdd n a)
  | .minimum a b => .minimum (Fin.natAdd n a) (Fin.natAdd n b)
  | .maximum a b => .maximum (Fin.natAdd n a) (Fin.natAdd n b)
  | .neg a => .neg (Fin.natAdd n a)

private theorem join_left (P : Circuit V s) (Q : Circuit V t) (b : Bool) (i : Fin s) :
    (join P Q b).gates (lhs t i) = P.gates i := by
  simp only [join, Circuit.add, Fin.addCases_left]

private theorem join_right (P : Circuit V s) (Q : Circuit V t) (b : Bool) (i : Fin t) :
    (join P Q b).gates (rhs s i) = shifted s (Q.gates i) := by
  simp only [join, Circuit.add, Fin.addCases_left, Fin.addCases_right]
  cases Q.gates i <;> rfl

private theorem join_final (P : Circuit V s) (Q : Circuit V t) (b : Bool) :
    (join P Q b).gates (Fin.natAdd (s+t) (0 : Fin 1)) = finalGate P Q b := by
  simp [join]

private theorem eval_join_left (P : Circuit V s) (Q : Circuit V t) (b : Bool)
    (w : V → ℝ) (i : Fin s) : eval (join P Q b) w (lhs t i) = eval P w i := by
  have prev (a : Fin i.val) :
      eval (join P Q b) w (child (lhs t i) a) = eval P w (child i a) :=
    eval_join_left P Q b w (child i a)
  conv_lhs => rw [eval, join_left]
  conv_rhs => rw [eval]
  cases P.gates i
  all_goals simp only [prev]
  rfl
termination_by i.val
decreasing_by exact child_lt _ _

private theorem eval_join_right (P : Circuit V s) (Q : Circuit V t) (b : Bool)
    (w : V → ℝ) (i : Fin t) : eval (join P Q b) w (rhs s i) = eval Q w i := by
  have prev (a : Fin i.val) :
      eval (join P Q b) w (child (rhs s i) (Fin.natAdd s a)) = eval Q w (child i a) :=
    eval_join_right P Q b w (child i a)
  conv_lhs => rw [eval, join_right]
  conv_rhs => rw [eval]
  cases Q.gates i <;> simp [shifted, List.map_map, Function.comp_def, prev]
termination_by i.val
decreasing_by exact child_lt _ _

private theorem eval_join_add (P : Circuit V s) (Q : Circuit V t) (w : V → ℝ) :
    eval (join P Q false) w (join P Q false).output = eval P w P.output + eval Q w Q.output := by
  have form : (join P Q false).gates (join P Q false).output =
      .affine 0 [(P.output.castAdd t,unitWeight),(Fin.natAdd s Q.output,unitWeight)] := by
    exact join_final P Q false
  rw [eval, form]
  change ((0:ℚ):ℝ) + ((unitWeight.val:ℝ)*eval (join P Q false) w (lhs t P.output) +
    ((unitWeight.val:ℝ)*eval (join P Q false) w (rhs s Q.output)+0)) = _
  simp [unitWeight, eval_join_left, eval_join_right]

private theorem eval_join_max (P : Circuit V s) (Q : Circuit V t) (w : V → ℝ) :
    eval (join P Q true) w (join P Q true).output = max (eval P w P.output) (eval Q w Q.output) := by
  have form : (join P Q true).gates (join P Q true).output =
      .maximum (P.output.castAdd t) (Fin.natAdd s Q.output) := by
    exact join_final P Q true
  rw [eval, form]
  change max (eval (join P Q true) w (lhs t P.output)) (eval (join P Q true) w (rhs s Q.output)) = _
  rw [eval_join_left, eval_join_right]

private theorem shift_unit {j : ℕ} (g : Gate V j) (n : ℕ) (unit : g.IsUnitMaxAffine) :
    (shifted n g).IsUnitMaxAffine := by
  cases g with
  | affine b refs =>
    obtain ⟨bias,length,coeff⟩ := unit
    refine ⟨bias,by simpa only [List.length_map] using length,?_⟩
    intro r mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact coeff a ha
  | input _ | maximum _ _ => trivial
  | clamp _ | minimum _ _ | neg _ => exact unit

private theorem join_unit {P : Circuit V s} {Q : Circuit V t} (b : Bool)
    (left : UnitMaxAffine P) (right : UnitMaxAffine Q) : UnitMaxAffine (join P Q b) := by
  intro g
  refine Fin.addCases (motive := fun i => ((join P Q b).gates i).IsUnitMaxAffine) ?_ ?_ g
  · intro i
    refine Fin.addCases (motive := fun j => ((join P Q b).gates (j.castAdd 1)).IsUnitMaxAffine)
      ?_ ?_ i
    · intro j
      rw [join_left]
      exact left j
    · intro j
      rw [join_right]
      exact shift_unit _ s (right j)
  · intro i
    have zero : i=0 := Subsingleton.elim _ _
    subst i
    cases b <;> simp [join_final, finalGate, Gate.IsUnitMaxAffine, unitWeight]

private def wire (v : V) : Circuit V 1 := ⟨fun _ => .input v, 0⟩
private def zeroWire : Circuit V 1 := ⟨fun _ => .affine 0 [], 0⟩

private theorem zero_unit : UnitMaxAffine (zeroWire (V:=V)) := by
  intro g
  simp [zeroWire, Gate.IsUnitMaxAffine]

private theorem raw_unit (v : V) : UnitMaxAffine (wire v) := fun _ => trivial

private theorem sum_compiled {m k : ℕ} (F : Fin m → (V → ℝ) → ℝ)
    (parts : ∀ j, ∃ (r : ℕ) (C : Circuit V r), UnitMaxAffine C ∧ r≤k ∧ ∀ w,
      eval C w C.output = F j w) :
    ∃ (r : ℕ) (C : Circuit V r), UnitMaxAffine C ∧ r ≤ m*(k+1)+1 ∧ ∀ w,
      eval C w C.output = ∑ j, F j w := by
  induction m with
  | zero =>
    refine ⟨1,zeroWire,zero_unit,by simp,?_⟩
    intro w
    rw [eval]
    simp [zeroWire]
  | succ m ih =>
    obtain ⟨r,P,unitP,capP,runP⟩ := parts 0
    obtain ⟨l,Q,unitQ,capQ,runQ⟩ := ih (fun j => F j.succ) (fun j => parts j.succ)
    refine ⟨r+l+1,join P Q false,join_unit false unitP unitQ,?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro w
      rw [Fin.sum_univ_succ,eval_join_add,runP,runQ]

private theorem nonempty_raw_sum (m : ℕ) (addr : Fin (m+1) → V) :
    ∃ (r : ℕ) (C : Circuit V r), UnitMaxAffine C ∧ r≤2*m+1 ∧ ∀ w,
      eval C w C.output = ∑ i, w (addr i) := by
  induction m with
  | zero =>
    refine ⟨1,wire (addr 0),raw_unit _,by decide,?_⟩
    intro w
    simp [eval, wire]
  | succ m ih =>
    obtain ⟨r,C,unit,cap,run⟩ := ih (fun i => addr i.succ)
    refine ⟨1+r+1,join (wire (addr 0)) C false,join_unit false (raw_unit _) unit,by omega,?_⟩
    intro w
    have value : eval (wire (addr 0)) w (wire (addr 0)).output = w (addr 0) := by
      simp [eval, wire]
    rw [Fin.sum_univ_succ,eval_join_add,value,run]

private theorem parameter_values {g : Gate V s} (unit : g.IsUnitMaxAffine) :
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

private theorem parameter_length {g : Gate V s} (unit : g.IsUnitMaxAffine) :
    g.parameters.length ≤ 3 := by
  cases g with
  | affine b refs =>
    have length := unit.2.1
    simp only [Gate.parameters, List.length_cons, List.length_map]
    omega
  | input _ | maximum _ _ | clamp _ | minimum _ _ | neg _ => simp [Gate.parameters]

private theorem normalized_description {r : ℕ} {C : Circuit V r} (unit : UnitMaxAffine C) :
    DescriptionBound C (3*r) := by
  have per (g : Fin r) : (C.gates g).readCount≤2 := by
    have shape := unit_binary unit g
    cases form : C.gates g with
    | affine _ refs =>
      rw [form] at shape
      exact shape
    | input _ | maximum _ _ | clamp _ | minimum _ _ | neg _ => simp [Gate.readCount]
  have totalParam : C.parameters.length≤3*r := by
    have length_flatten (L : List (List ℚ)) : L.flatten.length = (L.map List.length).sum := by
      induction L with
      | nil => rfl
      | cons a L ih => simp only [List.flatten_cons,List.length_append,List.map_cons,List.sum_cons,ih]
    rw [Circuit.parameters,length_flatten,List.map_ofFn,List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin r, 3 := Finset.sum_le_sum fun g _ => parameter_length (unit g)
      _ = _ := by simp [Nat.mul_comm]
  have params (a : ℚ) (mem : a∈C.parameters) : a=0 ∨ a=1 := by
    obtain ⟨l,chosen,inside⟩ := List.mem_flatten.mp mem
    obtain ⟨g,rfl⟩ := List.mem_ofFn.mp chosen
    exact parameter_values (unit g) a inside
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
      _ ≤ ∑ _ : Fin r, 2 := Finset.sum_le_sum fun g _ => per g
      _ = 2*r := by simp [Nat.mul_comm]
      _ ≤ 3*r := by omega
  · rw [denom _ params]
    exact totalParam
  · intro a mem
    rcases params a mem with rfl|rfl <;> simp [Nat.one_le_two_pow]

/-- Sum a maximum of two raw-weight sums in each block, plus the individual
weights at a list of fixed coordinates. Coordinates may be repeated. -/
theorem exists_block_max_affine_circuit {m s a : ℕ}
    (left right : Fin m → Fin s → V) (added : Fin a → V) :
    ∃ (r : ℕ) (C : Circuit V r), BinaryMaxAffine C ∧ UnitMaxAffine C ∧
      DescriptionBound C (6*(2*m*s+a)+9) ∧ ∀ w : V → ℝ,
      eval C w C.output = (∑ j, max (∑ i, w (left j i)) (∑ i, w (right j i))) +
        ∑ i, w (added i) := by
  obtain ⟨ra,A,unitA,capA,evalA⟩ := sum_compiled (k:=1) (fun i w => w (added i)) (fun i => by
    refine ⟨1,wire (added i),raw_unit _,le_rfl,?_⟩
    intro w
    simp [eval, wire])
  cases s with
  | zero =>
    refine ⟨ra,A,unit_binary unitA,unitA,?_,?_⟩
    · have bound := normalized_description unitA
      have cap : 3*ra≤6*(2*m*0+a)+9 := by omega
      exact ⟨bound.gates.trans cap,bound.references.trans cap,bound.denominatorBits.trans cap,
        fun v mem => (bound.numeratorAbs v mem).trans (Nat.pow_le_pow_right (by decide) cap)⟩
    · intro w
      simp [evalA w]
  | succ s =>
    let F (j : Fin m) (w : V → ℝ) := max (∑ i, w (left j i)) (∑ i, w (right j i))
    have parts (j : Fin m) : ∃ (r : ℕ) (C : Circuit V r), UnitMaxAffine C ∧ r≤4*s+3 ∧ ∀ w,
        eval C w C.output = F j w := by
      obtain ⟨rl,L,unitL,capL,evalL⟩ := nonempty_raw_sum s (left j)
      obtain ⟨rr,R,unitR,capR,evalR⟩ := nonempty_raw_sum s (right j)
      refine ⟨rl+rr+1,join L R true,join_unit true unitL unitR,by omega,?_⟩
      intro w
      rw [eval_join_max,evalL,evalR]
    obtain ⟨rb,B,unitB,capB,evalB⟩ := sum_compiled F parts
    have unit := join_unit false unitB unitA
    refine ⟨rb+ra+1,join B A false,unit_binary unit,unit,?_,?_⟩
    · have bound := normalized_description unit
      have rows : m*(4*s+3+1) = 4*(m*(s+1)) := by ring
      rw [rows] at capB
      have target : 6*(2*m*(s+1)+a)+9 = 12*(m*(s+1))+6*a+9 := by ring
      have cap : 3*(rb+ra+1)≤6*(2*m*(s+1)+a)+9 := by rw [target]; omega
      exact ⟨bound.gates.trans cap,bound.references.trans cap,bound.denominatorBits.trans cap,
        fun v mem => (bound.numeratorAbs v mem).trans (Nat.pow_le_pow_right (by decide) cap)⟩
    · intro w
      rw [eval_join_add,evalB,evalA]

end PEqualNP.ResolutionCover.ExplicitReal
