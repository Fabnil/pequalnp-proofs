import MonotoneRealBinaryMatching

/-!
# Maximum-gate lower bounds on binary perfect matching weights

Treat each maximum as a fresh input while expanding the addition and scale
gates. Each resulting affine form has nonnegative coefficients and depends
only on the input coordinates and on maxima already computed at its use.
Take two affine forms and one maximum per original maximum, plus one affine
form at the output. For d input coordinates and a maxima this yields an exact
monotone real circuit with at most 2(a+1)(d+a+1) vertices.

The binary perfect 3DM reduction adds one threshold. A lower bound for real
monotone CLIQUE circuits thus yields a bound on the number of maxima in the
original approximating circuit, with no restriction on its real constants.
-/
namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open scoped BigOperators

variable {V : Type} {s : Nat}

/-- The coordinates available after cutting the circuit at maximum gates. -/
abbrev CutInputs (C : Circuit V s) := V ⊕ ↥C.maximumGates

private noncomputable def basisCoeff {U : Type} (u j : U) : ℝ := by
  classical
  exact if j = u then 1 else 0

noncomputable def cutBias (C : Circuit V s) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input _ | .maximum _ _ => 0
  | .constant c => c
  | .add l r => cutBias C (child g l) + cutBias C (child g r)
  | .scale c _ z => c * cutBias C (child g z)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

noncomputable def cutCoeff (C : Circuit V s) (g : Fin s) : CutInputs C → ℝ :=
  match C.gates g with
  | .input i => basisCoeff (.inl i)
  | .constant _ => 0
  | .maximum _ _ => fun u => match u with
    | .inl _ => 0
    | .inr m => if m.val = g then 1 else 0
  | .add l r => fun u => cutCoeff C (child g l) u + cutCoeff C (child g r) u
  | .scale c _ z => fun u => c * cutCoeff C (child g z) u
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem cutCoeff_nonneg (C : Circuit V s) (g : Fin s) (u : CutInputs C) :
    0 ≤ cutCoeff C g u := by
  rw [cutCoeff]
  cases gate : C.gates g with
  | input i =>
    change 0 ≤ basisCoeff (.inl i) u
    unfold basisCoeff
    split <;> norm_num
  | constant c => exact le_rfl
  | maximum l r =>
    cases u with
    | inl i => exact le_rfl
    | inr m =>
      change 0 ≤ (if m.val = g then (1 : ℝ) else 0)
      split <;> norm_num
  | add l r =>
    exact add_nonneg (cutCoeff_nonneg C (child g l) u) (cutCoeff_nonneg C (child g r) u)
  | scale c positive z => exact mul_nonneg positive.le (cutCoeff_nonneg C (child g z) u)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem cutCoeff_zero_of_later (C : Circuit V s) (g : Fin s) (m : ↥C.maximumGates)
    (later : g.val < m.val.val) : cutCoeff C g (.inr m) = 0 := by
  rw [cutCoeff]
  cases gate : C.gates g with
  | input i => simp [basisCoeff]
  | constant c => rfl
  | maximum l r =>
    have different : m.val ≠ g := fun eq => (lt_irrefl _ (by simpa only [eq] using later))
    change (if m.val = g then (1 : ℝ) else 0) = 0
    rw [ite_eq_right different]
  | add l r =>
    change cutCoeff C (child g l) (.inr m) + cutCoeff C (child g r) (.inr m) = 0
    rw [cutCoeff_zero_of_later C (child g l) m ((child_lt g l).trans later),
      cutCoeff_zero_of_later C (child g r) m ((child_lt g r).trans later), zero_add]
  | scale c positive z =>
    change c * cutCoeff C (child g z) (.inr m) = 0
    rw [cutCoeff_zero_of_later C (child g z) m ((child_lt g z).trans later), mul_zero]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem basis_sum {U : Type} [Fintype U] (u : U) (env : U → ℝ) :
    (∑ j, basisCoeff u j * env j) = env u := by
  classical
  rw [Finset.sum_eq_single u]
  · simp [basisCoeff]
  · intro j _ different
    simp [basisCoeff, different]
  · simp

/-- Each cut form evaluates correctly with the input values and the maximum values
at or before its gate. The environment can assign later maximum coordinates freely. -/
theorem cutAffine_eq_of_known [Fintype V] (C : Circuit V s) (g : Fin s) (w : V → ℝ)
    (env : CutInputs C → ℝ) (inputs : ∀ v, env (.inl v) = w v)
    (maxima : ∀ m : ↥C.maximumGates, m.val.val ≤ g.val → env (.inr m) = eval C w m.val) :
    cutBias C g + (∑ u, cutCoeff C g u * env u) = eval C w g := by
  rw [cutBias, cutCoeff]
  cases gate : C.gates g with
  | input i =>
    change 0 + (∑ u, basisCoeff (.inl i) u * env u) = _
    rw [basis_sum, zero_add, inputs i, eval, gate]
  | constant c =>
    rw [eval, gate]
    simp
  | maximum l r =>
    let m : ↥C.maximumGates := ⟨g, (C.mem_maximumGates g).2 (by simp [Circuit.isMaximum, gate])⟩
    have coefficients (u : CutInputs C) :
        (match u with
          | .inl _ => 0
          | .inr p => if p.val = g then 1 else 0 : ℝ) = basisCoeff (.inr m) u := by
      cases u <;> simp [basisCoeff, m, Subtype.ext_iff]
    change 0 + (∑ u : CutInputs C,
        (match u with
          | .inl _ => 0
          | .inr p => if p.val = g then 1 else 0) * env u) = eval C w g
    simp only [coefficients, zero_add, basis_sum]
    exact maxima m le_rfl
  | add l r =>
    have left := cutAffine_eq_of_known C (child g l) w env inputs
      (fun m earlier => maxima m (earlier.trans (child_lt g l).le))
    have right := cutAffine_eq_of_known C (child g r) w env inputs
      (fun m earlier => maxima m (earlier.trans (child_lt g r).le))
    rw [eval, gate]
    simp only [add_mul, Finset.sum_add_distrib]
    linarith only [left, right]
  | scale c positive z =>
    have inner := cutAffine_eq_of_known C (child g z) w env inputs
      (fun m earlier => maxima m (earlier.trans (child_lt g z).le))
    rw [eval, gate]
    simp only [mul_assoc, ← Finset.mul_sum, ← mul_add, inner]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

end PEqualNP.ResolutionCover.ScaledMaxPlus

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

variable {V : Type} {s : ℕ}

def prefixMaxCount (C : Circuit V s) (j : ℕ) : ℕ :=
  (C.maximumGates.filter (fun g => g.val < j)).card

theorem prefixMaxCount_zero (C : Circuit V s) : prefixMaxCount C 0 = 0 := by
  simp [prefixMaxCount]

theorem prefixMaxCount_full (C : Circuit V s) : prefixMaxCount C s = C.maximumGates.card := by
  unfold prefixMaxCount
  exact congrArg Finset.card (Finset.filter_true_of_mem fun g _ => g.isLt)

theorem prefixMaxCount_step (C : Circuit V s) (g : Fin s) :
    prefixMaxCount C (g.val+1) =
      prefixMaxCount C g.val + (if g ∈ C.maximumGates then 1 else 0) := by
  let previous := C.maximumGates.filter (fun x => x.val < g.val)
  let next := C.maximumGates.filter (fun x => x.val < g.val+1)
  have added (x : Fin s) : x ∈ next ↔ x ∈ previous ∨ (x = g ∧ g ∈ C.maximumGates) := by
    simp only [previous, next, Finset.mem_filter]
    constructor
    · rintro ⟨hx, order⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ order) with earlier | equal
      · exact Or.inl ⟨hx, earlier⟩
      · have same : x = g := Fin.ext equal
        cases same
        exact Or.inr ⟨rfl, hx⟩
    · rintro (⟨hx, earlier⟩ | ⟨rfl, hg⟩)
      · exact ⟨hx, earlier.trans (Nat.lt_succ_self _)⟩
      · exact ⟨hg, Nat.lt_succ_self _⟩
  change next.card = previous.card + _
  by_cases present : g ∈ C.maximumGates
  · have same : next = insert g previous := by
      ext x
      rw [added, Finset.mem_insert]
      tauto
    have new : g ∉ previous := by simp [previous]
    rw [same, Finset.card_insert_of_notMem new, ite_eq_left present]
  · have same : next = previous := by
      ext x
      rw [added]
      simp [present]
    rw [same, ite_eq_right present, Nat.add_zero]

end PEqualNP.ResolutionCover.ScaledMaxPlus

namespace PEqualNP.ResolutionCover.MonotoneReal

noncomputable def inputNode (V : Type) [Fintype V] (i : V) : Fin (Fintype.card V+1) :=
  (Fintype.equivFin V i).castSucc

variable {V : Type} [Fintype V]

/-- The input coordinates precede the shared zero, which is the circuit's output. -/
noncomputable def inputAndZero : Circuit V (Fintype.card V+1) where
  gates := Fin.lastCases (motive := fun g => Gate V g.val) (.constant 0)
    (fun i => .input ((Fintype.equivFin V).symm i))
  output := Fin.last (Fintype.card V)

theorem eval_inputAndZero (w : V → ℝ) (i : V) :
    (inputAndZero (V := V)).eval w (inputNode V i) = w i := by
  have gate : (inputAndZero (V := V)).gates (inputNode V i) = .input i := by
    simp [inputAndZero, inputNode]
  rw [Circuit.eval_step, gate]

end PEqualNP.ResolutionCover.MonotoneReal

namespace PEqualNP.ResolutionCover.MonotoneReal

open scoped BigOperators

variable {V U : Type} {t : ℕ}

/-- Append a gate reading existing vertices. Its output becomes the designated output. -/
def Circuit.appendGate (D : Circuit V t) (op : Gate V t) : Circuit V (t + 1) where
  gates := Fin.lastCases (motive := fun g => Gate V g.val) op D.gates
  output := Fin.last t

theorem eval_appendGate_previous (D : Circuit V t) (op : Gate V t) (w : V → ℝ) (g : Fin t) :
    (D.appendGate op).eval w g.castSucc = D.eval w g := by
  have gate : (D.appendGate op).gates g.castSucc = D.gates g := by simp [Circuit.appendGate]
  rw [(D.appendGate op).eval_step w g.castSucc, D.eval_step w g, gate]
  cases D.gates g with
  | input _ => rfl
  | constant _ => rfl
  | unary f h p =>
    change f ((D.appendGate op).eval w (child g p).castSucc) = f (D.eval w (child g p))
    rw [eval_appendGate_previous D op w (child g p)]
  | binary f h l r =>
    change f ((D.appendGate op).eval w (child g l).castSucc,
      (D.appendGate op).eval w (child g r).castSucc) = _
    rw [eval_appendGate_previous D op w (child g l), eval_appendGate_previous D op w (child g r)]
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

theorem eval_appendGate (D : Circuit V t) (op : Gate V t) (w : V → ℝ) :
    (D.appendGate op).eval w (D.appendGate op).output =
      match op with
      | .input i => w i
      | .constant c => c
      | .unary f _ p => f (D.eval w p)
      | .binary f _ l r => f (D.eval w l, D.eval w r) := by
  have gate : (D.appendGate op).gates (Fin.last t) = op := by simp [Circuit.appendGate]
  change (D.appendGate op).eval w (Fin.last t) = _
  rw [(D.appendGate op).eval_step w (Fin.last t), gate]
  cases op with
  | input _ => rfl
  | constant _ => rfl
  | unary f h p =>
    change f ((D.appendGate (.unary f h p)).eval w p.castSucc) = f (D.eval w p)
    rw [eval_appendGate_previous]
  | binary f h l r =>
    change f ((D.appendGate (.binary f h l r)).eval w l.castSucc,
      (D.appendGate (.binary f h l r)).eval w r.castSucc) = _
    rw [eval_appendGate_previous, eval_appendGate_previous]

theorem appendMaximum (D : Circuit V t) (l r : Fin t) :
    ∃ (E : Circuit V (t + 1)) (lift : Fin t → Fin (t + 1)),
      (∀ w g, E.eval w (lift g) = D.eval w g) ∧
      ∀ w, E.eval w E.output = max (D.eval w l) (D.eval w r) := by
  let op : Gate V t := .binary (fun p => max p.1 p.2) (fun _ _ h => max_le_max h.1 h.2) l r
  exact ⟨D.appendGate op, Fin.castSucc, eval_appendGate_previous D op, eval_appendGate D op⟩

private theorem appendAffineOn (D : Circuit V t) (read : U → Fin t) (bias : ℝ) (a : U → ℝ)
    (nonneg : ∀ u, 0 ≤ a u) (S : Finset U) :
    ∃ (t' : ℕ) (E : Circuit V t') (lift : Fin t → Fin t'),
      t' ≤ t + S.card + 1 ∧ (∀ w g, E.eval w (lift g) = D.eval w g) ∧
      ∀ w, E.eval w E.output = bias + ∑ u ∈ S, a u * D.eval w (read u) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let op : Gate V t := .constant bias
    refine ⟨t + 1, D.appendGate op, Fin.castSucc, by simp, eval_appendGate_previous D op, ?_⟩
    intro w
    simpa [op] using eval_appendGate D op w
  | @insert u S absent ih =>
    obtain ⟨t', E, lift, size, preserves, value⟩ := ih
    have mono : Monotone (fun p : ℝ × ℝ => p.1 + a u * p.2) :=
      fun _ _ h => add_le_add h.1 (mul_le_mul_of_nonneg_left h.2 (nonneg u))
    let op : Gate V t' := .binary (fun p => p.1 + a u * p.2) mono E.output (lift (read u))
    refine ⟨t' + 1, E.appendGate op, fun g => (lift g).castSucc, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem absent]
      omega
    · intro w g
      exact (eval_appendGate_previous E op w (lift g)).trans (preserves w g)
    · intro w
      calc
        _ = E.eval w E.output + a u * E.eval w (lift (read u)) := eval_appendGate E op w
        _ = _ := by
          rw [value w, preserves w (read u), Finset.sum_insert absent]
          ring

/-- Append a signed bias and a nonnegative linear combination of existing vertices. -/
theorem appendAffine [Fintype U] (D : Circuit V t) (read : U → Fin t) (bias : ℝ) (a : U → ℝ)
    (nonneg : ∀ u, 0 ≤ a u) :
    ∃ (t' : ℕ) (E : Circuit V t') (lift : Fin t → Fin t'),
      t' ≤ t + Fintype.card U + 1 ∧ (∀ w g, E.eval w (lift g) = D.eval w g) ∧
      ∀ w, E.eval w E.output = bias + ∑ u, a u * D.eval w (read u) := by
  simpa only [Finset.card_univ] using appendAffineOn D read bias a nonneg (Finset.univ : Finset U)

end PEqualNP.ResolutionCover.MonotoneReal

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open scoped BigOperators

variable {V : Type} {s t : ℕ}

/-- The inputs and zero node, two affine forms and a maximum for each
maximum gate, and one affine form for the final read. -/
def compressionBudget (d a : ℕ) : ℕ :=
  2*(a+1)*(d+a+1)

private def RealizesBefore (C : Circuit V s) (j : ℕ) (D : MonotoneReal.Circuit V t)
    (read : CutInputs C → Fin t) : Prop :=
  ∀ w : V → ℝ,
    (∀ i, D.eval w (read (.inl i)) = w i) ∧
    ∀ m : ↥C.maximumGates, m.val.val < j → D.eval w (read (.inr m)) = eval C w m.val

private theorem read_affine [Fintype V] (C : Circuit V s) (j : ℕ)
    (D : MonotoneReal.Circuit V t) (read : CutInputs C → Fin t)
    (known : RealizesBefore C j D read) (w : V → ℝ) (g : Fin s) (earlier : g.val < j) :
    cutBias C g + ∑ u, cutCoeff C g u * D.eval w (read u) = eval C w g :=
  cutAffine_eq_of_known C g w (fun u => D.eval w (read u)) (known w).1
    (fun m hm => (known w).2 m (hm.trans_lt earlier))

private theorem advance_at_maximum [Fintype V] (C : Circuit V s) (g : Fin s)
    (l r : Fin g.val) (gate : C.gates g = .maximum l r)
    (D : MonotoneReal.Circuit V t) (read : CutInputs C → Fin t)
    (known : RealizesBefore C g.val D read) :
    ∃ (t' : ℕ) (E : MonotoneReal.Circuit V t') (read' : CutInputs C → Fin t'),
      t' ≤ t+(2*(Fintype.card (CutInputs C)+1)+1) ∧ RealizesBefore C (g.val+1) E read' := by
  classical
  let gl := child g l
  let gr := child g r
  obtain ⟨tl, DL, liftL, sizeL, keepL, valueL⟩ := MonotoneReal.appendAffine D read
    (cutBias C gl) (cutCoeff C gl) (cutCoeff_nonneg C gl)
  obtain ⟨tr, DR, liftR, sizeR, keepR, valueR⟩ := MonotoneReal.appendAffine DL (liftL ∘ read)
    (cutBias C gr) (cutCoeff C gr) (cutCoeff_nonneg C gr)
  obtain ⟨E, lift, keep, value⟩ := MonotoneReal.appendMaximum DR (liftR DL.output) DR.output
  let reused := lift ∘ liftR ∘ liftL ∘ read
  let read' : CutInputs C → Fin (tr+1)
    | .inl i => reused (.inl i)
    | .inr m => if m.val = g then E.output else reused (.inr m)
  have left (w : V → ℝ) : DL.eval w DL.output = eval C w gl := by
    rw [valueL]
    exact read_affine C g.val D read known w gl (child_lt g l)
  have right (w : V → ℝ) : DR.eval w DR.output = eval C w gr := by
    rw [valueR]
    simp_rw [Function.comp_apply, keepL]
    exact read_affine C g.val D read known w gr (child_lt g r)
  have current (w : V → ℝ) : E.eval w E.output = eval C w g := by
    rw [value, keepR, left, right]
    conv_rhs => rw [eval, gate]
  have previous (w : V → ℝ) (u : CutInputs C) : E.eval w (reused u) = D.eval w (read u) := by
    simp only [reused, Function.comp_apply, keep, keepR, keepL]
  refine ⟨tr+1, E, read', by omega, ?_⟩
  intro w
  refine ⟨fun i => (previous w (.inl i)).trans ((known w).1 i), ?_⟩
  intro m done
  by_cases atGate : m.val = g
  · simpa [read', atGate] using current w
  · have earlier : m.val.val < g.val := by
      have unequal : m.val.val ≠ g.val := fun h => atGate (Fin.ext h)
      omega
    simp only [read', ite_eq_right atGate]
    exact (previous w (.inr m)).trans ((known w).2 m earlier)

/-- A scaled max-plus DAG with d inputs and a maximum gates has an equivalent
monotone real DAG of size `compressionBudget d a`. The size is independent of
the number of addition, scaling and constant gates in the given DAG. -/
theorem compress_to_monotone_real [Fintype V] (C : Circuit V s) :
    ∃ (t' : ℕ) (D : MonotoneReal.Circuit V t'),
      t' ≤ compressionBudget (Fintype.card V) C.maximumGates.card ∧
      ∀ w, D.eval w D.output = eval C w C.output := by
  classical
  let q := Fintype.card (CutInputs C)
  let base := Fintype.card V+1
  let cost := 2*(q+1)+1
  have prefixes (j : ℕ) : j ≤ s → ∃ (t : ℕ) (D : MonotoneReal.Circuit V t)
      (read : CutInputs C → Fin t),
      t ≤ base+cost*prefixMaxCount C j ∧ RealizesBefore C j D read := by
    induction j with
    | zero =>
      intro _
      let D := MonotoneReal.inputAndZero (V := V)
      let read : CutInputs C → Fin base :=
        Sum.elim (MonotoneReal.inputNode (V := V)) (fun _ => D.output)
      refine ⟨base, D, read, by simp [prefixMaxCount_zero], ?_⟩
      intro w
      refine ⟨fun i => MonotoneReal.eval_inputAndZero w i, fun m hm => ?_⟩
      exact False.elim (Nat.not_lt_zero _ hm)
    | succ j ih =>
      intro within
      let g : Fin s := ⟨j, by omega⟩
      obtain ⟨t, D, read, budget, known⟩ := ih (by omega)
      have counts := prefixMaxCount_step C g
      by_cases isMax : g ∈ C.maximumGates
      · have maximum : ∃ l r : Fin g.val, C.gates g = .maximum l r := by
          have truth := (C.mem_maximumGates g).mp isMax
          cases gate : C.gates g <;> simp [Circuit.isMaximum, gate] at truth
          exact ⟨_, _, rfl⟩
        obtain ⟨l, r, gate⟩ := maximum
        obtain ⟨t', E, read', size, realized⟩ := advance_at_maximum C g l r gate D read known
        have count : prefixMaxCount C (j+1) = prefixMaxCount C j+1 := by
          simpa only [ite_eq_left isMax, g] using counts
        refine ⟨t', E, read', ?_, realized⟩
        rw [count, Nat.mul_add, Nat.mul_one]
        change t' ≤ t+cost at size
        omega
      · have count : prefixMaxCount C (j+1) = prefixMaxCount C j := by
          simpa only [ite_eq_right isMax, Nat.add_zero, g] using counts
        refine ⟨t, D, read, count.symm ▸ budget, ?_⟩
        intro w
        refine ⟨(known w).1, fun m hm => ?_⟩
        have unequal : m.val.val ≠ j := by
          intro eq
          have same : m.val = g := Fin.ext eq
          exact isMax (same ▸ m.property)
        exact (known w).2 m (by omega)
  obtain ⟨t, D, read, size, known⟩ := prefixes s le_rfl
  obtain ⟨t', E, _, appendSize, _, value⟩ := MonotoneReal.appendAffine D read
    (cutBias C C.output) (cutCoeff C C.output) (cutCoeff_nonneg C C.output)
  refine ⟨t', E, ?_, fun w => ?_⟩
  · have totalSize : t' ≤ base+cost*prefixMaxCount C s+(q+1) := by
      change t' ≤ t+q+1 at appendSize
      omega
    rw [prefixMaxCount_full C] at totalSize
    have count : base+cost*C.maximumGates.card+(q+1) =
        compressionBudget (Fintype.card V) C.maximumGates.card := by
      simp only [base, cost, q, Fintype.card_sum, Fintype.card_coe, compressionBudget]
      ring
    exact count ▸ totalSize
  · rw [value]
    exact read_affine C s D read known w C.output C.output.isLt

end PEqualNP.ResolutionCover.ScaledMaxPlus

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.MonotoneMatching (Edge)
open PerfectCover (Triple perfectCNF)
open BinaryWeights (Approximates cliqueDecision monotone_real_binary_matching_lower_bound)

/-- On the same fixed 3DM family, an external real monotone CLIQUE lower bound
constrains the number of maxima of a scaled max-plus circuit. Constants may be
arbitrary reals, and the additive error is measured only on binary objectives. -/
theorem binary_signed_maximum_gate_lower_bound {n : ℕ} (k : Fin (n+1))
    (h r : ℕ) (hTwo : 2 ≤ h) (rPos : 0 < r) (ε : ℝ) (gap : 2*ε < (r : ℝ)) (L : ℕ)
    (hard : ∀ g, MonotoneRealDecides (Edge n) g (cliqueDecision k) → L ≤ g) :
    ∃ (B : Finset Triple) (q : ℕ),
      r*Fintype.card (Edge n) ≤ B.card ∧ B.card ≤ r*(5880*2^h*(n+1)^2) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      Satisfiable (perfectCNF B) ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ s (C : Circuit ↥B s), ApproximatesBinaryOptimization B C ε →
        L ≤ 2*(C.maximumGates.card+1)*(B.card+C.maximumGates.card+1)+1 := by
  obtain ⟨B, q, lower, upper, long, degree, sat, qPos, balanced, realBound, _⟩ :=
    monotone_real_binary_matching_lower_bound k h r hTwo rPos ε gap L hard
  refine ⟨B, q, lower, upper, long, degree, sat, qPos, balanced, ?_⟩
  intro s C approx
  obtain ⟨t, D, cost, exactEval⟩ := compress_to_monotone_real C
  have same : (fun w => D.eval w D.output) = (fun w => eval C w C.output) := funext exactEval
  have approxD : Approximates B (fun w => D.eval w D.output) ε := by
    rw [same]
    exact approx
  have budget : t ≤ 2*(C.maximumGates.card+1)*(B.card+C.maximumGates.card+1) := by
    simpa only [compressionBudget, Fintype.card_coe] using cost
  exact (realBound t D approxD).trans (Nat.add_le_add_right budget 1)

end PEqualNP.ResolutionCover.ScaledMaxPlus
