import SparsePartiteBinaryMatching

/-!
# Lower bounds with free monotone affine gates

A circuit may use arbitrary-fan-in affine gates with nonnegative coefficients
and signed offsets. Count only its arbitrary binary nondecreasing gates.
With d inputs and a such gates, affine expansion yields an equivalent fan-in
two monotone real circuit with at most 2(a+1)(d+a+1) vertices. In particular,
the count can be the total number of binary minima and maxima.

The sparse partite reduction transfers this cost bound to the degree-three
perfect 3DM family. A separate symmetric input projection and a threshold
apply it to weighted bipartite assignment. The combinatorial circuit lower
bounds used by these transfers are explicit hypotheses.
-/
namespace PEqualNP.ResolutionCover.AffineMonotone

open scoped BigOperators

variable {V : Type} {s : Nat}

/-- Affine gates may use every earlier wire with nonnegative coefficients. A nonlinear
gate applies a monotone function to two earlier wire values. -/
inductive Gate (V : Type) (j : Nat) where
  | input (i : V)
  | affine (bias : ℝ) (weight : Fin j → ℝ) (nonneg : ∀ p, 0 ≤ weight p)
  | nonlinear (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin j)

structure Circuit (V : Type) (s : Nat) where
  gates : (g : Fin s) → Gate V g.val
  output : Fin s

def child (g : Fin s) (i : Fin g.val) : Fin s := ⟨i.val, i.isLt.trans g.isLt⟩

theorem child_lt (g : Fin s) (i : Fin g.val) : (child g i).val < g.val := i.isLt

noncomputable def eval (C : Circuit V s) (w : V → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input i => w i
  | .affine bias weight _ => bias + ∑ p : Fin g.val, weight p * eval C w (child g p)
  | .nonlinear f _ l r => f (eval C w (child g l), eval C w (child g r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

def Circuit.isNonlinear (C : Circuit V s) (g : Fin s) : Bool :=
  match C.gates g with
  | .nonlinear _ _ _ _ => true
  | _ => false

def Circuit.nonlinearGates (C : Circuit V s) : Finset (Fin s) :=
  Finset.univ.filter (fun g => C.isNonlinear g = true)

@[simp] theorem Circuit.mem_nonlinearGates (C : Circuit V s) (g : Fin s) :
    g ∈ C.nonlinearGates ↔ C.isNonlinear g = true := by
  simp [Circuit.nonlinearGates]

/-- The coordinates available after cutting the circuit at its nonlinear gates. -/
abbrev CutInputs (C : Circuit V s) := V ⊕ ↥C.nonlinearGates

private noncomputable def basisCoeff {U : Type} (u j : U) : ℝ := by
  classical
  exact if j = u then 1 else 0

noncomputable def cutBias (C : Circuit V s) (g : Fin s) : ℝ :=
  match C.gates g with
  | .input _ | .nonlinear _ _ _ _ => 0
  | .affine bias weight _ => bias + ∑ p : Fin g.val, weight p * cutBias C (child g p)
termination_by g.val
decreasing_by exact child_lt _ _

noncomputable def cutCoeff (C : Circuit V s) (g : Fin s) : CutInputs C → ℝ :=
  match C.gates g with
  | .input i => basisCoeff (.inl i)
  | .affine _ weight _ => fun u => ∑ p : Fin g.val, weight p * cutCoeff C (child g p) u
  | .nonlinear _ _ _ _ => fun u => match u with
    | .inl _ => 0
    | .inr m => if m.val = g then 1 else 0
termination_by g.val
decreasing_by exact child_lt _ _

theorem cutCoeff_nonneg (C : Circuit V s) (g : Fin s) (u : CutInputs C) :
    0 ≤ cutCoeff C g u := by
  rw [cutCoeff]
  cases gate : C.gates g with
  | input i =>
    change 0 ≤ basisCoeff (.inl i) u
    unfold basisCoeff
    split <;> norm_num
  | affine bias weight nonneg =>
    exact Finset.sum_nonneg fun p _ => mul_nonneg (nonneg p) (cutCoeff_nonneg C (child g p) u)
  | nonlinear f mono l r =>
    cases u with
    | inl i => exact le_rfl
    | inr m =>
      change 0 ≤ (if m.val = g then (1 : ℝ) else 0)
      split <;> norm_num
termination_by g.val
decreasing_by exact child_lt _ _

theorem cutCoeff_zero_of_later (C : Circuit V s) (g : Fin s) (m : ↥C.nonlinearGates)
    (later : g.val < m.val.val) : cutCoeff C g (.inr m) = 0 := by
  rw [cutCoeff]
  cases gate : C.gates g with
  | input i => simp [basisCoeff]
  | affine bias weight nonneg =>
    change (∑ p : Fin g.val, weight p * cutCoeff C (child g p) (.inr m)) = 0
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [cutCoeff_zero_of_later C (child g p) m ((child_lt g p).trans later), mul_zero]
  | nonlinear f mono l r =>
    have different : m.val ≠ g := fun eq => lt_irrefl _ (by simpa only [eq] using later)
    change (if m.val = g then (1 : ℝ) else 0) = 0
    rw [ite_eq_right different]
termination_by g.val
decreasing_by exact child_lt _ _

private theorem basis_sum {U : Type} [Fintype U] (u : U) (env : U → ℝ) :
    (∑ j, basisCoeff u j * env j) = env u := by
  classical
  rw [Finset.sum_eq_single u]
  · simp [basisCoeff]
  · intro j _ different
    simp [basisCoeff, different]
  · simp

/-- The cut form reproduces the value of a gate when its input coordinates and the
nonlinear coordinates up to that gate hold the circuit values. -/
theorem cutAffine_eq_of_known [Fintype V] (C : Circuit V s) (g : Fin s) (w : V → ℝ)
    (env : CutInputs C → ℝ) (inputs : ∀ v, env (.inl v) = w v)
    (nonlinear : ∀ m : ↥C.nonlinearGates, m.val.val ≤ g.val → env (.inr m) = eval C w m.val) :
    cutBias C g + (∑ u, cutCoeff C g u * env u) = eval C w g := by
  rw [cutBias, cutCoeff]
  cases gate : C.gates g with
  | input i =>
    change 0 + (∑ u, basisCoeff (.inl i) u * env u) = _
    rw [basis_sum, zero_add, inputs i, eval, gate]
  | affine bias weight nonneg =>
    have inner (p : Fin g.val) := cutAffine_eq_of_known C (child g p) w env inputs
      (fun m earlier => nonlinear m (earlier.trans (child_lt g p).le))
    rw [eval, gate]
    calc
      _ = bias + ∑ p : Fin g.val, weight p *
          (cutBias C (child g p) + ∑ u, cutCoeff C (child g p) u * env u) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc, add_assoc]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (CutInputs C)))]
      _ = _ := by simp only [inner]
  | nonlinear f mono l r =>
    let m : ↥C.nonlinearGates := ⟨g, (C.mem_nonlinearGates g).2 (by simp [Circuit.isNonlinear, gate])⟩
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
    exact nonlinear m le_rfl
termination_by g.val
decreasing_by exact child_lt _ _

end PEqualNP.ResolutionCover.AffineMonotone

namespace PEqualNP.ResolutionCover.AffineMonotone

open scoped BigOperators

variable {V : Type} {s t j : ℕ}

-- Only the tags are used: the maximum count is the existing prefix-counting lemma.
private noncomputable def tagGate : Gate V j → ScaledMaxPlus.Gate V j
  | .input i => .input i
  | .affine _ _ _ => .constant 0
  | .nonlinear _ _ l r => .maximum l r

private noncomputable def tagged (C : Circuit V s) : ScaledMaxPlus.Circuit V s where
  gates g := tagGate (C.gates g)
  output := C.output

private theorem tagged_maxima (C : Circuit V s) : (tagged C).maximumGates = C.nonlinearGates := by
  ext g
  simp only [ScaledMaxPlus.Circuit.mem_maximumGates, Circuit.mem_nonlinearGates]
  cases shape : C.gates g <;>
    simp [tagged, tagGate, ScaledMaxPlus.Circuit.isMaximum, Circuit.isNonlinear, shape]

private def prefixCount (C : Circuit V s) (j : ℕ) : ℕ :=
  (C.nonlinearGates.filter (fun g => g.val < j)).card

private theorem prefix_eq (C : Circuit V s) (j : ℕ) :
    ScaledMaxPlus.prefixMaxCount (tagged C) j = prefixCount C j := by
  simp only [ScaledMaxPlus.prefixMaxCount, prefixCount, tagged_maxima]

private theorem prefix_zero (C : Circuit V s) : prefixCount C 0 = 0 := by
  rw [← prefix_eq, ScaledMaxPlus.prefixMaxCount_zero]

private theorem prefix_full (C : Circuit V s) : prefixCount C s = C.nonlinearGates.card := by
  rw [← prefix_eq, ScaledMaxPlus.prefixMaxCount_full, tagged_maxima]

private theorem prefix_step (C : Circuit V s) (g : Fin s) :
    prefixCount C (g.val + 1) = prefixCount C g.val + (if g ∈ C.nonlinearGates then 1 else 0) := by
  simpa only [prefix_eq, tagged_maxima] using ScaledMaxPlus.prefixMaxCount_step (tagged C) g

private def RealizesBefore (C : Circuit V s) (j : ℕ) (D : MonotoneReal.Circuit V t)
    (read : CutInputs C → Fin t) : Prop :=
  ∀ w : V → ℝ,
    (∀ i, D.eval w (read (.inl i)) = w i) ∧
    ∀ m : ↥C.nonlinearGates, m.val.val < j → D.eval w (read (.inr m)) = eval C w m.val

private theorem read_affine [Fintype V] (C : Circuit V s) (j : ℕ)
    (D : MonotoneReal.Circuit V t) (read : CutInputs C → Fin t)
    (known : RealizesBefore C j D read) (w : V → ℝ) (g : Fin s) (earlier : g.val < j) :
    cutBias C g + ∑ u, cutCoeff C g u * D.eval w (read u) = eval C w g :=
  cutAffine_eq_of_known C g w (fun u => D.eval w (read u)) (known w).1
    (fun m hm => (known w).2 m (hm.trans_lt earlier))

private theorem advance_at_nonlinear [Fintype V] (C : Circuit V s) (g : Fin s)
    (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val)
    (gate : C.gates g = .nonlinear f mono l r)
    (D : MonotoneReal.Circuit V t) (read : CutInputs C → Fin t)
    (known : RealizesBefore C g.val D read) :
    ∃ (t' : ℕ) (E : MonotoneReal.Circuit V t') (read' : CutInputs C → Fin t'),
      t' ≤ t + (2 * (Fintype.card (CutInputs C) + 1) + 1) ∧ RealizesBefore C (g.val + 1) E read' := by
  classical
  let gl := child g l
  let gr := child g r
  obtain ⟨tl, DL, liftL, sizeL, keepL, valueL⟩ := MonotoneReal.appendAffine D read
    (cutBias C gl) (cutCoeff C gl) (cutCoeff_nonneg C gl)
  obtain ⟨tr, DR, liftR, sizeR, keepR, valueR⟩ := MonotoneReal.appendAffine DL (liftL ∘ read)
    (cutBias C gr) (cutCoeff C gr) (cutCoeff_nonneg C gr)
  let op : MonotoneReal.Gate V tr := .binary f mono (liftR DL.output) DR.output
  let E := DR.appendGate op
  let reused : CutInputs C → Fin (tr + 1) := Fin.castSucc ∘ liftR ∘ liftL ∘ read
  let read' : CutInputs C → Fin (tr + 1)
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
    change (DR.appendGate op).eval w (DR.appendGate op).output = _
    rw [MonotoneReal.eval_appendGate]
    change f (DR.eval w (liftR DL.output), DR.eval w DR.output) = _
    rw [keepR, left, right]
    conv_rhs => rw [eval, gate]
  have previous (w : V → ℝ) (u : CutInputs C) : E.eval w (reused u) = D.eval w (read u) := by
    simp only [E, reused, Function.comp_apply, MonotoneReal.eval_appendGate_previous, keepR, keepL]
  refine ⟨tr + 1, E, read', by omega, ?_⟩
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

/-- The compiled size depends on the inputs and nonlinear gates. The length,
fanin and real biases of the affine parts do not enter the bound. -/
theorem compress_to_monotone_real [Fintype V] (C : Circuit V s) :
    ∃ (t' : ℕ) (D : MonotoneReal.Circuit V t'),
      t' ≤ ScaledMaxPlus.compressionBudget (Fintype.card V) C.nonlinearGates.card ∧
      ∀ w, D.eval w D.output = eval C w C.output := by
  classical
  let q := Fintype.card (CutInputs C)
  let base := Fintype.card V + 1
  let cost := 2 * (q + 1) + 1
  have prefixes (j : ℕ) : j ≤ s → ∃ (t : ℕ) (D : MonotoneReal.Circuit V t)
      (read : CutInputs C → Fin t),
      t ≤ base + cost * prefixCount C j ∧ RealizesBefore C j D read := by
    induction j with
    | zero =>
      intro _
      let D := MonotoneReal.inputAndZero (V := V)
      let read : CutInputs C → Fin base :=
        Sum.elim (MonotoneReal.inputNode (V := V)) (fun _ => D.output)
      refine ⟨base, D, read, by simp [prefix_zero], ?_⟩
      intro w
      refine ⟨fun i => MonotoneReal.eval_inputAndZero w i, fun m hm => ?_⟩
      exact False.elim (Nat.not_lt_zero _ hm)
    | succ j ih =>
      intro within
      let g : Fin s := ⟨j, by omega⟩
      obtain ⟨t, D, read, budget, known⟩ := ih (by omega)
      have counts := prefix_step C g
      by_cases counted : g ∈ C.nonlinearGates
      · have nonlinear : ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val),
            C.gates g = .nonlinear f mono l r := by
          have truth := (C.mem_nonlinearGates g).mp counted
          cases gate : C.gates g <;> simp [Circuit.isNonlinear, gate] at truth
          exact ⟨_, _, _, _, rfl⟩
        obtain ⟨f, mono, l, r, gate⟩ := nonlinear
        obtain ⟨t', E, read', size, realized⟩ := advance_at_nonlinear C g f mono l r gate D read known
        have count : prefixCount C (j + 1) = prefixCount C j + 1 := by
          simpa only [ite_eq_left counted, g] using counts
        refine ⟨t', E, read', ?_, realized⟩
        rw [count, Nat.mul_add, Nat.mul_one]
        change t' ≤ t + cost at size
        omega
      · have count : prefixCount C (j + 1) = prefixCount C j := by
          simpa only [ite_eq_right counted, Nat.add_zero, g] using counts
        refine ⟨t, D, read, count.symm ▸ budget, ?_⟩
        intro w
        refine ⟨(known w).1, fun m hm => ?_⟩
        have unequal : m.val.val ≠ j := by
          intro eq
          have same : m.val = g := Fin.ext eq
          exact counted (same ▸ m.property)
        exact (known w).2 m (by omega)
  obtain ⟨t, D, read, size, known⟩ := prefixes s le_rfl
  obtain ⟨t', E, _, appendSize, _, value⟩ := MonotoneReal.appendAffine D read
    (cutBias C C.output) (cutCoeff C C.output) (cutCoeff_nonneg C C.output)
  refine ⟨t', E, ?_, fun w => ?_⟩
  · have totalSize : t' ≤ base + cost * prefixCount C s + (q + 1) := by
      change t' ≤ t + q + 1 at appendSize
      omega
    rw [prefix_full C] at totalSize
    have count : base + cost * C.nonlinearGates.card + (q + 1) =
        ScaledMaxPlus.compressionBudget (Fintype.card V) C.nonlinearGates.card := by
      simp only [base, cost, q, Fintype.card_sum, Fintype.card_coe, ScaledMaxPlus.compressionBudget]
      ring
    exact count ▸ totalSize
  · rw [value]
    exact read_affine C s D read known w C.output C.output.isLt

end PEqualNP.ResolutionCover.AffineMonotone

namespace PEqualNP.ResolutionCover.AffineMonotone

open scoped BigOperators

variable {V : Type} {s j : ℕ}

noncomputable def Gate.constant (c : ℝ) : Gate V j :=
  .affine c (fun _ => 0) (fun _ => le_rfl)

noncomputable def Gate.scale (c : ℝ) (nonneg : 0 ≤ c) (p : Fin j) : Gate V j :=
  .affine 0 (fun i => if i = p then c else 0) (by
    intro i
    split
    · exact nonneg
    · exact le_rfl)

noncomputable def Gate.add (l r : Fin j) : Gate V j :=
  .affine 0 (fun i => (if i = l then 1 else 0) + (if i = r then 1 else 0)) (by
    intro i
    exact add_nonneg (by split <;> norm_num) (by split <;> norm_num))

noncomputable def Gate.maximum (l r : Fin j) : Gate V j :=
  .nonlinear (fun p => max p.1 p.2) (fun _ _ le => max_le_max le.1 le.2) l r

noncomputable def Gate.minimum (l r : Fin j) : Gate V j :=
  .nonlinear (fun p => min p.1 p.2) (fun _ _ le => min_le_min le.1 le.2) l r

theorem eval_constant (C : Circuit V s) (w : V → ℝ) (g : Fin s) (c : ℝ)
    (gate : C.gates g = .constant c) : eval C w g = c := by
  rw [eval, gate]
  simp [Gate.constant]

theorem eval_scale (C : Circuit V s) (w : V → ℝ) (g : Fin s) (c : ℝ)
    (nonneg : 0 ≤ c) (p : Fin g.val) (gate : C.gates g = .scale c nonneg p) :
    eval C w g = c * eval C w (child g p) := by
  rw [eval, gate]
  simp [Gate.scale, ite_mul]

theorem eval_add (C : Circuit V s) (w : V → ℝ) (g : Fin s)
    (l r : Fin g.val) (gate : C.gates g = .add l r) :
    eval C w g = eval C w (child g l) + eval C w (child g r) := by
  rw [eval, gate]
  simp [Gate.add, add_mul, Finset.sum_add_distrib, ite_mul]

theorem eval_maximum (C : Circuit V s) (w : V → ℝ) (g : Fin s)
    (l r : Fin g.val) (gate : C.gates g = .maximum l r) :
    eval C w g = max (eval C w (child g l)) (eval C w (child g r)) := by
  rw [eval, gate]
  rfl

theorem eval_minimum (C : Circuit V s) (w : V → ℝ) (g : Fin s)
    (l r : Fin g.val) (gate : C.gates g = .minimum l r) :
    eval C w g = min (eval C w (child g l)) (eval C w (child g r)) := by
  rw [eval, gate]
  rfl

end PEqualNP.ResolutionCover.AffineMonotone

namespace PEqualNP.SparsePartite

open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ResolutionCover
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)

variable {k m : ℕ} {U : Type} [Fintype U]

/-- The binary matching lower bound applies when affine gates are free and only the
other monotone gates are charged. -/
theorem sparse_partite_affine_monotone_lower_bound
    (pairs : TestPairs k m U) (kPos : 0 < k) (mPos : 0 < m)
    (h r : ℕ) (hTwo : 2 ≤ h) (rPos : 0 < r) (ε : ℝ) (gap : 2*ε < (r : ℝ)) (L : ℕ)
    (hard : ∀ s, MonotoneRealDecides U s (decision pairs) → L ≤ s) :
    ∃ (B : Finset Triple) (q : ℕ),
      r*(2*k*m+k+Fintype.card U) ≤ B.card ∧
      B.card ≤ r*(294*2^h*(11*k*m+3*k+8*Fintype.card U)) ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ s (C : AffineMonotone.Circuit ↥B s),
        BinaryWeights.Approximates B (fun w => AffineMonotone.eval C w C.output) ε →
        L ≤ 2*(C.nonlinearGates.card+1)*(B.card+C.nonlinearGates.card+1)+1 := by
  obtain ⟨B, q, lower, upper, long, degree, sat, qPos, balanced, realBound, _⟩ :=
    sparse_partite_binary_lower_bound pairs kPos mPos h r hTwo rPos ε gap L hard
  refine ⟨B, q, lower, upper, long, degree, sat, qPos, balanced, ?_⟩
  intro s C approximation
  obtain ⟨t, D, tBound, evalEq⟩ := AffineMonotone.compress_to_monotone_real C
  have same : (fun w => D.eval w D.output) = (fun w => AffineMonotone.eval C w C.output) :=
    funext evalEq
  have approxD : BinaryWeights.Approximates B (fun w => D.eval w D.output) ε := by
    rw [same]
    exact approximation
  have size : t ≤ 2*(C.nonlinearGates.card+1)*(B.card+C.nonlinearGates.card+1) := by
    change t ≤ 2*(C.nonlinearGates.card+1)*(Fintype.card ↥B+C.nonlinearGates.card+1) at tBound
    simpa only [Fintype.card_coe] using tBound
  exact (realBound t D approxD).trans (Nat.add_le_add_right size 1)

end PEqualNP.SparsePartite

namespace PEqualNP.ResolutionCover.Assignment

open PEqualNP.MonotoneMatching (Edge)
open scoped BigOperators

abbrev Input (n r : ℕ) := Fin r × (Fin n × Fin n)

def edgeWire {n : ℕ} (i j : Fin n) : Bool ⊕ Edge n :=
  if forward : i < j then .inr ⟨(i, j), forward⟩
  else if backward : j < i then .inr ⟨(j, i), backward⟩
  else .inl false

theorem edgeWire_comm {n : ℕ} (i j : Fin n) : edgeWire i j = edgeWire j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [edgeWire, h, not_lt_of_ge h.le]
  · rfl
  · simp [edgeWire, h, not_lt_of_ge h.le]

@[simp] theorem edgeWire_self {n : ℕ} (i : Fin n) : edgeWire i i = .inl false := by
  simp [edgeWire]

def edgeValue {n : ℕ} (x : Edge n → Bool) (i j : Fin n) : Bool :=
  (edgeWire i j).elim id x

def inputWires (n r : ℕ) : Input n r → Bool ⊕ Edge n := fun t => edgeWire t.2.1 t.2.2

/-- A perfect matching, encoded by the fixed-point-free involution swapping its endpoints. -/
def UndirectedPerfect {n : ℕ} (x : Edge n → Bool) : Prop :=
  ∃ p : Equiv.Perm (Fin n), Function.Involutive p ∧ (∀ i, p i ≠ i) ∧
    ∀ i, edgeValue x i (p i) = true

/-- Some set of rows has its enabled columns in a strictly smaller set. -/
def HallDeficient {n : ℕ} (x : Edge n → Bool) : Prop :=
  ∃ A B : Finset (Fin n), B.card < A.card ∧
    ∀ i ∈ A, ∀ j, edgeValue x i j = true → j ∈ B

noncomputable def score {n r : ℕ} (w : Input n r → ℝ) (P : Fin r → Equiv.Perm (Fin n)) : ℝ :=
  ∑ block, ∑ i, w (block, (i, P block i))

def Approximates (n r : ℕ) (F : (Input n r → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∀ w, (∀ t, w t = 0 ∨ w t = 1) →
    (∀ P, score w P ≤ F w + ε) ∧ ∃ P, F w ≤ score w P + ε

private theorem weight_eq {n r : ℕ} (x : Edge n → Bool) (block : Fin r) (i j : Fin n) :
    MonotoneReal.inputWeights (inputWires n r) x (block, (i, j)) =
      MonotoneReal.bitValue (edgeValue x i j) := by
  cases image : edgeWire i j <;>
    simp [MonotoneReal.inputWeights, MonotoneReal.projectInput, MonotoneReal.binary,
      inputWires, edgeValue, image]

private theorem binary_weights {n r : ℕ} (x : Edge n → Bool) (t : Input n r) :
    MonotoneReal.inputWeights (inputWires n r) x t = 0 ∨
      MonotoneReal.inputWeights (inputWires n r) x t = 1 := by
  rcases t with ⟨block, i, j⟩
  rw [weight_eq]
  cases edgeValue x i j <;> simp [MonotoneReal.bitValue]

private theorem perm_omits_of_hall {n : ℕ} {x : Edge n → Bool}
    (deficient : HallDeficient x) (p : Equiv.Perm (Fin n)) : ∃ i, edgeValue x i (p i) = false := by
  obtain ⟨A, B, small, neighbors⟩ := deficient
  by_contra missing
  have on (i : Fin n) : edgeValue x i (p i) = true := by
    cases value : edgeValue x i (p i)
    · exact False.elim (missing ⟨i, value⟩)
    · rfl
  have image : A.map p.toEmbedding ⊆ B := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact neighbors i hi (p i) (on i)
  have atMost : A.card ≤ B.card := by simpa only [Finset.card_map] using Finset.card_le_card image
  omega

private theorem deficient_block {n r : ℕ} {x : Edge n → Bool}
    (deficient : HallDeficient x) (block : Fin r) (p : Equiv.Perm (Fin n)) :
    (∑ i, MonotoneReal.inputWeights (inputWires n r) x (block, (i, p i))) ≤ (n : ℝ) - 1 := by
  obtain ⟨i, off⟩ := perm_omits_of_hall deficient p
  let cost (j : Fin n) : ℝ := MonotoneReal.inputWeights (inputWires n r) x (block, (j, p j))
  have cost_zero : cost i = 0 := by simp [cost, weight_eq, off, MonotoneReal.bitValue]
  have nonnegative (j : Fin n) (_ : j ∈ Finset.univ) : 0 ≤ 1 - cost j := by
    rcases binary_weights x (block, (j, p j)) with zero | one
    · simp [cost, zero]
    · simp [cost, one]
  have deficit : (1 : ℝ) ≤ ∑ j, (1 - cost j) := by
    simpa only [cost_zero, sub_zero] using Finset.single_le_sum nonnegative (Finset.mem_univ i)
  have form : (∑ j, (1 - cost j)) = (n : ℝ) - ∑ j, cost j := by
    simp [Finset.sum_sub_distrib]
  change (∑ j, cost j) ≤ (n : ℝ) - 1
  linarith

/-- A perfect matching scores `r*n`; every assignment on a Hall-deficient
input loses at least one unit per copy. -/
theorem assignment_threshold (n r : ℕ) (F : (Input n r → ℝ) → ℝ) (ε : ℝ)
    (gap : 2 * ε < (r : ℝ)) (approx : Approximates n r F ε) :
    (∀ x, UndirectedPerfect x →
      (r : ℝ) * (n : ℝ) - (r : ℝ) / 2 ≤ F (MonotoneReal.inputWeights (inputWires n r) x)) ∧
    (∀ x, HallDeficient x →
      F (MonotoneReal.inputWeights (inputWires n r) x) < (r : ℝ) * (n : ℝ) - (r : ℝ) / 2) := by
  constructor
  · intro x perfect
    obtain ⟨p, _, _, edges⟩ := perfect
    have exact_score : score (MonotoneReal.inputWeights (inputWires n r) x) (fun _ => p) =
        (r : ℝ) * (n : ℝ) := by
      simp [score, weight_eq, edges, MonotoneReal.bitValue, nsmul_eq_mul]
    have lower := (approx _ (binary_weights x)).1 (fun _ => p)
    rw [exact_score] at lower
    linarith
  · intro x deficient
    obtain ⟨P, upper⟩ := (approx _ (binary_weights x)).2
    have cap : score (MonotoneReal.inputWeights (inputWires n r) x) P ≤
        (r : ℝ) * (n : ℝ) - (r : ℝ) := by
      calc
        _ ≤ ∑ _ : Fin r, ((n : ℝ) - 1) := Finset.sum_le_sum fun block _ =>
          deficient_block deficient block (P block)
        _ = _ := by simp [nsmul_eq_mul]
    linarith

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open PEqualNP.MonotoneMatching (Edge)

/-- An assignment approximation on binary objectives would separate perfect
matchings from Hall-deficient graphs after one threshold. -/
theorem assignment_affine_monotone_lower_bound (n r : ℕ) (ε : ℝ) (gap : 2*ε < (r : ℝ)) (L : ℕ)
    (hard : ∀ t (f : (Edge n → Bool) → Bool), MonotoneRealDecides (Edge n) t f →
      (∀ x, UndirectedPerfect x → f x = true) → (∀ x, HallDeficient x → f x = false) → L ≤ t)
    (s : ℕ) (C : AffineMonotone.Circuit (Input n r) s)
    (approx : Approximates n r (fun w => AffineMonotone.eval C w C.output) ε) :
    L ≤ 2*(C.nonlinearGates.card+1)*(r*(n*n)+C.nonlinearGates.card+1)+1 := by
  classical
  obtain ⟨t, D, cost, equal⟩ := AffineMonotone.compress_to_monotone_real C
  have same : (fun w => D.eval w D.output) = (fun w => AffineMonotone.eval C w C.output) := funext equal
  have approxD : Approximates n r (fun w => D.eval w D.output) ε := by
    rw [same]
    exact approx
  obtain ⟨positive, negative⟩ := assignment_threshold n r (fun w => D.eval w D.output) ε gap approxD
  let θ := (r : ℝ)*(n : ℝ)-(r : ℝ)/2
  let f (x : Edge n → Bool) : Bool :=
    decide (θ ≤ D.eval (MonotoneReal.inputWeights (inputWires n r) x) D.output)
  have decides : MonotoneRealDecides (Edge n) (t+1) f := by
    apply MonotoneReal.project_threshold_decides D (inputWires n r) θ f
    intro x
    simp [f]
  have bound : L ≤ t+1 := by
    apply hard _ f decides
    · intro x yes
      have above : θ ≤ D.eval (MonotoneReal.inputWeights (inputWires n r) x) D.output := positive x yes
      simp [f, above]
    · intro x no
      have below : D.eval (MonotoneReal.inputWeights (inputWires n r) x) D.output < θ := negative x no
      simp [f, not_le_of_gt below]
  have budget : t ≤ 2*(C.nonlinearGates.card+1)*(r*(n*n)+C.nonlinearGates.card+1) := by
    simpa only [ScaledMaxPlus.compressionBudget, Fintype.card_prod, Fintype.card_fin] using cost
  exact bound.trans (Nat.add_le_add_right budget 1)

end PEqualNP.ResolutionCover.Assignment
