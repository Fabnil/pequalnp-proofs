import MonotoneAffineGateBounds

/-!
# Monotone threshold programs for finite gate alphabets

On Boolean inputs only the operands and results of the counted binary gates
need a common alphabet of m+1 real levels. Encode each result by m unary
threshold bits. Reconstructing its value from successive nonnegative gaps
turns an affine cutoff into a weighted Boolean threshold. For each counted
gate, the two families of m+1 such tests are enough to compute all its output
threshold bits by positive tables. Tests at a gate only read earlier bits.
The final affine output can be compared with any real cutoff.

The replicated binary assignment reduction gives an exact bipartite perfect
matching decision or a separator for the promise with a larger score gap.
There are 2a(m+1)+1 threshold slots of arity at most d+am and am(m+1)^2 table
clause slots for d input coordinates and a counted gates.
-/
namespace PEqualNP.ResolutionCover.LevelCircuits

open PEqualNP.ResolutionCover.MonotoneReal (bitValue)
open scoped BigOperators

structure Alphabet (m : ℕ) where
  value : Fin (m+1) → ℝ
  strict : StrictMono value

variable {m : ℕ}

noncomputable def Alphabet.delta (A : Alphabet m) (i : Fin m) : ℝ :=
  A.value i.succ - A.value i.castSucc

theorem delta_nonneg (A : Alphabet m) (i : Fin m) : 0 ≤ A.delta i :=
  sub_nonneg.mpr (A.strict (Fin.castSucc_lt_succ (i := i))).le

private theorem threshold_term_succ (A : Alphabet m) (i j : Fin m) :
    A.delta j * bitValue (decide (A.value j.succ ≤ A.value i.succ)) =
      A.delta j * bitValue (decide (A.value j.succ ≤ A.value i.castSucc)) +
        (if j = i then A.delta j else 0) := by
  by_cases same : j = i
  · subst j
    have above : ¬ A.value i.succ ≤ A.value i.castSucc :=
      not_le_of_gt (A.strict (Fin.castSucc_lt_succ (i := i)))
    simp [bitValue, above]
  · have unchanged : A.value j.succ ≤ A.value i.succ ↔ A.value j.succ ≤ A.value i.castSucc := by
      have different : j.val ≠ i.val := fun eq => same (Fin.ext eq)
      simp only [A.strict.le_iff_le, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      omega
    simp [unchanged, same]

/-- The sum of adjacent increments up through a level is its offset from the first level. -/
theorem reconstruct_level (A : Alphabet m) (i : Fin (m+1)) :
    A.value 0 + (∑ j : Fin m, A.delta j * bitValue (decide (A.value j.succ ≤ A.value i))) =
      A.value i := by
  induction i using Fin.induction with
  | zero =>
    have above (j : Fin m) : ¬ A.value j.succ ≤ A.value 0 :=
      not_le_of_gt (A.strict (show (0 : Fin (m+1)) < j.succ from Nat.zero_lt_succ j.val))
    simp [bitValue, above]
  | succ i ih =>
    simp_rw [threshold_term_succ A i]
    rw [Finset.sum_add_distrib]
    have increment : (∑ j : Fin m, if j = i then A.delta j else 0) = A.delta i := by simp
    rw [increment, ← add_assoc, ih]
    unfold Alphabet.delta
    ring

/-- A monotone binary gate reaches a threshold exactly when a table entry below the
two input levels reaches it. -/
theorem table_level_correct (A : Alphabet m) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (i j : Fin (m+1)) (θ : ℝ) :
    (∃ a b : Fin (m+1), A.value a ≤ A.value i ∧ A.value b ≤ A.value j ∧
      θ ≤ f (A.value a, A.value b)) ↔ θ ≤ f (A.value i, A.value j) := by
  constructor
  · rintro ⟨a, b, leA, leB, threshold⟩
    exact threshold.trans (mono ⟨leA, leB⟩)
  · intro threshold
    exact ⟨i, j, le_rfl, le_rfl, threshold⟩

end PEqualNP.ResolutionCover.LevelCircuits

namespace PEqualNP.ResolutionCover.LevelCircuits

open scoped BigOperators

abbrev Bits (V : Type) {s : ℕ} (gates : Finset (Fin s)) (m : ℕ) :=
  V ⊕ (↥gates × Fin m)

structure Threshold (B : Type) where
  offset : ℝ
  weight : B → ℝ
  nonneg : ∀ b, 0 ≤ weight b

def Threshold.accept {B : Type} [Fintype B] (T : Threshold B) (x : B → Bool) : Prop :=
  0 ≤ T.offset + ∑ b, T.weight b * MonotoneReal.bitValue (x b)

/-- At each nonlinear position, each level is an OR of two-threshold conjunctions.
The two families of tests are shared by all levels at that position. -/
structure Program (V : Type) {s : ℕ} (gates : Finset (Fin s)) (m : ℕ) where
  left : ↥gates → Fin (m + 1) → Threshold (Bits V gates m)
  right : ↥gates → Fin (m + 1) → Threshold (Bits V gates m)
  table : ↥gates → Fin m → Fin (m + 1) → Fin (m + 1) → Bool
  output : Threshold (Bits V gates m)

namespace Program

variable {V : Type} {s m : ℕ} {gates : Finset (Fin s)}

private def earlierBits (x : V → Bool) (g : ↥gates)
    (run : (k : ↥gates) → k.val.val < g.val.val → Fin m → Bool) : Bits V gates m → Bool
  | .inl u => x u
  | .inr (k, t) => if earlier : k.val.val < g.val.val then run k earlier t else false

variable [Fintype V]

noncomputable def level (P : Program V gates m) (x : V → Bool) (g : ↥gates) (t : Fin m) : Bool := by
  classical
  let env := earlierBits x g (fun k earlier u => level P x k u)
  exact decide (∃ i j, (P.left g i).accept env ∧ (P.right g j).accept env ∧ P.table g t i j = true)
termination_by g.val.val
decreasing_by exact earlier

noncomputable def priorBits (P : Program V gates m) (x : V → Bool) (g : ↥gates) :
    Bits V gates m → Bool :=
  earlierBits x g (fun k _ t => P.level x k t)

@[simp] theorem priorBits_inl (P : Program V gates m) (x : V → Bool) (g : ↥gates) (u : V) :
    P.priorBits x g (.inl u) = x u := rfl

@[simp] theorem priorBits_inr (P : Program V gates m) (x : V → Bool) (g k : ↥gates) (t : Fin m) :
    P.priorBits x g (.inr (k, t)) = if k.val.val < g.val.val then P.level x k t else false := by
  by_cases earlier : k.val.val < g.val.val <;> simp [priorBits, earlierBits, earlier]

theorem level_true_iff (P : Program V gates m) (x : V → Bool) (g : ↥gates) (t : Fin m) :
    P.level x g t = true ↔
      ∃ i j, (P.left g i).accept (P.priorBits x g) ∧ (P.right g j).accept (P.priorBits x g) ∧
        P.table g t i j = true := by
  rw [level]
  simp only [decide_eq_true_eq, priorBits]

noncomputable def finalBits (P : Program V gates m) (x : V → Bool) : Bits V gates m → Bool
  | .inl u => x u
  | .inr (k, t) => P.level x k t

@[simp] theorem finalBits_inl (P : Program V gates m) (x : V → Bool) (u : V) :
    P.finalBits x (.inl u) = x u := rfl

@[simp] theorem finalBits_inr (P : Program V gates m) (x : V → Bool) (k : ↥gates) (t : Fin m) :
    P.finalBits x (.inr (k, t)) = P.level x k t := rfl

noncomputable def eval (P : Program V gates m) (x : V → Bool) : Bool := by
  classical
  exact decide (P.output.accept (P.finalBits x))

theorem eval_true_iff (P : Program V gates m) (x : V → Bool) :
    P.eval x = true ↔ P.output.accept (P.finalBits x) := by
  simp only [eval, decide_eq_true_eq]

end Program

variable {s : ℕ}

/-- The output test and the left and right tests at every nonlinear position. -/
abbrev ThresholdSlot (gates : Finset (Fin s)) (m : ℕ) :=
  Option (↥gates × Fin (m + 1) × Bool)

/-- Potential conjunctions; a table entry equal to false can be omitted. -/
abbrev ClauseSlot (gates : Finset (Fin s)) (m : ℕ) :=
  ↥gates × Fin m × Fin (m + 1) × Fin (m + 1)

theorem card_bits (V : Type) [Fintype V] (gates : Finset (Fin s)) (m : ℕ) :
    Fintype.card (Bits V gates m) = Fintype.card V + gates.card * m := by
  simp only [Bits, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

theorem card_thresholdSlots (gates : Finset (Fin s)) (m : ℕ) :
    Fintype.card (ThresholdSlot gates m) = 2 * gates.card * (m + 1) + 1 := by
  simp only [ThresholdSlot, Fintype.card_option, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, Fintype.card_bool]
  ring

theorem card_clauseSlots (gates : Finset (Fin s)) (m : ℕ) :
    Fintype.card (ClauseSlot gates m) = gates.card * m * (m + 1) ^ 2 := by
  simp only [ClauseSlot, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  ring

end PEqualNP.ResolutionCover.LevelCircuits

namespace PEqualNP.ResolutionCover.LevelCircuits

open scoped BigOperators

variable {V : Type} {s m : ℕ}

/-- Only the inputs and output of each counted gate must lie in the alphabet.
The uncounted affine gates may have arbitrary real ranges. -/
def UsesAlphabet (C : AffineMonotone.Circuit V s) (A : Alphabet m) : Prop :=
  ∀ (x : V → Bool) (g : Fin s) (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val),
    C.gates g = .nonlinear f mono l r →
    let w := MonotoneReal.binary x
    AffineMonotone.eval C w (AffineMonotone.child g l) ∈ Set.range A.value ∧
    AffineMonotone.eval C w (AffineMonotone.child g r) ∈ Set.range A.value ∧
    AffineMonotone.eval C w g ∈ Set.range A.value

private theorem nonlinear_gate (C : AffineMonotone.Circuit V s) (g : ↥C.nonlinearGates) :
    ∃ (f : ℝ × ℝ → ℝ) (mono : Monotone f) (l r : Fin g.val.val),
      C.gates g.val = .nonlinear f mono l r := by
  have selected := (C.mem_nonlinearGates g.val).mp g.property
  cases gate : C.gates g.val <;> simp [AffineMonotone.Circuit.isNonlinear, gate] at selected
  exact ⟨_,_,_,_,rfl⟩

private theorem counted_output_in_alphabet (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (bounded : UsesAlphabet C A) (x : V → Bool) (g : ↥C.nonlinearGates) :
    AffineMonotone.eval C (MonotoneReal.binary x) g.val ∈ Set.range A.value := by
  obtain ⟨f,mono,l,r,gate⟩ := nonlinear_gate C g
  exact (bounded x g.val f mono l r gate).2.2

private noncomputable def unpack (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (z : Bits V C.nonlinearGates m → Bool) : AffineMonotone.CutInputs C → ℝ
  | .inl v => MonotoneReal.bitValue (z (.inl v))
  | .inr g => A.value 0 + ∑ t : Fin m, A.delta t * MonotoneReal.bitValue (z (.inr (g,t)))

private theorem unpack_level (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (z : Bits V C.nonlinearGates m → Bool) (g : ↥C.nonlinearGates) (u : ℝ)
    (range : u ∈ Set.range A.value)
    (bits : ∀ t : Fin m, z (.inr (g,t)) = decide (A.value t.succ ≤ u)) : unpack C A z (.inr g) = u := by
  obtain ⟨i,rfl⟩ := range
  simp only [unpack]
  simp_rw [bits]
  exact reconstruct_level A i

/-- Write an affine cutoff as a nonnegative weighted threshold of the raw
bits and the unary level bits of the counted gates. -/
noncomputable def affineThreshold (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (g : Fin s) (θ : ℝ) : Threshold (Bits V C.nonlinearGates m) where
  offset := AffineMonotone.cutBias C g - θ +
    ∑ i : ↥C.nonlinearGates, AffineMonotone.cutCoeff C g (.inr i) * A.value 0
  weight
    | .inl v => AffineMonotone.cutCoeff C g (.inl v)
    | .inr (i,t) => AffineMonotone.cutCoeff C g (.inr i) * A.delta t
  nonneg := by
    rintro (v | ⟨i,t⟩)
    · exact AffineMonotone.cutCoeff_nonneg C g (.inl v)
    · exact mul_nonneg (AffineMonotone.cutCoeff_nonneg C g (.inr i)) (delta_nonneg A t)

theorem affineThreshold_accept_iff [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (g : Fin s) (θ : ℝ) (z : Bits V C.nonlinearGates m → Bool) :
    (affineThreshold C A g θ).accept z ↔
      θ ≤ AffineMonotone.cutBias C g + ∑ u, AffineMonotone.cutCoeff C g u * unpack C A z u := by
  simp only [Threshold.accept, affineThreshold, Fintype.sum_sum_type, Fintype.sum_prod_type, unpack]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  constructor <;> intro h <;> linarith only [h]

private noncomputable def constantFalse (B : Type) : Threshold B :=
  ⟨-1, fun _ => 0, fun _ => le_rfl⟩

/-- Compile both input cutoffs and the monotone table of every counted gate. -/
noncomputable def compile (C : AffineMonotone.Circuit V s) (A : Alphabet m) (θ : ℝ) :
    Program V C.nonlinearGates m where
  left g i := match C.gates g.val with
    | .nonlinear _ _ l _ => affineThreshold C A (AffineMonotone.child g.val l) (A.value i)
    | _ => constantFalse _
  right g i := match C.gates g.val with
    | .nonlinear _ _ _ r => affineThreshold C A (AffineMonotone.child g.val r) (A.value i)
    | _ => constantFalse _
  table g t i j := match C.gates g.val with
    | .nonlinear f _ _ _ => decide (A.value t.succ ≤ f (A.value i, A.value j))
    | _ => false
  output := affineThreshold C A C.output θ

private theorem cutoff_from_bits [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (bounded : UsesAlphabet C A) (x : V → Bool) (g : Fin s) (θ : ℝ)
    (z : Bits V C.nonlinearGates m → Bool) (raw : ∀ v, z (.inl v) = x v)
    (known : ∀ h : ↥C.nonlinearGates, h.val.val ≤ g.val → ∀ t : Fin m,
      z (.inr (h,t)) = decide (A.value t.succ ≤ AffineMonotone.eval C (MonotoneReal.binary x) h.val)) :
    (affineThreshold C A g θ).accept z ↔ θ ≤ AffineMonotone.eval C (MonotoneReal.binary x) g := by
  have readInputs (v : V) : unpack C A z (.inl v) = MonotoneReal.binary x v := by
    simp [unpack, MonotoneReal.binary, raw]
  have readComputed (h : ↥C.nonlinearGates) (earlier : h.val.val ≤ g.val) :
      unpack C A z (.inr h) = AffineMonotone.eval C (MonotoneReal.binary x) h.val :=
    unpack_level C A z h _ (counted_output_in_alphabet C A bounded x h) (known h earlier)
  rw [affineThreshold_accept_iff,
    AffineMonotone.cutAffine_eq_of_known C g (MonotoneReal.binary x) (unpack C A z) readInputs readComputed]

private theorem bool_eq_of_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem compile_level [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m) (θ : ℝ)
    (bounded : UsesAlphabet C A) (x : V → Bool) (g : ↥C.nonlinearGates) (t : Fin m) :
    (compile C A θ).level x g t =
      decide (A.value t.succ ≤ AffineMonotone.eval C (MonotoneReal.binary x) g.val) := by
  classical
  let P := compile C A θ
  let w := MonotoneReal.binary x
  have levels (k : ℕ) : ∀ g : ↥C.nonlinearGates, g.val.val = k → ∀ t : Fin m,
      P.level x g t = decide (A.value t.succ ≤ AffineMonotone.eval C w g.val) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro g rfl t
      obtain ⟨f,mono,l,r,gate⟩ := nonlinear_gate C g
      obtain ⟨⟨i,hi⟩,⟨j,hj⟩,_⟩ := bounded x g.val f mono l r gate
      change A.value i = AffineMonotone.eval C w (AffineMonotone.child g.val l) at hi
      change A.value j = AffineMonotone.eval C w (AffineMonotone.child g.val r) at hj
      let z := P.priorBits x g
      have accepts (u : Fin s) (earlier : u.val < g.val.val) (b : ℝ) :
          (affineThreshold C A u b).accept z ↔ b ≤ AffineMonotone.eval C w u := by
        apply cutoff_from_bits C A bounded x u b z
        · intro v
          simp [z]
        · intro h below t
          have less : h.val.val < g.val.val := below.trans_lt earlier
          simpa [z, less] using ih h.val.val less h rfl t
      have left (a : Fin (m+1)) :
          (P.left g a).accept z ↔ A.value a ≤ AffineMonotone.eval C w (AffineMonotone.child g.val l) := by
        have eq : P.left g a = affineThreshold C A (AffineMonotone.child g.val l) (A.value a) := by
          simp [P, compile, gate]
        rw [eq]
        exact accepts _ (AffineMonotone.child_lt g.val l) _
      have right (b : Fin (m+1)) :
          (P.right g b).accept z ↔ A.value b ≤ AffineMonotone.eval C w (AffineMonotone.child g.val r) := by
        have eq : P.right g b = affineThreshold C A (AffineMonotone.child g.val r) (A.value b) := by
          simp [P, compile, gate]
        rw [eq]
        exact accepts _ (AffineMonotone.child_lt g.val r) _
      have row (a b : Fin (m+1)) :
          P.table g t a b = true ↔ A.value t.succ ≤ f (A.value a,A.value b) := by
        simp [P, compile, gate]
      have output : AffineMonotone.eval C w g.val =
          f (AffineMonotone.eval C w (AffineMonotone.child g.val l),
             AffineMonotone.eval C w (AffineMonotone.child g.val r)) := by
        rw [AffineMonotone.eval, gate]
      apply bool_eq_of_true_iff
      rw [Program.level_true_iff]
      change (∃ a b : Fin (m+1), (P.left g a).accept z ∧
        (P.right g b).accept z ∧ P.table g t a b = true) ↔ _
      simp only [left, right, row, decide_eq_true_eq, output]
      rw [← hi, ← hj]
      exact table_level_correct A f mono i j (A.value t.succ)
  exact levels g.val.val g rfl t

/-- The acyclic threshold program exactly decides the output cutoff on
Boolean inputs. No range restriction is imposed on the final affine value. -/
theorem compile_eval [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m) (θ : ℝ)
    (bounded : UsesAlphabet C A) (x : V → Bool) :
    (compile C A θ).eval x = decide (θ ≤ AffineMonotone.eval C (MonotoneReal.binary x) C.output) := by
  apply bool_eq_of_true_iff
  rw [Program.eval_true_iff, decide_eq_true_eq]
  change (affineThreshold C A C.output θ).accept ((compile C A θ).finalBits x) ↔ _
  apply cutoff_from_bits C A bounded x
  · intro v
    simp
  · intro h _ t
    simpa using compile_level C A θ bounded x h t

end PEqualNP.ResolutionCover.LevelCircuits

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

def matrixWires (n r : ℕ) : Input n r → Bool ⊕ (Fin n × Fin n) :=
  fun t => .inr t.2

def BipartitePerfect {n : ℕ} (x : (Fin n × Fin n) → Bool) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i, x (i, p i) = true

private theorem matrix_weight {n r : ℕ} (x : (Fin n × Fin n) → Bool) (t : Input n r) :
    MonotoneReal.inputWeights (matrixWires n r) x t = MonotoneReal.bitValue (x t.2) := rfl

private theorem matrix_binary_weights {n r : ℕ} (x : (Fin n × Fin n) → Bool) (t : Input n r) :
    MonotoneReal.inputWeights (matrixWires n r) x t = 0 ∨
      MonotoneReal.inputWeights (matrixWires n r) x t = 1 := by
  rw [matrix_weight]
  cases x t.2 <;> simp [MonotoneReal.bitValue]

private theorem matrix_deficit {n r : ℕ} {x : (Fin n × Fin n) → Bool}
    (none : ¬ BipartitePerfect x) (block : Fin r) (p : Equiv.Perm (Fin n)) :
    (∑ i, MonotoneReal.inputWeights (matrixWires n r) x (block, (i, p i))) ≤ (n : ℝ) - 1 := by
  obtain ⟨i, off⟩ : ∃ i, x (i, p i) = false := by
    by_contra noOff
    apply none
    refine ⟨p, fun i => ?_⟩
    cases value : x (i, p i)
    · exact (noOff ⟨i, value⟩).elim
    · rfl
  let cost (j : Fin n) := MonotoneReal.inputWeights (matrixWires n r) x (block, (j, p j))
  have cost_zero : cost i = 0 := by simp [cost, matrix_weight, off, MonotoneReal.bitValue]
  have nonnegative (j : Fin n) (_ : j ∈ Finset.univ) : 0 ≤ 1 - cost j := by
    rcases matrix_binary_weights x (block, (j, p j)) with zero | one
    · simp [cost, zero]
    · simp [cost, one]
  have deficit : (1 : ℝ) ≤ ∑ j, (1 - cost j) := by
    simpa only [cost_zero, sub_zero] using Finset.single_le_sum nonnegative (Finset.mem_univ i)
  have form : (∑ j, (1 - cost j)) = (n : ℝ) - ∑ j, cost j := by
    simp [Finset.sum_sub_distrib]
  change (∑ j, cost j) ≤ (n : ℝ) - 1
  linarith

/-- Repeating a binary matrix separates a perfect assignment from all other inputs. -/
theorem matrix_assignment_threshold (n r : ℕ) (F : (Input n r → ℝ) → ℝ) (ε : ℝ)
    (gap : 2*ε < (r : ℝ)) (approx : Approximates n r F ε) (x : (Fin n × Fin n) → Bool) :
    (r : ℝ)*(n : ℝ)-(r : ℝ)/2 ≤ F (MonotoneReal.inputWeights (matrixWires n r) x) ↔
      BipartitePerfect x := by
  constructor
  · intro high
    by_contra none
    obtain ⟨P, upper⟩ := (approx _ (matrix_binary_weights x)).2
    have cap : score (MonotoneReal.inputWeights (matrixWires n r) x) P ≤
        (r : ℝ)*(n : ℝ)-(r : ℝ) := by
      calc
        _ ≤ ∑ _ : Fin r, ((n : ℝ)-1) := Finset.sum_le_sum fun block _ =>
          matrix_deficit none block (P block)
        _ = _ := by simp [nsmul_eq_mul]
    linarith
  · rintro ⟨p, edges⟩
    have exact_score : score (MonotoneReal.inputWeights (matrixWires n r) x) (fun _ => p) =
        (r : ℝ)*(n : ℝ) := by
      simp [score, matrix_weight, edges, MonotoneReal.bitValue, nsmul_eq_mul]
    have lower := (approx _ (matrix_binary_weights x)).1 (fun _ => p)
    rw [exact_score] at lower
    linarith

def AtMostMatched {n : ℕ} (q : ℕ) (x : (Fin n × Fin n) → Bool) : Prop :=
  ∀ p : Equiv.Perm (Fin n), (Finset.univ.filter (fun i => x (i, p i) = true)).card ≤ q

private theorem matrix_block_score {n r : ℕ} (x : (Fin n × Fin n) → Bool)
    (block : Fin r) (p : Equiv.Perm (Fin n)) :
    (∑ i, MonotoneReal.inputWeights (matrixWires n r) x (block, (i, p i))) =
      ((Finset.univ.filter (fun i => x (i, p i) = true)).card : ℝ) := by
  calc
    _ = ∑ i : Fin n, if x (i, p i) = true then (1 : ℝ) else 0 := by
      simp [matrix_weight, MonotoneReal.bitValue]
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- If each negative assignment uses at most `q` enabled entries, the score gap is `r*(n-q)`. -/
theorem matrix_assignment_gap (n r q : ℕ) (F : (Input n r → ℝ) → ℝ) (ε : ℝ)
    (gap : 2*ε < (r : ℝ)*((n : ℝ)-(q : ℝ))) (approx : Approximates n r F ε)
    (x : (Fin n × Fin n) → Bool) :
    (BipartitePerfect x →
      (r : ℝ)*((n : ℝ)+(q : ℝ))/2 ≤ F (MonotoneReal.inputWeights (matrixWires n r) x)) ∧
    (AtMostMatched q x →
      F (MonotoneReal.inputWeights (matrixWires n r) x) < (r : ℝ)*((n : ℝ)+(q : ℝ))/2) := by
  rw [mul_sub] at gap
  constructor
  · rintro ⟨p, edges⟩
    have exact_score : score (MonotoneReal.inputWeights (matrixWires n r) x) (fun _ => p) =
        (r : ℝ)*(n : ℝ) := by
      simp [score, matrix_block_score, edges, nsmul_eq_mul]
    have lower := (approx _ (matrix_binary_weights x)).1 (fun _ => p)
    rw [exact_score] at lower
    rw [mul_add]
    linarith
  · intro few
    obtain ⟨P, upper⟩ := (approx _ (matrix_binary_weights x)).2
    have cap : score (MonotoneReal.inputWeights (matrixWires n r) x) P ≤ (r : ℝ)*(q : ℝ) := by
      calc
        _ ≤ ∑ _ : Fin r, (q : ℝ) := Finset.sum_le_sum fun block _ => by
          rw [matrix_block_score]
          exact Nat.cast_le.mpr (few (P block))
        _ = _ := by simp [nsmul_eq_mul]
    rw [mul_add]
    linarith

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.LevelCircuits

/-- On a replicated matrix, thresholding the assignment approximation yields
the exact bipartite perfect matching predicate. The program has the slot
bounds in `card_thresholdSlots` and `card_clauseSlots`. -/
theorem compile_bipartite_perfect (n r : ℕ) {s m : ℕ}
    (C : AffineMonotone.Circuit (Assignment.Input n r) s) (A : Alphabet m)
    (bounded : UsesAlphabet C A) (ε : ℝ) (gap : 2*ε < (r : ℝ))
    (approx : Assignment.Approximates n r (fun w => AffineMonotone.eval C w C.output) ε) :
    ∃ P : Program (Assignment.Input n r) C.nonlinearGates m,
      ∀ x : (Fin n × Fin n) → Bool, P.eval (fun p => x p.2) = true ↔ Assignment.BipartitePerfect x := by
  let θ := (r : ℝ)*(n : ℝ)-(r : ℝ)/2
  refine ⟨compile C A θ, fun x => ?_⟩
  rw [compile_eval C A θ bounded, decide_eq_true_eq]
  have wires : MonotoneReal.binary (fun p : Assignment.Input n r => x p.2) =
      MonotoneReal.inputWeights (Assignment.matrixWires n r) x := rfl
  rw [wires]
  exact Assignment.matrix_assignment_threshold n r (fun w => AffineMonotone.eval C w C.output) ε gap approx x

/-- For the matching promise, a negative input with at most q usable rows in
each permutation leaves an additive gap of r(n-q). -/
theorem compile_bipartite_assignment_gap (n r q : ℕ) {s m : ℕ}
    (C : AffineMonotone.Circuit (Assignment.Input n r) s) (A : Alphabet m)
    (bounded : UsesAlphabet C A) (ε : ℝ) (gap : 2*ε < (r : ℝ)*((n : ℝ)-(q : ℝ)))
    (approx : Assignment.Approximates n r (fun w => AffineMonotone.eval C w C.output) ε) :
    ∃ P : Program (Assignment.Input n r) C.nonlinearGates m,
      ∀ x : (Fin n × Fin n) → Bool,
        (Assignment.BipartitePerfect x → P.eval (fun p => x p.2) = true) ∧
        (Assignment.AtMostMatched q x → P.eval (fun p => x p.2) = false) := by
  let θ := (r : ℝ)*((n : ℝ)+(q : ℝ))/2
  refine ⟨compile C A θ, fun x => ?_⟩
  rw [compile_eval C A θ bounded]
  have wires : MonotoneReal.binary (fun p : Assignment.Input n r => x p.2) =
      MonotoneReal.inputWeights (Assignment.matrixWires n r) x := rfl
  rw [wires]
  obtain ⟨positive, negative⟩ := Assignment.matrix_assignment_gap n r q
    (fun w => AffineMonotone.eval C w C.output) ε gap approx x
  constructor
  · intro yes
    have above : θ ≤ AffineMonotone.eval C (MonotoneReal.inputWeights (Assignment.matrixWires n r) x)
        C.output := positive yes
    simp [above]
  · intro no
    have below : AffineMonotone.eval C (MonotoneReal.inputWeights (Assignment.matrixWires n r) x)
        C.output < θ := negative no
    simp [not_le_of_gt below]

end PEqualNP.ResolutionCover.LevelCircuits
