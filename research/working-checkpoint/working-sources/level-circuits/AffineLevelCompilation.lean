import LevelAlphabet
import ThresholdLevelProgram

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
