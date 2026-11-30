import ExplicitRealBasis

/-!
# Exact integer simulation of sparse rational circuits

Fix a positive common denominator D. Wire j stores its real value
multiplied by D^(j+1). Each affine coefficient is multiplied by D once
when the circuit is compiled and every earlier operand is aligned by
multiplying by a fixed integral power of D. No division of a computed
value is involved. Fixed min, max, clamp, and complement gates have
the same interpretation at a common positive scale.
-/

namespace PEqualNP.ResolutionCover.ExplicitReal

open BoundedComplement (unitClamp)
open scoped BigOperators

variable {V : Type} {s j : ℕ}

def Gate.parameters : Gate V j → List ℚ
  | .affine bias terms => bias :: terms.map (fun t => t.2.val)
  | _ => []

def Circuit.parameters (C : Circuit V s) : List ℚ :=
  (List.ofFn fun g => (C.gates g).parameters).flatten

theorem Circuit.mem_parameters (C : Circuit V s) (g : Fin s) {a : ℚ}
    (member : a ∈ (C.gates g).parameters) : a ∈ C.parameters :=
  List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨g, rfl⟩, member⟩

/-- A common denominator computable from the listed rational data. -/
def Circuit.commonDenom (C : Circuit V s) : ℕ :=
  (C.parameters.map Rat.den).prod

private theorem pos_list_prod {xs : List ℕ} (positive : ∀ x ∈ xs, 0 < x) : 0 < xs.prod := by
  induction xs with
  | nil => decide
  | cons head tail ih =>
    exact Nat.mul_pos (positive head (by simp)) (ih (fun x h => positive x (by simp [h])))

theorem Circuit.commonDenom_pos (C : Circuit V s) : 0 < C.commonDenom := by
  apply pos_list_prod
  intro x member
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp member
  exact a.den_pos

theorem Circuit.den_dvd_commonDenom (C : Circuit V s) {a : ℚ} (member : a ∈ C.parameters) :
    a.den ∣ C.commonDenom :=
  List.dvd_prod (List.mem_map_of_mem (f := Rat.den) member)

/-- A rational parameter multiplied by the common denominator. -/
def scaledRational (D : ℕ) (a : ℚ) : ℤ :=
  a.num * (↑(D/a.den) : ℤ)

theorem cast_scaledRational (D : ℕ) (a : ℚ) (divides : a.den ∣ D) :
    (scaledRational D a : ℝ) = (D:ℝ)*(a:ℝ) := by
  have divMul : ((D/a.den : ℕ):ℝ)*(a.den:ℝ) = (D:ℝ) := by
    exact_mod_cast Nat.div_mul_cancel divides
  have nonzero : (a.den:ℝ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  rw [scaledRational, Int.cast_mul, Int.cast_natCast, Rat.cast_def, ← mul_div_assoc]
  apply (eq_div_iff nonzero).mpr
  rw [mul_assoc, divMul, mul_comm]

/-- A sparse integer gate uses only fixed coefficient products, affine
sums and comparisons. Two live values are never multiplied. -/
inductive IntegerGate (V : Type) (j : ℕ) where
  | input (i : V) (factor : ℤ)
  | affine (bias : ℤ) (terms : List (Fin j × ℤ))
  | clamp (upper : ℤ) (a : Fin j) (factor : ℤ)
  | minimum (a : Fin j) (factorA : ℤ) (b : Fin j) (factorB : ℤ)
  | maximum (a : Fin j) (factorA : ℤ) (b : Fin j) (factorB : ℤ)

structure IntegerCircuit (V : Type) (s : ℕ) where
  gates : (g : Fin s) → IntegerGate V g.val
  output : Fin s

def IntegerGate.readCount : IntegerGate V j → ℕ
  | .input _ _ => 0
  | .affine _ terms => terms.length
  | .clamp _ _ _ => 1
  | .minimum _ _ _ _ | .maximum _ _ _ _ => 2

def IntegerCircuit.readCount (C : IntegerCircuit V s) : ℕ :=
  ∑ g : Fin s, (C.gates g).readCount

def intEval (C : IntegerCircuit V s) (w : V → ℤ) (g : Fin s) : ℤ :=
  match C.gates g with
  | .input i factor => factor * w i
  | .affine bias terms => bias + (terms.map fun t => t.2 * intEval C w (child g t.1)).sum
  | .clamp upper a factor => min upper (max 0 (factor * intEval C w (child g a)))
  | .minimum a m b n => min (m * intEval C w (child g a)) (n * intEval C w (child g b))
  | .maximum a m b n => max (m * intEval C w (child g a)) (n * intEval C w (child g b))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- Align a numerator at scale D^(a+1) to scale D^k. -/
def alignment (D k a : ℕ) : ℤ := (D:ℤ)^(k-(a+1))

def Gate.integerize (D : ℕ) : Gate V j → IntegerGate V j
  | .input i => .input i ((D:ℤ)^(j+1))
  | .affine b terms => .affine (scaledRational D b*(D:ℤ)^j)
      (terms.map fun t => (t.1, scaledRational D t.2.val * alignment D j t.1.val))
  | .clamp a => .clamp ((D:ℤ)^(j+1)) a (alignment D (j+1) a.val)
  | .minimum a b => .minimum a (alignment D (j+1) a.val) b (alignment D (j+1) b.val)
  | .maximum a b => .maximum a (alignment D (j+1) a.val) b (alignment D (j+1) b.val)
  | .neg a => .affine ((D:ℤ)^(j+1)) [(a, -alignment D (j+1) a.val)]

def Circuit.integerize (C : Circuit V s) (D : ℕ) : IntegerCircuit V s where
  gates g := (C.gates g).integerize D
  output := C.output

theorem integerize_gate (C : Circuit V s) (D : ℕ) (g : Fin s) :
    (C.integerize D).gates g = (C.gates g).integerize D := rfl

@[simp] theorem integerize_output (C : Circuit V s) (D : ℕ) :
    (C.integerize D).output = C.output := rfl

@[simp] theorem Gate.integerize_readCount (D : ℕ) (G : Gate V j) :
    (G.integerize D).readCount = G.readCount := by
  cases G <;> simp [Gate.integerize, IntegerGate.readCount, Gate.readCount]

theorem integerize_readCount (C : Circuit V s) (D : ℕ) :
    (C.integerize D).readCount = C.readCount := by
  simp [IntegerCircuit.readCount, Circuit.readCount, Circuit.integerize]

theorem cast_align_mul (D k a : ℕ) (earlier : a+1 ≤ k) (z : ℤ) (y : ℝ)
    (correct : (z:ℝ) = (D:ℝ)^(a+1)*y) :
    (↑(alignment D k a*z):ℝ) = (D:ℝ)^k*y := by
  simp only [alignment, Int.cast_mul, Int.cast_pow, Int.cast_natCast, correct]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel earlier]

/-- The entire integer trace represents the exact real trace, with one
known positive scale per wire. -/
theorem eval_integerize (C : Circuit V s) (D : ℕ) (w : V → ℤ)
    (covers : ∀ a ∈ C.parameters, a.den ∣ D) (g : Fin s) :
    (intEval (C.integerize D) w g : ℝ) =
      (D:ℝ)^(g.val+1)*eval C (fun v => (w v:ℝ)) g := by
  have aligned (a : Fin g.val) (k : ℕ) (earlier : a.val+1≤k) :
      (↑(alignment D k a.val*intEval (C.integerize D) w (child g a)):ℝ) =
        (D:ℝ)^k*eval C (fun v => (w v:ℝ)) (child g a) := by
    apply cast_align_mul D k a.val earlier
    exact eval_integerize C D w covers (child g a)
  rw [intEval, integerize_gate, eval]
  cases form : C.gates g with
  | input i => simp [Gate.integerize]
  | affine b terms =>
    have biasCovered : b.den ∣ D := covers b (C.mem_parameters g (by simp [form, Gate.parameters]))
    have termCovered (t : Fin g.val × Weight) (ht : t ∈ terms) : t.2.val.den ∣ D :=
      covers t.2.val (C.mem_parameters g (by
        rw [form, Gate.parameters]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
    simp only [Gate.integerize, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast, Int.cast_list_sum, List.map_map]
    rw [cast_scaledRational D b biasCovered]
    have each : terms.map (fun t =>
        (↑((scaledRational D t.2.val * alignment D g.val t.1.val) *
          intEval (C.integerize D) w (child g t.1)) : ℝ)) =
        terms.map (fun t =>
          (D:ℝ)^(g.val+1) * ((t.2.val:ℝ)*eval C (fun v => (w v:ℝ)) (child g t.1))) := by
      apply List.map_congr_left
      intro t ht
      rw [mul_assoc, Int.cast_mul, cast_scaledRational D t.2.val (termCovered t ht),
        aligned t.1 g.val (Nat.succ_le_of_lt t.1.isLt), pow_succ]
      ring
    change (D:ℝ)*(b:ℝ)*(D:ℝ)^g.val +
      (terms.map (fun t => (↑((scaledRational D t.2.val * alignment D g.val t.1.val) *
        intEval (C.integerize D) w (child g t.1)):ℝ))).sum =
      (D:ℝ)^(g.val+1) *
        ((b:ℝ)+(terms.map (fun t => (t.2.val:ℝ)*eval C (fun v => (w v:ℝ)) (child g t.1))).sum)
    rw [each, List.sum_map_mul_left, mul_add, pow_succ]
    ring
  | clamp a =>
    have same := aligned a (g.val+1) (Nat.succ_le_succ a.isLt.le)
    simp only [Gate.integerize, Int.cast_min, Int.cast_max,
      Int.cast_pow, Int.cast_natCast, Int.cast_zero, same, unitClamp]
    rw [mul_min_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by positivity), mul_one, mul_zero]
  | minimum a b =>
    simp only [Gate.integerize, Int.cast_min,
      aligned a _ (Nat.succ_le_succ a.isLt.le), aligned b _ (Nat.succ_le_succ b.isLt.le)]
    rw [mul_min_of_nonneg _ _ (by positivity)]
  | maximum a b =>
    simp only [Gate.integerize, Int.cast_max,
      aligned a _ (Nat.succ_le_succ a.isLt.le), aligned b _ (Nat.succ_le_succ b.isLt.le)]
    rw [mul_max_of_nonneg _ _ (by positivity)]
  | neg a =>
    simp only [Gate.integerize, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Int.cast_add, Int.cast_pow, Int.cast_natCast, neg_mul,
      Int.cast_neg, aligned a _ (Nat.succ_le_succ a.isLt.le), Nat.succ_eq_add_one]
    ring
termination_by g.val
decreasing_by exact child_lt _ _

theorem eval_commonDenom (C : Circuit V s) (w : V → ℤ) (g : Fin s) :
    (intEval (C.integerize C.commonDenom) w g : ℝ) =
      (C.commonDenom:ℝ)^(g.val+1)*eval C (fun v => (w v:ℝ)) g :=
  eval_integerize C C.commonDenom w (fun _ => C.den_dvd_commonDenom) g

/-- A comparison with the fraction p/q needs one exact integer comparison. -/
theorem fraction_threshold_iff_integerize (C : Circuit V s) (w : V → ℤ)
    (g : Fin s) (p : ℤ) (q : ℕ) (positive : 0 < q) :
    (p:ℝ)/(q:ℝ) ≤ eval C (fun v => (w v:ℝ)) g ↔
      p * (C.commonDenom:ℤ)^(g.val+1) ≤
        (q:ℤ) * intEval (C.integerize C.commonDenom) w g := by
  have denPos : (0:ℝ) < (q:ℝ) := by exact_mod_cast positive
  have commonPos : 0 < (C.commonDenom:ℝ) := by exact_mod_cast C.commonDenom_pos
  have scalePos : 0 < (C.commonDenom:ℝ)^(g.val+1) := pow_pos commonPos _
  have scaled := eval_commonDenom C w g
  rw [div_le_iff₀ denPos]
  constructor
  · intro h
    have k := mul_le_mul_of_nonneg_right h scalePos.le
    change (p:ℝ)*(C.commonDenom:ℝ)^(g.val+1) ≤
      eval C (fun v => (w v:ℝ)) g * (q:ℝ) * (C.commonDenom:ℝ)^(g.val+1) at k
    rw [show eval C (fun v => (w v:ℝ)) g * (q:ℝ) * (C.commonDenom:ℝ)^(g.val+1) =
      (q:ℝ)*intEval (C.integerize C.commonDenom) w g by rw [scaled]; ring] at k
    exact_mod_cast k
  · intro h
    have hReal : (p:ℝ)*(C.commonDenom:ℝ)^(g.val+1) ≤
        (q:ℝ)*intEval (C.integerize C.commonDenom) w g := by exact_mod_cast h
    apply le_of_mul_le_mul_right _ scalePos
    rw [scaled] at hReal
    convert hReal using 1
    ring

theorem rational_threshold_iff_integerize (C : Circuit V s) (w : V → ℤ)
    (g : Fin s) (θ : ℚ) :
    (θ:ℝ) ≤ eval C (fun v => (w v:ℝ)) g ↔
      θ.num * (C.commonDenom:ℤ)^(g.val+1) ≤
        (θ.den:ℤ) * intEval (C.integerize C.commonDenom) w g := by
  rw [Rat.cast_def]
  exact fraction_threshold_iff_integerize C w g θ.num θ.den θ.den_pos

end PEqualNP.ResolutionCover.ExplicitReal
