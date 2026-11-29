import PoweredRelativeMatching

/-!
# Minimum perfect-cover weights on two-level inputs

Every selected row contributes the base weight. Each absent selected
test adds a common penalty at its marked row. The resulting minimum
gap is transferred by reflecting a monotone real circuit and shifting
its input, with explicit overhead before a single output threshold.

The same fixed degree-three board handles any finite factor with
weights zero and one. With positive integral weights, a factor R is
handled by adding a penalty one larger than the floor of the baseline
slack divided by the color deficit. For R no greater than the number
of colors, the larger weight is at most the shore size plus one.
-/

namespace PEqualNP.ResolutionCover.BinaryWeights

open MonotoneReal (bitValue)

variable {U V : Type}

/-- Assign each unmarked row its base weight and leave marked weights as inputs. -/
noncomputable def minimumWeightWires (mark : U ↪ V) (base : ℝ) : V → ℝ ⊕ U :=
  Sum.map (fun _ => base) id ∘ markedZeroProjection mark

noncomputable def minimumProbe (base scale : ℝ) (x : U → Bool) (u : U) : ℝ :=
  base + scale*bitValue (!(x u))

@[simp] theorem minimumWeightWires_at_mark (mark : U ↪ V) (base : ℝ) (u : U) :
    minimumWeightWires mark base (mark u) = .inr u := by
  simp [minimumWeightWires]

theorem minimumProbe_levels (base scale : ℝ) (x : U → Bool) (u : U) :
    minimumProbe base scale x u = base ∨ minimumProbe base scale x u = base+scale := by
  cases hit : x u <;> simp [minimumProbe, bitValue, hit]

theorem minimumWeightWires_levels (mark : U ↪ V) (base scale : ℝ) (x : U → Bool) (t : V) :
    (minimumWeightWires mark base t).elim id (minimumProbe base scale x) = base ∨
      (minimumWeightWires mark base t).elim id (minimumProbe base scale x) = base+scale := by
  unfold minimumWeightWires
  simp only [Function.comp_apply]
  cases markedZeroProjection mark t with
  | inl _ => exact Or.inl rfl
  | inr u => exact minimumProbe_levels base scale x u

theorem minimumWeightWires_apply (mark : U ↪ V) (base scale : ℝ) (x : U → Bool) (t : V) :
    (minimumWeightWires mark base t).elim id (minimumProbe base scale x) =
      base + scale*((markedZeroProjection mark t).elim id (fun u => bitValue (!(x u)))) := by
  cases hit : markedOneProjection mark t <;>
    simp [minimumWeightWires, minimumProbe, markedZeroProjection, hit]

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover
open PerfectCover (perfectCNF)
open Polytope (point weightedScore selectedCoordinates)
open MonotoneReal (binary bitValue)
open BinaryWeights (minimumWeightWires minimumProbe minimumWeightWires_apply
  markedZeroProjection projected_zero_marked_score)
open scoped BigOperators

variable {k m h : ℕ} {U : Type} [Fintype U] {pairs : TestPairs k m U}

/-- Probe weights charge a common base for each matching row and a penalty
for each selected test whose bit is zero. -/
theorem projected_minimum_score (M : PartiteMarkedBoard pairs h) (base scale : ℝ)
    (x : U → Bool) (b : ↥M.board → Bool) (valid : Satisfies b (perfectCNF M.board))
    (choose : Fin k → Fin m) (reads : ∀ e : U, b (M.mark e) = fill pairs choose (signal e)) :
    weightedScore (fun t => (minimumWeightWires M.mark base t).elim id (minimumProbe base scale x))
      (point b) = base*(M.q : ℝ)+scale*((lostTests pairs x choose).card : ℝ) := by
  let penalty : U → ℝ := fun e => bitValue (!(x e))
  have selected : (selectedCoordinates b).card = M.q :=
    (card_selected_eq_of_perfect M.board b valid).trans (M.balanced 0)
  have total : (∑ t, point b t) = (M.q : ℝ) := by
    rw [← selected]
    unfold point selectedCoordinates
    rw [← Finset.sum_filter]
    simp
  have loss : (∑ e, penalty e * point b (M.mark e)) = ((lostTests pairs x choose).card : ℝ) := by
    rw [← sum_lostTests pairs x choose]
    refine Finset.sum_congr rfl fun e _ => ?_
    cases used : fill pairs choose (signal e) <;> cases hit : x e <;>
      simp [penalty, point, reads e, used, hit, binary, bitValue]
  have weights : (fun t => (minimumWeightWires M.mark base t).elim id (minimumProbe base scale x)) =
      fun t => base + scale*((markedZeroProjection M.mark t).elim id penalty) :=
    funext fun t => minimumWeightWires_apply M.mark base scale x t
  calc
    _ = base * (∑ t, point b t) +
        scale * weightedScore (fun t => (markedZeroProjection M.mark t).elim id penalty) (point b) := by
      rw [weights]
      simp only [weightedScore, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [total, projected_zero_marked_score, loss]

end PEqualNP.SparsePartite

namespace PEqualNP.ResolutionCover.MonotoneReal

variable {U : Type} {t : ℕ}

private noncomputable def reflectGate {j : ℕ} : Gate U j → Gate U j
  | .input i => .input i
  | .constant c => .constant (-c)
  | .unary f mono i =>
    .unary (fun x => -f (-x)) (fun _ _ h => neg_le_neg (mono (neg_le_neg h))) i
  | .binary f mono l r =>
    .binary (fun x => -f (-x.1, -x.2))
      (fun _ _ h => neg_le_neg (mono ⟨neg_le_neg h.1, neg_le_neg h.2⟩)) l r

/-- Negate both the input and output of each operation to preserve monotonicity. -/
noncomputable def Circuit.reflect (D : Circuit U t) : Circuit U t where
  gates g := reflectGate (D.gates g)
  output := D.output

theorem eval_reflect (D : Circuit U t) (w : U → ℝ) (g : Fin t) :
    D.reflect.eval w g = -(D.eval (fun i => -(w i)) g) := by
  have gate : D.reflect.gates g = reflectGate (D.gates g) := rfl
  rw [D.reflect.eval_step w g, D.eval_step _ g, gate]
  cases D.gates g with
  | input i => simp only [reflectGate, neg_neg]
  | constant _ => rfl
  | unary f mono i =>
    change -f (-(D.reflect.eval w (child g i))) = -(f (D.eval _ (child g i)))
    rw [eval_reflect D w (child g i), neg_neg]
  | binary f mono l r =>
    change -f (-(D.reflect.eval w (child g l)), -(D.reflect.eval w (child g r))) =
      -(f (D.eval _ (child g l), D.eval _ (child g r)))
    rw [eval_reflect D w (child g l), eval_reflect D w (child g r), neg_neg, neg_neg]
termination_by g.val
decreasing_by all_goals exact ScaledMaxPlus.child_lt _ _

private noncomputable def reflectedArgument (b scale z : ℝ) : ℝ :=
  -(b + scale * (1 - z))

private theorem monotone_reflectedArgument (b scale : ℝ) (nonneg : 0 ≤ scale) :
    Monotone (reflectedArgument b scale) := by
  intro x y xy
  exact neg_le_neg (add_le_add (le_refl b) (mul_le_mul_of_nonneg_left (sub_le_sub_left xy 1) nonneg))

private noncomputable def reflectedArguments [Fintype U] (b scale : ℝ) (nonneg : 0 ≤ scale) :
    Circuit U (Fintype.card U + 1 + Fintype.card U) where
  gates := Fin.addCases (motive := fun g => Gate U g.val) (inputAndZero (V := U)).gates
    (fun i => .unary (reflectedArgument b scale) (monotone_reflectedArgument b scale nonneg)
      (Fin.castAdd i.val (inputNode U ((Fintype.equivFin U).symm i))))
  output := Fin.castAdd (Fintype.card U) (inputAndZero (V := U)).output

private noncomputable def reflectedInputTap [Fintype U] (u : U) :
    Fin (Fintype.card U + 1 + Fintype.card U) :=
  Fin.natAdd (Fintype.card U + 1) (Fintype.equivFin U u)

private theorem eval_reflectedArgument [Fintype U] (b scale : ℝ) (nonneg : 0 ≤ scale)
    (w : U → ℝ) (u : U) :
    (reflectedArguments b scale nonneg).eval w (reflectedInputTap u) = reflectedArgument b scale (w u) := by
  let P := reflectedArguments (U := U) b scale nonneg
  have gate : P.gates (reflectedInputTap u) = .unary (reflectedArgument b scale)
      (monotone_reflectedArgument b scale nonneg)
      (Fin.castAdd (Fintype.equivFin U u).val (inputNode U u)) := by
    simp only [P, reflectedArguments, reflectedInputTap, Fin.addCases_right, Equiv.symm_apply_apply]
  have raw : P.gates (Fin.castAdd (Fintype.card U) (inputNode U u)) = .input u := by
    simp only [P, reflectedArguments, Fin.addCases_left]
    simp [inputAndZero, inputNode]
  change P.eval w (reflectedInputTap u) = _
  rw [P.eval_step w (reflectedInputTap u), gate]
  change reflectedArgument b scale (P.eval w (Fin.castAdd (Fintype.card U) (inputNode U u))) = _
  rw [P.eval_step w _, raw]

theorem reflect_shifted_input_real [Fintype U] (D : Circuit U t) (b scale : ℝ)
    (scaleNonneg : 0 ≤ scale) :
    ∃ (v : ℕ) (E : Circuit U v), v ≤ t + 2*Fintype.card U + 1 ∧
      ∀ w : U → ℝ, E.eval w E.output = -(D.eval (fun i => b + scale*(1 - w i)) D.output) := by
  let P := reflectedArguments (U := U) b scale scaleNonneg
  refine ⟨_, D.reflect.withInputPrefix P reflectedInputTap, by omega, fun w => ?_⟩
  change (D.reflect.withInputPrefix P reflectedInputTap).eval w
    (Fin.natAdd (Fintype.card U + 1 + Fintype.card U) D.output) = _
  rw [eval_withInputPrefix, eval_reflect]
  have weights : (fun i => -(P.eval w (reflectedInputTap i))) = fun i => b + scale*(1 - w i) := by
    funext i
    change -((reflectedArguments b scale scaleNonneg).eval w (reflectedInputTap i)) = _
    rw [eval_reflectedArgument, reflectedArgument, neg_neg]
  rw [weights]

/-- A monotone circuit can exchange complemented binary inputs and negated output
after a nonnegative affine change of the input weights. -/
theorem reflect_shifted_input [Fintype U] (D : Circuit U t) (b scale : ℝ) (scaleNonneg : 0 ≤ scale) :
    ∃ (v : ℕ) (E : Circuit U v), v ≤ t + 2*Fintype.card U + 1 ∧
      ∀ x : U → Bool, E.eval (binary x) E.output =
        -(D.eval (fun u => b + scale*bitValue (!(x u))) D.output) := by
  obtain ⟨v, E, size, correct⟩ := reflect_shifted_input_real D b scale scaleNonneg
  refine ⟨v, E, size, fun x => ?_⟩
  rw [correct]
  have weights : (fun i => b + scale*(1 - binary x i)) = fun i => b + scale*bitValue (!(x i)) := by
    funext i
    cases bit : x i <;> simp [binary, bitValue, bit]
  rw [weights]

end PEqualNP.ResolutionCover.MonotoneReal

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)

/-- One-sided factor approximation of a minimum on every two-level input. -/
def MinimumFactorApproximates (B : Finset Triple) (F : (↥B → ℝ) → ℝ)
    (base scale factor : ℝ) : Prop :=
  ∀ w, (∀ t, w t = base ∨ w t = base+scale) →
    (∀ b, Satisfies b (perfectCNF B) → F w ≤ factor*weightedScore w (point b)) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ weightedScore w (point b) ≤ F w

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite

open PEqualNP.ResolutionCover
open Polytope (point weightedScore)
open MonotoneReal (binary reflect_shifted_input)
open BinaryWeights (MinimumFactorApproximates minimumWeightWires minimumProbe minimumWeightWires_levels)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output specializeAffine_nonlinearGates)

variable {k m c h s : ℕ} {U : Type} [Fintype U] {pairs : TestPairs k m U}

theorem projected_minimum_color_caps (M : PartiteMarkedBoard pairs h)
    (F : (↥M.board → ℝ) → ℝ) (base scale factor : ℝ) (scaleNonneg : 0 ≤ scale) (cPos : 0 < c)
    (approx : MinimumFactorApproximates M.board F base scale factor) (x : U → Bool) :
    let value := F (fun t => (minimumWeightWires M.mark base t).elim id (minimumProbe base scale x))
    (Feasible pairs x → value ≤ factor*(base*(M.q : ℝ))) ∧
    (ColorObstruction pairs c x → base*(M.q : ℝ)+scale*CliqueValue.colorDeficit k c ≤ value) := by
  let w : ↥M.board → ℝ :=
    fun t => (minimumWeightWires M.mark base t).elim id (minimumProbe base scale x)
  obtain ⟨upper, lower⟩ := approx w (minimumWeightWires_levels M.mark base scale x)
  constructor
  · intro yes
    obtain ⟨choice, none⟩ := feasible_lostTests_zero pairs x yes
    obtain ⟨b, valid, reads⟩ := M.lifts choice
    have bound := upper b valid
    rw [projected_minimum_score M base scale x b valid choice reads, none, Nat.cast_zero,
      mul_zero, add_zero] at bound
    exact bound
  · intro no
    obtain ⟨b, valid, bound⟩ := lower
    obtain ⟨choice, reads⟩ := M.reads b valid
    rw [projected_minimum_score M base scale x b valid choice reads] at bound
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (color_lostTests_lower pairs x choice no cPos) scaleNonneg)).trans bound

/-- Reflection converts the minimum gap into the usual monotone separator direction. -/
theorem minimum_color_separator (M : PartiteMarkedBoard pairs h) (C : AffineMonotone.Circuit ↥M.board s)
    (base scale factor : ℝ) (scaleNonneg : 0 ≤ scale) (cPos : 0 < c)
    (gap : factor*(base*(M.q : ℝ)) < base*(M.q : ℝ)+scale*CliqueValue.colorDeficit k c)
    (approx : MinimumFactorApproximates M.board (fun w => AffineMonotone.eval C w C.output)
      base scale factor) :
    RealColorSeparates pairs c
      (ScaledMaxPlus.compressionBudget (Fintype.card U) C.nonlinearGates.card+2*Fintype.card U+2) := by
  let σ := minimumWeightWires M.mark base
  let C' := specializeAffine C σ
  obtain ⟨t,D,size,same⟩ := AffineMonotone.compress_to_monotone_real C'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card U) C.nonlinearGates.card := by
    simpa only [C', specializeAffine_nonlinearGates] using size
  have projection (w : U → ℝ) :
      D.eval w D.output = AffineMonotone.eval C (fun j => (σ j).elim id w) C.output := by
    rw [same]
    simpa only [C', specializeAffine_output] using specializeAffine_eval C σ w C.output
  obtain ⟨v,E,extra,reflects⟩ := reflect_shifted_input D base scale scaleNonneg
  have eval (x : U → Bool) : E.eval (binary x) E.output =
      -(AffineMonotone.eval C (fun j => (σ j).elim id (minimumProbe base scale x)) C.output) := by
    rw [reflects x, projection]
    rfl
  let θ := -(factor*(base*(M.q : ℝ))+(base*(M.q : ℝ)+scale*CliqueValue.colorDeficit k c))/2
  refine ⟨v+1, E.withThreshold θ, by omega, ?_, ?_⟩
  · intro x yes
    have cap := (projected_minimum_color_caps M _ base scale factor scaleNonneg cPos approx x).1 yes
    have accepts : θ ≤ E.eval (binary x) E.output := by
      rw [eval x]
      dsimp only [θ, σ]
      linarith only [cap, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left accepts]
  · intro x no
    have cap := (projected_minimum_color_caps M _ base scale factor scaleNonneg cPos approx x).2 no
    have rejects : E.eval (binary x) E.output < θ := by
      rw [eval x]
      dsimp only [θ, σ]
      linarith only [cap, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt rejects)]

end PEqualNP.SparsePartite

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open BinaryWeights (MinimumFactorApproximates)

variable {c : ℕ}

/-- The least integer penalty whose product with the color gap exceeds
the factor slack above the all-positive baseline. -/
def positivePenalty (factor q colors : ℕ) : ℕ :=
  ((factor-1)*q)/colors+1

theorem positive_penalty_gap (factor q colors : ℕ) (factorOne : 1 ≤ factor) (colorsPos : 0 < colors) :
    (factor : ℝ)*(q : ℝ) < (q : ℝ)+(positivePenalty factor q colors : ℝ)*(colors : ℝ) := by
  let slack := (factor-1)*q
  have remainder := Nat.mod_lt slack colorsPos
  have split : (slack/colors)*colors + slack%colors = slack := by
    simpa only [Nat.mul_comm colors] using Nat.div_add_mod slack colors
  have exceeds : slack < positivePenalty factor q colors*colors := by
    change slack < (slack/colors+1)*colors
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have strictReal : ((slack : ℕ) : ℝ) < (positivePenalty factor q colors : ℝ)*(colors : ℝ) := by
    exact_mod_cast exceeds
  dsimp only [slack] at strictReal
  rw [Nat.cast_mul, Nat.cast_sub factorOne, Nat.cast_one] at strictReal
  nlinarith only [strictReal]

theorem positive_penalty_le_shore (factor q colors : ℕ) (within : factor ≤ colors)
    (qPos : 0 < q) (colorsPos : 0 < colors) : positivePenalty factor q colors ≤ q := by
  have strict : factor-1 < colors := by omega
  apply Nat.succ_le_of_lt
  apply (Nat.div_lt_iff_lt_mul colorsPos).mpr
  rw [Nat.mul_comm q colors]
  exact Nat.mul_lt_mul_of_pos_right strict qPos

theorem balanced_color_deficit (cPos : 0 < c) :
    CliqueValue.colorDeficit (2*c) c = (c : ℝ) := by
  have positive : (0 : ℝ) < c := by exact_mod_cast cPos
  unfold CliqueValue.colorDeficit
  push_cast
  field_simp [ne_of_gt positive]
  ring

/-- One fixed board handles all minimum approximation factors. The positive
two-level alphabet varies with the requested factor and the shore size. -/
theorem balanced_minimum_color_family (N : Fin (2*c) → Finset (Fin c)) (m h L : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (q : ℕ),
      4*c*m+2*c+u ≤ B.card ∧ B.card ≤ 294*2^h*(22*c*m+6*c+8*u) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ q ≤ B.card ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (factor : ℝ),
        MinimumFactorApproximates B (fun w => AffineMonotone.eval C w C.output) 0 1 factor →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) ∧
      (∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (factor : ℕ), 1 ≤ factor →
        MinimumFactorApproximates B (fun w => AffineMonotone.eval C w C.output)
          1 (positivePenalty factor q c : ℝ) (factor : ℝ) →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) := by
  obtain ⟨M⟩ := sparse_partite_marked_board (pairs N m) (by omega) mPos h hTwo
  have source := list_lower_of_color_separator N m L lower
  have deficit := balanced_color_deficit cPos
  have shore : M.q ≤ M.board.card := by rw [← M.balanced 0]; exact Finset.card_image_le
  refine ⟨M.board, M.q, ?_, ?_, M.girth, M.degree, M.satisfiable, M.qPos, shore, M.balanced, ?_, ?_⟩
  · simpa only [card_test, ← Nat.mul_assoc] using M.lower
  · simpa only [card_test, ← Nat.mul_assoc] using M.size
  · intro _ C factor approx
    have gap : factor*(0*(M.q : ℝ)) < 0*(M.q : ℝ)+1*CliqueValue.colorDeficit (2*c) c := by
      simpa [deficit] using (show (0 : ℝ) < c by exact_mod_cast cPos)
    have result := source _ (minimum_color_separator M C 0 1 factor (by norm_num) cPos gap approx)
    simpa only [card_test] using result
  · intro _ C factor factorOne approx
    let scale := (positivePenalty factor M.q c : ℝ)
    have gap : (factor : ℝ)*(1*(M.q : ℝ)) < 1*(M.q : ℝ)+scale*CliqueValue.colorDeficit (2*c) c := by
      simpa only [scale, one_mul, deficit] using positive_penalty_gap factor M.q c factorOne cPos
    have result := source _ (minimum_color_separator M C 1 scale (factor : ℝ)
      (by dsimp only [scale]; positivity) cPos gap approx)
    simpa only [card_test] using result

end PEqualNP.SparsePartite.Collision
