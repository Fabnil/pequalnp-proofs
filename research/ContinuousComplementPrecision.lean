import BoundedComplementPrecision
import NoisyComplementPrecision
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Cardinality

/-!
# Continuous gates and finite weight promises

A finite trace of a circuit with nondecreasing binary real gates can be
reproduced using globally Lipschitz nondecreasing binary gates. The wiring,
number of counted gates, and depth of the complement gates are preserved.
On finite two-choice weight promises, this gives exact minimum and maximum
perfect 3DM weights with the previous logarithmic complement budget.
On the connected box between the two weights per coordinate, countable
complement images instead force the complement wires to be constant.
The same degree-three, large-girth family exhibits both conclusions.
-/

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

/-- The amount by which one pair can exceed another in a coordinate. -/
def directedGap (a b : ℝ × ℝ) : ℝ :=
  max 0 (max (a.1-b.1) (a.2-b.2))

private theorem gap_nonneg (a b : ℝ × ℝ) : 0 ≤ directedGap a b := le_max_left _ _

private theorem sub_first_le_gap (a b : ℝ × ℝ) : a.1-b.1 ≤ directedGap a b :=
  (le_max_left _ _).trans (le_max_right _ _)

private theorem sub_second_le_gap (a b : ℝ × ℝ) : a.2-b.2 ≤ directedGap a b :=
  (le_max_right _ _).trans (le_max_right _ _)

private theorem gap_triangle (a b c : ℝ × ℝ) :
    directedGap a c ≤ directedGap a b + directedGap b c := by
  refine max_le (add_nonneg (gap_nonneg a b) (gap_nonneg b c)) (max_le ?_ ?_)
  · linarith only [sub_first_le_gap a b, sub_first_le_gap b c]
  · linarith only [sub_second_le_gap a b, sub_second_le_gap b c]

private theorem gap_le_dist (a b : ℝ × ℝ) :
    directedGap a b ≤ max |a.1-b.1| |a.2-b.2| :=
  max_le ((abs_nonneg _).trans (le_max_left _ _))
    (max_le ((le_abs_self _).trans (le_max_left _ _))
      ((le_abs_self _).trans (le_max_right _ _)))

private theorem gap_eq_zero_of_le {a b : ℝ × ℝ} (h : a ≤ b) :
    directedGap a b = 0 :=
  le_antisymm (max_le le_rfl (max_le (sub_nonpos.mpr h.1) (sub_nonpos.mpr h.2)))
    (gap_nonneg a b)

private noncomputable def traceSlopes (S : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    Finset ℝ := by
  classical
  exact insert 0 ((S.product S).image fun p => (f p.1-f p.2) / directedGap p.1 p.2)

private theorem traceSlopes_nonempty (S : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    (traceSlopes S f).Nonempty := by
  classical
  exact ⟨0, by simp [traceSlopes]⟩

private noncomputable def traceSlope (S : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ :=
  (traceSlopes S f).sup' (traceSlopes_nonempty S f) id

private theorem traceSlope_nonneg (S : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    0 ≤ traceSlope S f := by
  classical
  exact Finset.le_sup' id (by simp [traceSlopes])

private theorem traceSlope_bound (S : Finset (ℝ × ℝ)) {f : ℝ × ℝ → ℝ}
    (mono : MonotoneOn f (S : Set (ℝ × ℝ))) {a b : ℝ × ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    f a - f b ≤ traceSlope S f * directedGap a b := by
  classical
  by_cases positive : 0 < directedGap a b
  · apply (div_le_iff₀ positive).mp
    apply Finset.le_sup' id
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩
  · have nonpos := le_of_not_gt positive
    have ordered : a ≤ b :=
      ⟨sub_nonpos.mp ((sub_first_le_gap a b).trans nonpos),
        sub_nonpos.mp ((sub_second_le_gap a b).trans nonpos)⟩
    exact (sub_nonpos.mpr (mono ha hb ordered)).trans
      (mul_nonneg (traceSlope_nonneg S f) (gap_nonneg a b))

private noncomputable def coneExtension (S : Finset (ℝ × ℝ)) (present : S.Nonempty)
    (f : ℝ × ℝ → ℝ) (L : ℝ) (z : ℝ × ℝ) : ℝ :=
  S.sup' present (fun a => f a - L * directedGap a z)

private theorem coneExtension_directed (S : Finset (ℝ × ℝ)) (present : S.Nonempty)
    (f : ℝ × ℝ → ℝ) (L : ℝ) (nonneg : 0 ≤ L) (x y : ℝ × ℝ) :
    coneExtension S present f L x - coneExtension S present f L y ≤ L * directedGap x y := by
  apply sub_le_iff_le_add.mpr
  apply Finset.sup'_le
  intro a ha
  have below : f a-L*directedGap a y ≤ coneExtension S present f L y :=
    Finset.le_sup' (fun p => f p - L * directedGap p y) ha
  have triangle := mul_le_mul_of_nonneg_left (gap_triangle a x y) nonneg
  linarith only [below, triangle, mul_add L (directedGap a x) (directedGap x y)]

private theorem coneExtension_mono (S : Finset (ℝ × ℝ)) (present : S.Nonempty)
    (f : ℝ × ℝ → ℝ) (L : ℝ) (nonneg : 0 ≤ L) : Monotone (coneExtension S present f L) := by
  intro x y ordered
  have le := coneExtension_directed S present f L nonneg x y
  rw [gap_eq_zero_of_le ordered, mul_zero] at le
  exact sub_nonpos.mp le

private theorem coneExtension_lipschitz (S : Finset (ℝ × ℝ)) (present : S.Nonempty)
    (f : ℝ × ℝ → ℝ) (L : ℝ) (nonneg : 0 ≤ L) (x y : ℝ × ℝ) :
    |coneExtension S present f L x - coneExtension S present f L y| ≤
      L * max |x.1-y.1| |x.2-y.2| := by
  have bound a b := (coneExtension_directed S present f L nonneg a b).trans
    (mul_le_mul_of_nonneg_left (gap_le_dist a b) nonneg)
  apply abs_le.mpr
  constructor
  · have rev := bound y x
    rw [abs_sub_comm y.1 x.1, abs_sub_comm y.2 x.2] at rev
    linarith only [rev]
  · exact bound x y

private theorem coneExtension_agrees (S : Finset (ℝ × ℝ)) (present : S.Nonempty)
    (f : ℝ × ℝ → ℝ) (L : ℝ)
    (secant : ∀ a ∈ S, ∀ b ∈ S, f a - f b ≤ L * directedGap a b)
    (z : ℝ × ℝ) (member : z ∈ S) : coneExtension S present f L z = f z := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro a ha
    linarith only [secant a ha z member]
  · have self := Finset.le_sup' (fun a => f a - L * directedGap a z) member
    change f z - L * directedGap z z ≤ coneExtension S present f L z at self
    rwa [gap_eq_zero_of_le (le_refl z), mul_zero, sub_zero] at self

/-- Exact Lipschitz feasibility for a finite table with coordinatewise
monotonicity. The metric on the space of operand pairs is the maximum norm. -/
theorem finite_monotone_extension_iff (S : Finset (ℝ × ℝ)) (present : S.Nonempty)
    (f : ℝ × ℝ → ℝ) (L : ℝ) (nonneg : 0 ≤ L) :
    (∃ F : ℝ × ℝ → ℝ, Monotone F ∧ (∀ z ∈ S, F z = f z) ∧
      ∀ a b, |F a-F b| ≤ L * max |a.1-b.1| |a.2-b.2|) ↔
    ∀ a ∈ S, ∀ b ∈ S, f a-f b ≤ L * directedGap a b := by
  constructor
  · rintro ⟨F, mono, agree, lip⟩ a ha b hb
    let u := (max a.1 b.1, max a.2 b.2)
    have aLe : a ≤ u := ⟨le_max_left _ _, le_max_left _ _⟩
    have dist : max |u.1-b.1| |u.2-b.2| = directedGap a b := by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_max_right a.1 b.1)),
        abs_of_nonneg (sub_nonneg.mpr (le_max_right a.2 b.2))]
      change max (max a.1 b.1 - b.1) (max a.2 b.2 - b.2) = directedGap a b
      simp only [← max_sub_sub_right, sub_self]
      exact le_antisymm
        (max_le (max_le (sub_first_le_gap a b) (gap_nonneg a b))
          (max_le (sub_second_le_gap a b) (gap_nonneg a b)))
        (max_le ((le_max_right (a.1-b.1) 0).trans (le_max_left _ _))
          (max_le ((le_max_left (a.1-b.1) 0).trans (le_max_left _ _))
            ((le_max_left (a.2-b.2) 0).trans (le_max_right _ _))))
    rw [← agree a ha, ← agree b hb]
    calc
      _ ≤ F u - F b := sub_le_sub_right (mono aLe) _
      _ ≤ |F u - F b| := le_abs_self _
      _ ≤ L * directedGap a b := by simpa only [dist] using lip u b
  · intro secant
    exact ⟨coneExtension S present f L, coneExtension_mono S present f L nonneg,
      fun z => coneExtension_agrees S present f L secant z,
      coneExtension_lipschitz S present f L nonneg⟩

variable {V : Type} {s : ℕ}

private noncomputable def operandSample (C : Circuit V s) (S : Finset (V → ℝ))
    (g : Fin s) (l r : Fin g.val) : Finset (ℝ × ℝ) := by
  classical
  exact (insert (fun _ => 0) S).image (fun w => (eval C w (child g l), eval C w (child g r)))

private theorem operandSample_nonempty (C : Circuit V s) (S : Finset (V → ℝ))
    (g : Fin s) (l r : Fin g.val) : (operandSample C S g l r).Nonempty := by
  classical
  apply Finset.Nonempty.image
  exact ⟨fun _ => 0, Finset.mem_insert_self _ _⟩

private noncomputable def interpolateGate (C : Circuit V s) (S : Finset (V → ℝ))
    (g : Fin s) (old : Gate V g.val) : Gate V g.val :=
  match old with
  | .mono (.nonlinear f _ l r) =>
    let sample := operandSample C S g l r
    let present := operandSample_nonempty C S g l r
    let L := traceSlope sample f
    .mono (.nonlinear (coneExtension sample present f L)
      (coneExtension_mono sample present f L (traceSlope_nonneg sample f)) l r)
  | same => same

private noncomputable def interpolateCircuit (C : Circuit V s) (S : Finset (V → ℝ)) :
    Circuit V s where
  gates g := interpolateGate C S g (C.gates g)
  output := C.output

private noncomputable def interpolationSlope (C : Circuit V s) (S : Finset (V → ℝ))
    (g : Fin s) : ℝ :=
  match C.gates g with
  | .mono (.nonlinear f _ l r) => traceSlope (operandSample C S g l r) f
  | _ => 0

private theorem interpolateCircuit_lip (C : Circuit V s) (S : Finset (V → ℝ)) :
    (interpolateCircuit C S).GateLipschitz (interpolationSlope C S) := by
  constructor
  · intro g
    cases gate : C.gates g with
    | neg _ => simp [interpolationSlope, gate]
    | mono op =>
      cases op <;> simp [interpolationSlope, gate, traceSlope_nonneg]
  · intro g F mono l r replacement a b
    cases gate : C.gates g with
    | neg _ => simp [interpolateCircuit, interpolateGate, gate] at replacement
    | mono op =>
      cases op with
      | input _ => simp [interpolateCircuit, interpolateGate, gate] at replacement
      | affine _ _ _ => simp [interpolateCircuit, interpolateGate, gate] at replacement
      | nonlinear f _ left right =>
        simp only [interpolateCircuit, interpolateGate, gate, Gate.mono.injEq,
          AffineMonotone.Gate.nonlinear.injEq] at replacement
        rw [← replacement.1, interpolationSlope, gate]
        exact coneExtension_lipschitz _ _ _ _ (traceSlope_nonneg _ _) a b

private theorem interpolateCircuit_depth (C : Circuit V s) (S : Finset (V → ℝ))
    (g : Fin s) : wireNotDepth (interpolateCircuit C S) g = wireNotDepth C g := by
  have replaced : (interpolateCircuit C S).gates g = interpolateGate C S g (C.gates g) := rfl
  conv_lhs => rw [wireNotDepth, replaced]
  conv_rhs => rw [wireNotDepth]
  cases gate : C.gates g with
  | neg a =>
    simp only [interpolateGate, interpolateCircuit_depth C S (child g a)]
  | mono op =>
    cases op with
    | input _ => rfl
    | affine _ wt _ =>
      simp only [interpolateGate]
      apply Finset.sup_congr rfl
      intro a _
      exact interpolateCircuit_depth C S (child g a)
    | nonlinear _ _ l r =>
      simp only [interpolateGate, interpolateCircuit_depth C S (child g l),
        interpolateCircuit_depth C S (child g r)]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem interpolateCircuit_eval (C : Circuit V s) (S : Finset (V → ℝ))
    (w : V → ℝ) (member : w ∈ S) (g : Fin s) :
    eval (interpolateCircuit C S) w g = eval C w g := by
  have replaced : (interpolateCircuit C S).gates g = interpolateGate C S g (C.gates g) := rfl
  conv_lhs => rw [eval, replaced]
  conv_rhs => rw [eval]
  cases gate : C.gates g with
  | neg a =>
    simp only [interpolateGate, interpolateCircuit_eval C S w member (child g a)]
  | mono op =>
    cases op with
    | input _ => rfl
    | affine bias _ _ =>
      simp only [interpolateGate]
      apply congrArg (fun t : ℝ => bias+t)
      apply Finset.sum_congr rfl
      intro a _
      rw [interpolateCircuit_eval C S w member (child g a)]
    | nonlinear f mono l r =>
      simp only [interpolateGate, interpolateCircuit_eval C S w member (child g l),
        interpolateCircuit_eval C S w member (child g r)]
      apply coneExtension_agrees
      · exact fun _ ha _ hb => traceSlope_bound _ (mono.monotoneOn _) ha hb
      · classical
        exact Finset.mem_image.mpr ⟨w, Finset.mem_insert_of_mem member, rfl⟩
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- Interpolate each binary gate on the operand pairs it receives on the
sample. Agreement holds on every wire, with the same budget and NOT depth. -/
theorem continuous_on_finite_sample (C : Circuit V s) (S : Finset (V → ℝ)) :
    ∃ (D : Circuit V s) (L : Fin s → ℝ), D.GateLipschitz L ∧ D.output = C.output ∧
      D.notGates = C.notGates ∧ D.nonlinearGates = C.nonlinearGates ∧
      (∀ g, wireNotDepth D g = wireNotDepth C g) ∧
      (∀ w ∈ S, ∀ g, eval D w g = eval C w g) := by
  refine ⟨interpolateCircuit C S, interpolationSlope C S, interpolateCircuit_lip C S, rfl,
    ?_, ?_, interpolateCircuit_depth C S, fun w hw => interpolateCircuit_eval C S w hw⟩
  · ext g
    rw [Circuit.mem_notGates, Circuit.mem_notGates]
    cases gate : C.gates g with
    | neg _ => simp [Circuit.isNot, interpolateCircuit, interpolateGate, gate]
    | mono op => cases op <;> simp [Circuit.isNot, interpolateCircuit, interpolateGate, gate]
  · ext g
    rw [Circuit.mem_nonlinearGates, Circuit.mem_nonlinearGates]
    cases gate : C.gates g with
    | neg _ => simp [Circuit.isNonlinear, interpolateCircuit, interpolateGate, gate]
    | mono op => cases op <;> simp [Circuit.isNonlinear, interpolateCircuit, interpolateGate, gate]

/-- Preconnected countable subsets of the real line contain at most one point. -/
theorem real_countable_preconnected_subsingleton {S : Set ℝ}
    (connected : IsPreconnected S) (countable : S.Countable) : S.Subsingleton := by
  intro a ha b hb
  exact le_antisymm
    (Cardinal.Real.Icc_countable_iff.mp (Set.Countable.mono (connected.Icc_subset hb ha) countable))
    (Cardinal.Real.Icc_countable_iff.mp (Set.Countable.mono (connected.Icc_subset ha hb) countable))

/-- Each binary nonlinear gate is continuous on the whole real plane. -/
def Circuit.ContinuousNonlinear (C : Circuit V s) : Prop :=
  ∀ (g : Fin s) (F : ℝ × ℝ → ℝ) (mono : Monotone F) (l r : Fin g.val),
    C.gates g = .mono (.nonlinear F mono l r) → Continuous F

theorem Circuit.GateLipschitz.continuousNonlinear (C : Circuit V s) {L : Fin s → ℝ}
    (lip : C.GateLipschitz L) : C.ContinuousNonlinear := by
  intro g F mono l r gate
  have bound : LipschitzWith ⟨L g, lip.1 g⟩ F := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    change dist (F a) (F b) ≤ L g * dist a b
    simpa only [Real.dist_eq, Prod.dist_eq] using lip.2 g F mono l r gate a b
  exact bound.continuous

theorem continuous_eval_of_continuous_nonlinear (C : Circuit V s)
    (continuous : C.ContinuousNonlinear) (g : Fin s) :
    Continuous (fun w : V → ℝ => eval C w g) := by
  cases gate : C.gates g with
  | neg a =>
    have expr : (fun w : V → ℝ => eval C w g) = fun w => 1 - eval C w (child g a) := by
      funext w
      rw [eval, gate]
    rw [expr]
    exact continuous_const.sub (continuous_eval_of_continuous_nonlinear C continuous (child g a))
  | mono op =>
    cases op with
    | input i =>
      have expr : (fun w : V → ℝ => eval C w g) = fun w => w i := by
        funext w
        rw [eval, gate]
      rw [expr]
      exact continuous_apply i
    | affine bias weight nonneg =>
      have expr : (fun w : V → ℝ => eval C w g) =
          fun w => bias + ∑ a : Fin g.val, weight a * eval C w (child g a) := by
        funext w
        rw [eval, gate]
      rw [expr]
      exact continuous_const.add (continuous_finsetSum Finset.univ fun a _ =>
        continuous_const.mul (continuous_eval_of_continuous_nonlinear C continuous (child g a)))
    | nonlinear F mono l r =>
      have expr : (fun w : V → ℝ => eval C w g) =
          fun w => F (eval C w (child g l), eval C w (child g r)) := by
        funext w
        rw [eval, gate]
      rw [expr]
      exact (continuous g F mono l r gate).comp
        ((continuous_eval_of_continuous_nonlinear C continuous (child g l)).prodMk
          (continuous_eval_of_continuous_nonlinear C continuous (child g r)))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- Pin each complement at any one input in the same preconnected domain. -/
theorem pin_agrees_on_preconnected_of_countable_not_images (C : Circuit V s)
    (continuous : C.ContinuousNonlinear) {S : Set (V → ℝ)} (connected : IsPreconnected S)
    (w0 w : V → ℝ) (w0Mem : w0 ∈ S) (wMem : w ∈ S)
    (ranges : ∀ j ∈ C.notGates, ((fun z : V → ℝ => eval C z j) '' S).Countable)
    (g : Fin s) : AffineMonotone.eval (C.pin (eval C w0)) w g = eval C w g := by
  apply eval_pin C (eval C w0) w _ g
  intro j member
  let f : (V → ℝ) → ℝ := fun z => eval C z j
  have imageConnected : IsPreconnected (f '' S) :=
    connected.image f (continuous_eval_of_continuous_nonlinear C continuous j).continuousOn
  exact real_countable_preconnected_subsingleton imageConnected (ranges j member)
    ⟨w,wMem,rfl⟩ ⟨w0,w0Mem,rfl⟩

/-- Countable complement ranges on all real inputs permit one global pinning. -/
theorem exists_pinned_of_countable_not_ranges (C : Circuit V s)
    (continuous : C.ContinuousNonlinear)
    (ranges : ∀ j ∈ C.notGates, (Set.range (fun w : V → ℝ => eval C w j)).Countable) :
    ∃ D : AffineMonotone.Circuit V s,
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
      ∀ w g, AffineMonotone.eval D w g = eval C w g := by
  let w0 : V → ℝ := fun _ => 0
  let pins := eval C w0
  have images : ∀ j ∈ C.notGates,
      ((fun w : V → ℝ => eval C w j) '' (Set.univ : Set (V → ℝ))).Countable := by
    intro j member
    simpa only [Set.image_univ] using ranges j member
  refine ⟨C.pin pins, pin_nonlinearGates C pins, rfl, ?_⟩
  intro w g
  exact pin_agrees_on_preconnected_of_countable_not_images C continuous
    isPreconnected_univ w0 w (Set.mem_univ _) (Set.mem_univ _) images g

theorem exists_pinned_of_finite_not_ranges (C : Circuit V s)
    (continuous : C.ContinuousNonlinear)
    (ranges : ∀ j ∈ C.notGates, (Set.range (fun w : V → ℝ => eval C w j)).Finite) :
    ∃ D : AffineMonotone.Circuit V s,
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
      ∀ w g, AffineMonotone.eval D w g = eval C w g :=
  exists_pinned_of_countable_not_ranges C continuous (fun j member => (ranges j member).countable)

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.ResolutionCover.BoundedComplement

open PEqualNP.ProofComplexity (Satisfiable)
open PerfectCover (Triple perfectCNF)
open BinaryWeights (TwoPositiveWeights)
open InternalNot (Circuit eval wireNotDepth)

private noncomputable def twoWeightSample {W : Type} [Fintype W] (span : W → ℕ) :
    Finset (W → ℝ) := by
  classical
  exact Finset.univ.image (fun b : W → Bool => fun t => if b t then 1+(span t:ℝ) else 1)

private theorem mem_twoWeightSample {W : Type} [Fintype W] (span : W → ℕ)
    (w : W → ℝ) (legal : TwoPositiveWeights span w) :
    w ∈ twoWeightSample span := by
  classical
  let bits (t : W) := decide (w t = 1+(span t:ℝ))
  unfold twoWeightSample
  refine Finset.mem_image.mpr ⟨bits, Finset.mem_univ bits, ?_⟩
  funext t
  by_cases high : w t = 1+(span t:ℝ)
  · have bit : bits t = true := decide_eq_true high
    rw [bit]
    exact high.symm
  · have bit : bits t = false := decide_eq_false high
    rw [bit]
    exact ((legal t).resolve_right high).symm

/-- Globally Lipschitz binary gates give the same exact matching extrema
on the two-weight domain, with Boolean complement values there. -/
theorem perfect3dm_two_weight_continuous_boolean_complements (B : Finset Triple)
    (possible : Satisfiable (perfectCNF B)) (span : ↥B → ℕ)
    (positive : ∀ t, 0 < span t) (d : ℕ) (enough : B.card+1 ≤ 2^(d+1)) :
    ∃ (s : ℕ) (D : Circuit ↥B s) (L : Fin s → ℝ)
      (neg : Fin (d+1) → Fin s) (maxOut minOut : Fin s),
      D.GateLipschitz L ∧ D.notGates = Finset.univ.image neg ∧ D.notGates.card = d+1 ∧
      D.nonlinearGates.card ≤ B.card+d+2 ∧ (∀ i, wireNotDepth D (neg i) = i.val+1) ∧
      (∀ (w : ↥B → ℝ), TwoPositiveWeights span w → ∀ g ∈ D.notGates,
        eval D w g = 0 ∨ eval D w g = 1) ∧
      ApproximatesExtremaOn B (TwoPositiveWeights span)
        (fun w => eval D w maxOut) (fun w => eval D w minOut) 1 := by
  obtain ⟨s, C, neg, maxOut, minOut, negs, count, depth, bool, exactValues⟩ :=
    perfect3dm_two_weight_boolean_complements B possible span positive d enough
  obtain ⟨D, L, lip, _, sameNot, sameNonlinear, sameDepth, reads⟩ :=
    InternalNot.continuous_on_finite_sample C (twoWeightSample span)
  have nots := sameNot.trans negs
  have injective : Function.Injective neg := by
    intro a b same
    apply Fin.ext
    exact Nat.add_right_cancel ((depth a).symm.trans
      ((congrArg (wireNotDepth C) same).trans (depth b)))
  have exactCount : D.notGates.card = d+1 := by
    simp only [nots, Finset.card_image_of_injective _ injective, Finset.card_univ, Fintype.card_fin]
  have preserved (w : ↥B → ℝ) (legal : TwoPositiveWeights span w) (g : Fin s) :
      eval D w g = eval C w g := reads w (mem_twoWeightSample span w legal) g
  refine ⟨s, D, L, neg, maxOut, minOut, lip, nots, exactCount,
    by simpa only [sameNonlinear] using count, fun i => (sameDepth _).trans (depth i), ?_, ?_⟩
  · intro w legal g member
    rw [sameNot] at member
    simpa only [preserved w legal g] using bool w g member
  · intro w legal
    simpa only [preserved w legal maxOut, preserved w legal minOut] using exactValues w legal

end PEqualNP.ResolutionCover.BoundedComplement

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

/-- Countable complement images give singleton alphabets on a connected
domain containing the legal weights. One interval suffices at any depth. -/
theorem interval_budget_of_continuous_countable_images {V : Type} {s r : ℕ}
    (C : Circuit V s) (continuous : C.ContinuousNonlinear) {S : Set (V → ℝ)}
    (connected : IsPreconnected S) (baseline : V → ℝ) (baselineMem : baseline ∈ S)
    (ranges : ∀ g ∈ C.notGates, ((fun w : V → ℝ => eval C w g) '' S).Countable)
    (legal : (V → ℝ) → Prop) (inside : ∀ w, legal w → w ∈ S) (rPos : 0 < r) :
    C.IntervalBudget legal r := by
  classical
  let pins := eval C baseline
  let levels (g : Fin s) : Finset ℝ := {pins g}
  have fixed (w : V → ℝ) (memberW : w ∈ S) (g : Fin s) (member : g ∈ C.notGates) :
      eval C w g = pins g := by
    have preserved := pin_agrees_on_preconnected_of_countable_not_images C continuous
      connected baseline w baselineMem memberW ranges g
    obtain ⟨a, gate⟩ := (C.mem_notGates_iff g).mp member
    have atGate : (C.pin pins).gates g = .constant (pins g) := by simp [Circuit.pin, gate]
    exact preserved.symm.trans (AffineMonotone.eval_constant _ _ _ _ atGate)
  refine Or.inr ⟨C.notGates.card, (fun _ => 0), ⟨levels, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro g _
    exact wireNotDepth_le_notCount C g
  · intro i
    simp [levels]
  · intro w admissible g member
    exact Finset.mem_singleton.mpr (fixed w (inside w admissible) g member)
  · simpa using (Nat.succ_le_iff.mpr rPos : 1 ≤ r)

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.ResolutionCover.BinaryWeights

/-- The real box spanned by the two allowable weights in each coordinate. -/
def twoWeightBox {V : Type} (span : V → ℕ) : Set (V → ℝ) :=
  Set.Icc (fun _ => 1) (fun t => 1+(span t : ℝ))

theorem TwoPositiveWeights.mem_twoWeightBox {V : Type} {span : V → ℕ} {w : V → ℝ}
    (legal : TwoPositiveWeights span w) : w ∈ twoWeightBox span := by
  have bound (t : V) : (1 : ℝ) ≤ 1+(span t : ℝ) :=
    le_add_of_nonneg_right (Nat.cast_nonneg _)
  constructor
  · intro t
    exact (legal t).elim (fun h => h.ge) (fun h => (bound t).trans h.ge)
  · intro t
    exact (legal t).elim (fun h => h.le.trans (bound t)) (fun h => h.le)

theorem twoWeightBox_preconnected {V : Type} (span : V → ℕ) :
    IsPreconnected (twoWeightBox span) :=
  (convex_Icc (𝕜 := ℝ) _ _).isPreconnected

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open BinaryWeights (RelativeApproximatesOn TwoPositiveWeights twoWeightBox twoWeightBox_preconnected)
open BoundedComplement (ApproximatesExtremaOn perfect3dm_two_weight_continuous_boolean_complements)
open InternalNot (Circuit eval wireNotDepth interval_budget_of_continuous_countable_images)
open PerfectCover (Triple perfectCNF)

variable {c : ℕ}

/-- The same degree-three, large-girth boards support exact two-weight
optimization with logarithmically many Boolean complements on the promise.
Countability of the complement images on the real two-weight box
restores the lower bound for continuous circuits of arbitrary complement count. -/
theorem scaled_two_weight_continuous_separation (N : Fin (2*c) → Finset (Fin c))
    (m h L r : ℕ) (rPos : 0 < r) (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h)
    (small : collisionPairCount N ≤ 28*c) (source : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (span : ↥B → ℕ),
      r*(4*c*m+2*c+u) ≤ B.card ∧ B.card ≤ r*(294*2^h*(22*c*m+6*c+8*u)) ∧
      NoShort h B ∧ (∀ i v, (degreeFiber B i v).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      (∀ t, 0 < span t ∧ 1+span t ≤ 1+B.card*2^r) ∧
      (∀ (s : ℕ) (D : Circuit ↥B s), D.ContinuousNonlinear →
        (∀ g ∈ D.notGates, ((fun w : ↥B → ℝ => eval D w g) '' twoWeightBox span).Countable) →
        RelativeApproximatesOn B (TwoPositiveWeights span) (fun w => eval D w D.output) (1/200) →
        L ≤ ScaledMaxPlus.compressionBudget u D.nonlinearGates.card+2*u+2) ∧
      ∃ (s : ℕ) (C : Circuit ↥B s) (lip : Fin s → ℝ)
        (neg : Fin (B.card.log2+1) → Fin s) (maxOut minOut : Fin s),
        C.GateLipschitz lip ∧ C.notGates = Finset.univ.image neg ∧
        C.notGates.card = B.card.log2+1 ∧ C.nonlinearGates.card ≤ B.card+B.card.log2+2 ∧
        (∀ i, wireNotDepth C (neg i) = i.val+1) ∧
        (∀ w, TwoPositiveWeights span w → ∀ g ∈ C.notGates, eval C w g = 0 ∨ eval C w g = 1) ∧
        ApproximatesExtremaOn B (TwoPositiveWeights span)
          (fun w => eval C w maxOut) (fun w => eval C w minOut) 1 := by
  obtain ⟨B, _, span, smallBoard, largeBoard, girth, degree, possible, _, _, spanBound, lower⟩ :=
    scaled_positive_family N m h L r rPos cPos mPos hTwo small source
  have fits : B.card+1 ≤ 2^(B.card.log2+1) := Nat.succ_le_of_lt Nat.lt_log2_self
  refine ⟨B, span, smallBoard, largeBoard, girth, degree, possible, spanBound, ?_,
    perfect3dm_two_weight_continuous_boolean_complements B possible span
      (fun t => (spanBound t).1) B.card.log2 fits⟩
  intro s D continuous ranges approx
  let baseline : ↥B → ℝ := fun _ => 1
  have baselineLegal : TwoPositiveWeights span baseline := fun _ => Or.inl rfl
  have budget := interval_budget_of_continuous_countable_images D continuous
    (twoWeightBox_preconnected span) baseline baselineLegal.mem_twoWeightBox ranges
    (TwoPositiveWeights span) (fun _ legal => legal.mem_twoWeightBox) rPos
  exact lower s D budget approx

end PEqualNP.SparsePartite.Collision
