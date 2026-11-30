import NoisyComplementPrecision

/-!
# Robust layered complement pinning

The alphabet of each complement may approximate its values only at the
endpoints of an ordered chain. For the purpose of selecting an interval,
recursively round the complement values to their nearest alphabet elements.
The rounded values still decrease within a layer while earlier layers agree.

When two adjacent endpoints share this rounded signature, pin the original
circuit's complement wires to it. At both endpoints, each pinned complement
is close to the complement of its pinned operand. The operand of the pinned
circuit is monotone between them, so the same estimate holds throughout the
interval. The original circuit therefore admits a monotone approximation
there with its counted gate set unchanged. The error is propagated through
the gates, with local complement rule δ_g + 2 E_operand.
-/
namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

variable {V : Type} {s d r : ℕ}

/-- An assignment of wire values obeys the ordinary gates, with complement values left free. -/
def MonoGateValues (C : Circuit V s) (w : V → ℝ) (v : Fin s → ℝ) : Prop :=
  ∀ g, match C.gates g with
  | .mono (.input i) => v g = w i
  | .mono (.affine bias weight _) => v g = bias + ∑ a, weight a * v (child g a)
  | .mono (.nonlinear F _ a b) => v g = F (v (child g a), v (child g b))
  | .neg _ => True

/-- Ordered inputs and agreement of the relevant complement values imply ordered wire values. -/
theorem le_of_mono_gate_values (C : Circuit V s) (w z : V → ℝ) (u v : Fin s → ℝ)
    (uValues : MonoGateValues C w u) (vValues : MonoGateValues C z v) (ordered : w ≤ z)
    (g : Fin s)
    (agree : ∀ j ∈ C.notGates, wireNotDepth C j ≤ wireNotDepth C g → u j = v j) :
    u g ≤ v g := by
  cases gate : C.gates g with
  | neg a => exact (agree g ((C.mem_notGates_iff g).mpr ⟨a,gate⟩) le_rfl).le
  | mono op =>
    have uLaw := uValues g
    have vLaw := vValues g
    rw [gate] at uLaw vLaw
    have agreesAt (a : Fin g.val) (shallower : wireNotDepth C (child g a) ≤ wireNotDepth C g)
        (j : Fin s) (member : j ∈ C.notGates) (depth : wireNotDepth C j ≤ wireNotDepth C (child g a)) :
        u j = v j := agree j member (depth.trans shallower)
    cases op with
    | input i =>
      change u g = w i at uLaw
      change v g = z i at vLaw
      rw [uLaw, vLaw]
      exact ordered i
    | affine bias weight nonneg =>
      change u g = bias + ∑ a, weight a * u (child g a) at uLaw
      change v g = bias + ∑ a, weight a * v (child g a) at vLaw
      rw [uLaw, vLaw]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro a _
      by_cases positive : 0 < weight a
      · have shallower : wireNotDepth C (child g a) ≤ wireNotDepth C g := by
          conv_rhs => rw [wireNotDepth, gate]
          exact Finset.le_sup (f := fun p : Fin g.val => wireNotDepth C (child g p))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ a, positive⟩)
        exact mul_le_mul_of_nonneg_left
          (le_of_mono_gate_values C w z u v uValues vValues ordered (child g a) (agreesAt a shallower))
          (nonneg a)
      · have zero : weight a = 0 := le_antisymm (le_of_not_gt positive) (nonneg a)
        simp [zero]
    | nonlinear F mono a b =>
      change u g = F (u (child g a), u (child g b)) at uLaw
      change v g = F (v (child g a), v (child g b)) at vLaw
      have depth : wireNotDepth C g = max (wireNotDepth C (child g a)) (wireNotDepth C (child g b)) := by
        conv_lhs => rw [wireNotDepth, gate]
      have shallowA : wireNotDepth C (child g a) ≤ wireNotDepth C g := by
        rw [depth]
        exact le_max_left _ _
      have shallowB : wireNotDepth C (child g b) ≤ wireNotDepth C g := by
        rw [depth]
        exact le_max_right _ _
      rw [uLaw, vLaw]
      exact mono ⟨le_of_mono_gate_values C w z u v uValues vValues ordered (child g a) (agreesAt a shallowA),
        le_of_mono_gate_values C w z u v uValues vValues ordered (child g b) (agreesAt b shallowB)⟩
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem monoGateValues_pin (C : Circuit V s) (pins : Fin s → ℝ) (w : V → ℝ) :
    MonoGateValues C w (AffineMonotone.eval (C.pin pins) w) := by
  intro g
  cases gate : C.gates g with
  | neg _ => trivial
  | mono op =>
    have pinned : (C.pin pins).gates g = op := by simp [Circuit.pin, gate]
    cases op with
    | input i =>
      change AffineMonotone.eval (C.pin pins) w g = w i
      rw [AffineMonotone.eval, pinned]
    | affine bias weight nonneg =>
      change AffineMonotone.eval (C.pin pins) w g =
        bias + ∑ a, weight a * AffineMonotone.eval (C.pin pins) w (child g a)
      rw [AffineMonotone.eval, pinned]
    | nonlinear F mono a b =>
      change AffineMonotone.eval (C.pin pins) w g =
        F (AffineMonotone.eval (C.pin pins) w (child g a), AffineMonotone.eval (C.pin pins) w (child g b))
      rw [AffineMonotone.eval, pinned]

theorem pin_not_value (C : Circuit V s) (pins : Fin s → ℝ) (w : V → ℝ) (g : Fin s)
    (hg : g ∈ C.notGates) : AffineMonotone.eval (C.pin pins) w g = pins g := by
  obtain ⟨a, gate⟩ := (C.mem_notGates_iff g).mp hg
  exact AffineMonotone.eval_constant _ _ _ _ (by simp [Circuit.pin, gate])

/-- Finite-range complement signals that descend after shallower signals agree admit one stable adjacent pair. -/
theorem exists_adjacent_complement_agreement (C : Circuit V s) (values : Fin (r+1) → Fin s → ℝ)
    (levels : Fin s → Finset ℝ) (cap : Fin d → ℕ) (budget : C.respectsLevelBudget levels cap)
    (vals : ∀ a g, g ∈ C.notGates → values a g ∈ levels g)
    (descending : ∀ a b, a ≤ b → ∀ g ∈ C.notGates,
      (∀ j ∈ C.notGates, wireNotDepth C j < wireNotDepth C g → values a j = values b j) →
        values b g ≤ values a g)
    (enough : (∏ i, (cap i+1)) ≤ r) :
    ∃ i : Fin r, ∀ g ∈ C.notGates, values i.castSucc g = values i.succ g := by
  classical
  obtain ⟨depth, layerCap⟩ := budget
  let layer := notLayer C depth
  let width (g : ↥C.notGates) := (levels g.val).card - 1
  let states (a : Fin (r+1)) (g : ↥C.notGates) := levelRank (levels g.val) (values a g.val)
  have valid (a : Fin (r+1)) (g : ↥C.notGates) : states a g ≤ width g :=
    levelRank_le_width _ (vals a g.val g.property)
  have reads (a b : Fin (r+1)) (g : ↥C.notGates) (same : states a g = states b g) :
      values a g.val = values b g.val :=
    (levelRank_injOn (levels g.val)) (vals a g.val g.property) (vals b g.val g.property) same
  have bounded (i : Fin d) : (∑ g ∈ Finset.univ.filter (fun g => layer g = i), width g) ≤ cap i := by
    let includeGate : ↥C.notGates ↪ Fin s := ⟨Subtype.val, Subtype.val_injective⟩
    let fiber := Finset.univ.filter (fun g => layer g = i)
    have image : fiber.map includeGate = C.notGates.filter (fun g => wireNotDepth C g = i.val+1) := by
      ext g
      constructor
      · intro inside
        obtain ⟨t, present, rfl⟩ := Finset.mem_map.mp inside
        have inLayer : layer t = i := (Finset.mem_filter.mp present).2
        have atDepth : (layer t).val+1 = wireNotDepth C t.val := notLayer_depth C depth t
        refine Finset.mem_filter.mpr ⟨t.property, ?_⟩
        change wireNotDepth C t.val = i.val+1
        rw [← atDepth, inLayer]
      · intro inside
        obtain ⟨present, atDepth⟩ := Finset.mem_filter.mp inside
        let t : ↥C.notGates := ⟨g, present⟩
        have inLayer : layer t = i := by
          apply Fin.ext
          have exactDepth : (layer t).val+1 = wireNotDepth C g := notLayer_depth C depth t
          omega
        exact Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inLayer⟩, rfl⟩
    have capAt := layerCap i
    rw [← image, Finset.sum_map] at capAt
    exact capAt
  have decreases (a b : Fin (r+1)) (ab : a ≤ b) (i : Fin d)
      (earlier : ∀ g, layer g < i → states a g = states b g)
      (g : ↥C.notGates) (atLayer : layer g = i) : states b g ≤ states a g := by
    apply levelRank_mono (levels g.val)
    apply descending a b ab g.val g.property
    intro j jNot shallower
    let t : ↥C.notGates := ⟨j,jNot⟩
    have earlierLayer : layer t < i := by
      have tDepth : (layer t).val+1 = wireNotDepth C j := notLayer_depth C depth t
      have gDepth : (layer g).val+1 = wireNotDepth C g.val := notLayer_depth C depth g
      rw [atLayer] at gDepth
      change (layer t).val < i.val
      omega
    exact reads a b t (earlier t earlierLayer)
  obtain ⟨i, same⟩ := exists_equal_adjacent_layer_ranks layer states width cap valid bounded decreases enough
  exact ⟨i, fun g gNot => reads _ _ ⟨g,gNot⟩ (congrFun same ⟨g,gNot⟩)⟩

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

variable {V : Type} {s d r : ℕ}

private theorem nearest_exists (A : Finset ℝ) (nonempty : A.Nonempty) (z : ℝ) :
    ∃ a ∈ A, ∀ b ∈ A, |z-a| ≤ |z-b| := by
  obtain ⟨a, member, least⟩ := Finset.exists_mem_eq_inf' nonempty (fun a => |z-a|)
  exact ⟨a, member, fun b hb => least.symm.trans_le (Finset.inf'_le (fun a => |z-a|) hb)⟩

private noncomputable def nearestLevel (A : Finset ℝ) (z : ℝ) : ℝ := by
  classical
  exact if nonempty : A.Nonempty then (nearest_exists A nonempty z).choose else z

private theorem nearestLevel_mem (A : Finset ℝ) (nonempty : A.Nonempty) (z : ℝ) :
    nearestLevel A z ∈ A := by
  simpa only [nearestLevel, dite_eq_left nonempty] using (nearest_exists A nonempty z).choose_spec.1

private theorem nearestLevel_closest (A : Finset ℝ) (z : ℝ) (a : ℝ) (member : a ∈ A) :
    |z-nearestLevel A z| ≤ |z-a| := by
  have nonempty : A.Nonempty := ⟨a,member⟩
  simpa only [nearestLevel, dite_eq_left nonempty] using (nearest_exists A nonempty z).choose_spec.2 a member

private theorem closer_upper_iff {a b x : ℝ} (ab : a < b) :
    |x-b| ≤ |x-a| ↔ a+b ≤ 2*x := by
  rcases le_total x a with xa | ax
  · rw [abs_of_nonpos (sub_nonpos.mpr (xa.trans ab.le)), abs_of_nonpos (sub_nonpos.mpr xa)]
    constructor <;> intro inequality <;> linarith only [inequality, xa, ab]
  · rcases le_total x b with xb | bx
    · rw [abs_of_nonpos (sub_nonpos.mpr xb), abs_of_nonneg (sub_nonneg.mpr ax)]
      constructor <;> intro inequality <;> linarith only [inequality]
    · rw [abs_of_nonneg (sub_nonneg.mpr bx), abs_of_nonneg (sub_nonneg.mpr ax)]
      constructor <;> intro inequality <;> linarith only [inequality, bx, ab]

private theorem nearestLevel_mono (A : Finset ℝ) : Monotone (nearestLevel A) := by
  classical
  intro x y ordered
  by_cases nonempty : A.Nonempty
  · by_contra! reverse
    have upper := (closer_upper_iff (x := x) reverse).mp
      (nearestLevel_closest A x _ (nearestLevel_mem A nonempty y))
    have reflected : |-y - -nearestLevel A y| ≤ |-y - -nearestLevel A x| := by
      rw [neg_sub_neg, neg_sub_neg, abs_sub_comm (nearestLevel A y) y,
        abs_sub_comm (nearestLevel A x) y]
      exact nearestLevel_closest A y _ (nearestLevel_mem A nonempty x)
    have back := (closer_upper_iff (x := -y) (neg_lt_neg reverse)).mp reflected
    have lower : 2*y ≤ nearestLevel A y+nearestLevel A x := by linarith only [back]
    have same : x = y := le_antisymm ordered (by linarith only [upper, lower])
    exact (lt_irrefl _ (by simpa only [same] using reverse))
  · simpa only [nearestLevel, dite_eq_right nonempty] using ordered

private noncomputable def snappedEval (C : Circuit V s) (levels : Fin s → Finset ℝ)
    (w : V → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .mono (.input i) => w i
  | .mono (.affine bias weight _) => bias+∑ a, weight a*snappedEval C levels w (child g a)
  | .mono (.nonlinear F _ l q) =>
      F (snappedEval C levels w (child g l), snappedEval C levels w (child g q))
  | .neg a => nearestLevel (levels g) (1-snappedEval C levels w (child g a))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem snappedEval_values (C : Circuit V s) (levels : Fin s → Finset ℝ) (w : V → ℝ) :
    MonoGateValues C w (snappedEval C levels w) := by
  intro g
  cases gate : C.gates g with
  | neg a => trivial
  | mono op => cases op <;> rw [snappedEval, gate]

private theorem snappedEval_antitone_of_depth_eq (C : Circuit V s) (levels : Fin s → Finset ℝ)
    (w z : V → ℝ) (ordered : w ≤ z) (g : Fin s) (gNot : g ∈ C.notGates)
    (same : ∀ j ∈ C.notGates, wireNotDepth C j < wireNotDepth C g →
      snappedEval C levels w j = snappedEval C levels z j) :
    snappedEval C levels z g ≤ snappedEval C levels w g := by
  obtain ⟨a,gate⟩ := (C.mem_notGates_iff g).mp gNot
  have earlier : wireNotDepth C (child g a) < wireNotDepth C g := by
    rw [wireNotDepth_neg C g a gate]
    exact Nat.lt_succ_self _
  have childOrder := le_of_mono_gate_values C w z _ _
    (snappedEval_values C levels w) (snappedEval_values C levels z)
    ordered (child g a) (fun j member depth => same j member (depth.trans_lt earlier))
  conv_lhs => rw [snappedEval, gate]
  conv_rhs => rw [snappedEval, gate]
  exact nearestLevel_mono _ (sub_le_sub_left childOrder 1)

/-- An error budget propagated from a local rounding tolerance δ at each complement. -/
noncomputable def roundingError (C : Circuit V s) (L δ : Fin s → ℝ) (g : Fin s) : ℝ :=
  match C.gates g with
  | .mono (.input _) => 0
  | .mono (.affine _ weight _) => ∑ a, weight a*roundingError C L δ (child g a)
  | .mono (.nonlinear _ _ l q) =>
      L g*max (roundingError C L δ (child g l)) (roundingError C L δ (child g q))
  | .neg a => δ g+2*roundingError C L δ (child g a)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem eval_error_of_complement_residuals (C : Circuit V s) (L δ : Fin s → ℝ)
    (lip : C.GateLipschitz L) (w : V → ℝ) (v : Fin s → ℝ) (values : MonoGateValues C w v)
    (residual : ∀ (g : Fin s) (a : Fin g.val), C.gates g = .neg a →
      |v (child g a)-eval C w (child g a)| ≤ roundingError C L δ (child g a) →
      |v g-(1-v (child g a))| ≤ δ g+roundingError C L δ (child g a))
    (g : Fin s) :
    |v g-eval C w g| ≤ roundingError C L δ g := by
  cases gate : C.gates g with
  | neg a =>
    let u := child g a
    have before := eval_error_of_complement_residuals C L δ lip w v values residual u
    have localBound := residual g a gate before
    have subEq : (1-v u)-(1-eval C w u) = eval C w u-v u := by ring
    rw [eval, gate, roundingError, gate]
    change |v g-(1-eval C w u)| ≤ δ g+2*roundingError C L δ u
    calc
      _ ≤ |v g-(1-v u)| + |(1-v u)-(1-eval C w u)| := abs_sub_le _ _ _
      _ = |v g-(1-v u)| + |v u-eval C w u| := by rw [subEq, abs_sub_comm (eval C w u)]
      _ ≤ (δ g+roundingError C L δ u)+roundingError C L δ u := add_le_add localBound before
      _ = _ := by ring
  | mono op =>
    have wire := values g
    rw [gate] at wire
    rw [eval, gate, roundingError, gate]
    cases op with
    | input i =>
      change v g = w i at wire
      simp [wire]
    | affine bias weight nonneg =>
      change v g = bias+∑ a, weight a*v (child g a) at wire
      rw [wire]
      change |(bias+∑ a, weight a*v (child g a))-
        (bias+∑ a, weight a*eval C w (child g a))| ≤ ∑ a, weight a*roundingError C L δ (child g a)
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      simp only [← mul_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul, abs_of_nonneg (nonneg a)]
      exact mul_le_mul_of_nonneg_left
        (eval_error_of_complement_residuals C L δ lip w v values residual (child g a)) (nonneg a)
    | nonlinear F mono l q =>
      let a := (v (child g l),v (child g q))
      let b := (eval C w (child g l),eval C w (child g q))
      change v g = F a at wire
      rw [wire]
      refine (lip.2 g F mono l q gate a b).trans ?_
      exact mul_le_mul_of_nonneg_left
        (max_le_max (eval_error_of_complement_residuals C L δ lip w v values residual (child g l))
          (eval_error_of_complement_residuals C L δ lip w v values residual (child g q))) (lip.1 g)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem snapped_residual (C : Circuit V s) (L δ : Fin s → ℝ) (levels : Fin s → Finset ℝ)
    (w : V → ℝ) (g : Fin s) (a : Fin g.val) (gate : C.gates g = .neg a)
    (close : ∃ p ∈ levels g, |eval C w g-p| ≤ δ g)
    (before : |snappedEval C levels w (child g a)-eval C w (child g a)| ≤ roundingError C L δ (child g a)) :
    |snappedEval C levels w g-(1-snappedEval C levels w (child g a))| ≤ δ g+roundingError C L δ (child g a) := by
  obtain ⟨p, member, near⟩ := close
  let t := 1-snappedEval C levels w (child g a)
  have subEq : t-eval C w g = eval C w (child g a)-snappedEval C levels w (child g a) := by
    rw [eval, gate]
    dsimp only [t]
    ring
  have before' : |t-eval C w g| ≤ roundingError C L δ (child g a) := by
    rw [subEq, abs_sub_comm]
    exact before
  conv_lhs => rw [snappedEval, gate]
  change |nearestLevel (levels g) t-t| ≤ _
  rw [abs_sub_comm]
  exact (nearestLevel_closest (levels g) t p member).trans
    ((abs_sub_le t (eval C w g) p).trans (add_le_add before' near |>.trans_eq (add_comm _ _)))

private theorem snapped_error (C : Circuit V s) (L δ : Fin s → ℝ) (lip : C.GateLipschitz L)
    (levels : Fin s → Finset ℝ) (w : V → ℝ) (close : ∀ g ∈ C.notGates, ∃ p ∈ levels g, |eval C w g-p| ≤ δ g)
    (g : Fin s) :
    |snappedEval C levels w g-eval C w g| ≤ roundingError C L δ g := by
  apply eval_error_of_complement_residuals C L δ lip w _ (snappedEval_values C levels w) _ g
  intro j a gate before
  exact snapped_residual C L δ levels w j a gate (close j ((C.mem_notGates_iff j).mpr ⟨a,gate⟩)) before

private theorem pinned_values_eq (C : Circuit V s) (levels : Fin s → Finset ℝ)
    (pins : Fin s → ℝ) (w : V → ℝ) (agree : ∀ g ∈ C.notGates, pins g = snappedEval C levels w g)
    (g : Fin s) :
    AffineMonotone.eval (C.pin pins) w g = snappedEval C levels w g := by
  have same (j : Fin s) (member : j ∈ C.notGates) :
      AffineMonotone.eval (C.pin pins) w j = snappedEval C levels w j :=
    (pin_not_value C pins w j member).trans (agree j member)
  exact le_antisymm
    (le_of_mono_gate_values C w w _ _ (monoGateValues_pin C pins w) (snappedEval_values C levels w)
      le_rfl g (fun j member _ => same j member))
    (le_of_mono_gate_values C w w _ _ (snappedEval_values C levels w) (monoGateValues_pin C pins w)
      le_rfl g (fun j member _ => (same j member).symm))

private theorem pinned_monotone (C : Circuit V s) (pins : Fin s → ℝ) (g : Fin s) :
    Monotone (fun w => AffineMonotone.eval (C.pin pins) w g) := by
  intro w z ordered
  exact le_of_mono_gate_values C w z _ _ (monoGateValues_pin C pins w) (monoGateValues_pin C pins z)
    ordered g (fun j member _ => (pin_not_value C pins w j member).trans (pin_not_value C pins z j member).symm)

/-- With only endpoint proximity to the alphabets, the rounded NOT signatures select a box.
A pinning of the original gates then stays within the propagated error on the whole box. -/
theorem exists_pinned_layered_noisy_box (C : Circuit V s) (L δ : Fin s → ℝ)
    (lip : C.GateLipschitz L) (levels : Fin s → Finset ℝ) (cap : Fin d → ℕ)
    (budget : C.respectsLevelBudget levels cap) (enough : (∏ i, (cap i+1)) ≤ r)
    (endpoints : Fin (r+1) → V → ℝ) (ordered : Monotone endpoints)
    (close : ∀ i g, g ∈ C.notGates → ∃ a ∈ levels g, |eval C (endpoints i) g-a| ≤ δ g) :
    ∃ (i : Fin r) (D : AffineMonotone.Circuit V s),
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
      ∀ w, endpoints i.castSucc ≤ w → w ≤ endpoints i.succ →
        ∀ t, |AffineMonotone.eval D w t-eval C w t| ≤ roundingError C L δ t := by
  let values (i : Fin (r+1)) := snappedEval C levels (endpoints i)
  have member (i : Fin (r+1)) (g : Fin s) (gNot : g ∈ C.notGates) :
      values i g ∈ levels g := by
    obtain ⟨a,gate⟩ := (C.mem_notGates_iff g).mp gNot
    obtain ⟨p,hp,_⟩ := close i g gNot
    change snappedEval C levels (endpoints i) g ∈ levels g
    rw [snappedEval, gate]
    exact nearestLevel_mem _ ⟨p,hp⟩ _
  obtain ⟨i,agreement⟩ := exists_adjacent_complement_agreement C values levels cap budget member
    (fun a b ab g gNot same => snappedEval_antitone_of_depth_eq C levels _ _
      (ordered ab) g gNot same) enough
  let pins := values i.castSucc
  let D := C.pin pins
  have loEq (g : Fin s) : AffineMonotone.eval D (endpoints i.castSucc) g = values i.castSucc g :=
    pinned_values_eq C levels pins _ (fun _ _ => rfl) g
  have hiEq (g : Fin s) : AffineMonotone.eval D (endpoints i.succ) g = values i.succ g :=
    pinned_values_eq C levels pins _ agreement g
  refine ⟨i,D,pin_nonlinearGates _ _,rfl,?_⟩
  intro w below above t
  apply eval_error_of_complement_residuals C L δ lip w _ (monoGateValues_pin C pins w) _ t
  intro g a gate _
  have gNot := (C.mem_notGates_iff g).mpr ⟨a,gate⟩
  have low := snapped_residual C L δ levels (endpoints i.castSucc) g a gate (close _ _ gNot)
    (snapped_error C L δ lip levels _ (fun j mem => close _ j mem) (child g a))
  have high := snapped_residual C L δ levels (endpoints i.succ) g a gate (close _ _ gNot)
    (snapped_error C L δ lip levels _ (fun j mem => close _ j mem) (child g a))
  change |values i.castSucc g-(1-values i.castSucc (child g a))| ≤ _ at low
  change |values i.succ g-(1-values i.succ (child g a))| ≤ _ at high
  rw [← loEq g, ← loEq (child g a), pin_not_value C pins _ _ gNot] at low
  rw [← hiEq g, ← hiEq (child g a), pin_not_value C pins _ _ gNot] at high
  rw [pin_not_value C pins _ _ gNot]
  have orderLo := pinned_monotone C pins (child g a) below
  have orderHi := pinned_monotone C pins (child g a) above
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp low).1,orderLo],
    by linarith only [(abs_le.mp high).2,orderHi]⟩

end PEqualNP.ResolutionCover.InternalNot
namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

/-- Nonexpansive monotone gates preserve the error bound. Each complement can
add at most one new rounding error after doubling the incoming bound. -/
theorem roundingError_le_notDepth {V : Type} {s : ℕ} (C : Circuit V s)
    (L δ : Fin s → ℝ) (δMax : ℝ) (hMax : 0 ≤ δMax)
    (noise : ∀ g ∈ C.notGates, δ g ≤ δMax)
    (lip : ∀ g ∈ C.nonlinearGates, 0 ≤ L g ∧ L g ≤ 1)
    (rows : ∀ (g : Fin s) (bias : ℝ) (weight : Fin g.val → ℝ)
      (nonneg : ∀ a, 0 ≤ weight a), C.gates g = .mono (.affine bias weight nonneg) →
        (∑ a, weight a) ≤ 1)
    (g : Fin s) :
    roundingError C L δ g ≤ ((2 : ℝ) ^ wireNotDepth C g - 1) * δMax := by
  let bound (u : Fin s) : ℝ := ((2 : ℝ) ^ wireNotDepth C u - 1) * δMax
  have base : (1 : ℝ) ≤ 2 := by norm_num
  have nonneg (u : Fin s) : 0 ≤ bound u := by
    have one_le : (1 : ℝ) ≤ (2 : ℝ) ^ wireNotDepth C u := by
      simpa only [pow_zero] using
        (pow_le_pow_right₀ base (Nat.zero_le (wireNotDepth C u)))
    exact mul_nonneg (sub_nonneg.mpr one_le) hMax
  have mono {u v : Fin s} (h : wireNotDepth C u ≤ wireNotDepth C v) :
      bound u ≤ bound v :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_le_pow_right₀ base h) 1) hMax
  change roundingError C L δ g ≤ bound g
  refine (measure (fun u : Fin s => u.val)).wf.induction
    (C := fun u => roundingError C L δ u ≤ bound u) g ?_
  intro u ih
  have child_bound (i : Fin u.val) :
      roundingError C L δ (child u i) ≤ bound (child u i) :=
    ih (child u i) (AffineMonotone.child_lt u i)
  conv_lhs => rw [roundingError]
  cases gate : C.gates u with
  | neg a =>
    have mem : u ∈ C.notGates := (C.mem_notGates_iff u).mpr ⟨a, gate⟩
    calc
      δ u + 2 * roundingError C L δ (child u a) ≤ δMax + 2 * bound (child u a) :=
        add_le_add (noise u mem) (mul_le_mul_of_nonneg_left (child_bound a) (by norm_num))
      _ = bound u := by
        dsimp only [bound]
        rw [wireNotDepth_neg C u a gate, pow_succ]
        ring
  | mono op =>
    cases op with
    | input i => exact nonneg u
    | affine bias weight positive =>
      have shallow (a : Fin u.val) (ha : 0 < weight a) :
          wireNotDepth C (child u a) ≤ wireNotDepth C u := by
        conv_rhs => rw [wireNotDepth, gate]
        exact Finset.le_sup (f := fun i : Fin u.val => wireNotDepth C (child u i))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
      calc
        (∑ a : Fin u.val, weight a * roundingError C L δ (child u a)) ≤
            ∑ a : Fin u.val, weight a * bound u := by
          apply Finset.sum_le_sum
          intro a _
          by_cases ha : 0 < weight a
          · exact mul_le_mul_of_nonneg_left ((child_bound a).trans (mono (shallow a ha))) (positive a)
          · have hz : weight a = 0 := le_antisymm (le_of_not_gt ha) (positive a)
            simp only [hz, zero_mul, le_refl]
        _ = (∑ a : Fin u.val, weight a) * bound u := by rw [Finset.sum_mul]
        _ ≤ (1 : ℝ) * bound u :=
          mul_le_mul_of_nonneg_right (rows u bias weight positive gate) (nonneg u)
        _ = bound u := one_mul _
    | nonlinear f hf l r =>
      have mem : u ∈ C.nonlinearGates := by
        simp [Circuit.isNonlinear, gate]
      have depth : wireNotDepth C u =
          max (wireNotDepth C (child u l)) (wireNotDepth C (child u r)) := by
        conv_lhs => rw [wireNotDepth, gate]
      have left_le : wireNotDepth C (child u l) ≤ wireNotDepth C u := by
        rw [depth]
        exact le_max_left _ _
      have right_le : wireNotDepth C (child u r) ≤ wireNotDepth C u := by
        rw [depth]
        exact le_max_right _ _
      have largest :
          max (roundingError C L δ (child u l)) (roundingError C L δ (child u r)) ≤ bound u :=
        max_le ((child_bound l).trans (mono left_le)) ((child_bound r).trans (mono right_le))
      exact (mul_le_mul_of_nonneg_left largest (lip u mem).1).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (lip u mem).2 (nonneg u))

end PEqualNP.ResolutionCover.InternalNot

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open PerfectCover (matchingCopies)
open BinaryWeights (RelativeApproximatesOn TwoPositiveWeights)
open scoped BigOperators

variable {c m r h s d : ℕ} {N : Fin (2*c) → Finset (Fin c)}

/-- The scaled positive-weight lower transfer tolerates approximate finite
alphabets at each layer. The counted-gate budget is that of the original circuit. -/
theorem noisy_layered_scaled_positive_separator (B : PartiteMarkedBoard (pairs N m) h)
    (rPos : 0 < r) (C : InternalNot.Circuit ↥(matchingCopies r B.board) s)
    (L δ : Fin s → ℝ) (lip : C.GateLipschitz L)
    (levels : Fin s → Finset ℝ) (cap : Fin d → ℕ)
    (budget : C.respectsLevelBudget levels cap) (enough : (∏ i, (cap i+1)) ≤ r)
    (close : ∀ j g, g ∈ C.notGates → ∃ a ∈ levels g,
      |InternalNot.eval C (positivePrefixWeight B r j) g-a| ≤ δ g)
    (tolerance : InternalNot.roundingError C L δ C.output ≤ ((r*B.q:ℕ):ℝ)*(c:ℝ)/5)
    (cPos : 0 < c) (small : collisionPairCount N ≤ 28*c)
    (approx : RelativeApproximatesOn (matchingCopies r B.board) (TwoPositiveWeights (positiveSpan B r))
      (fun w => InternalNot.eval C w C.output) (1/200)) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) := by
  obtain ⟨j,D,dCount,dOutput,pinned⟩ := InternalNot.exists_pinned_layered_noisy_box C L δ lip
    levels cap budget enough (positivePrefixWeight B r) (positivePrefixWeight_mono B r) close
  apply scaled_positive_separator_of_noisy_box B rPos C j D dCount _ _ tolerance cPos small approx
  intro x
  obtain ⟨below,above⟩ := positiveActiveWeight_between B r j x
  simpa only [dOutput] using pinned _ below above D.output

end PEqualNP.SparsePartite.Collision
