import SumNegationNormalForm

namespace PEqualNP.ResolutionCover.ExplicitReal

open RationalSimulation (DescriptionBound)
open scoped BigOperators

variable {V : Type} {s : ℕ}

private def layerBias (k : ℕ) : ℚ := ((1 - (k : ℤ) : ℤ) : ℚ)

private theorem layerBias_real (k : ℕ) : (layerBias k : ℝ) = 1 - (k : ℝ) := by
  norm_num [layerBias]

private theorem layerBias_num_le (k : ℕ) : (layerBias k).num.natAbs ≤ k+1 := by
  rw [layerBias, Rat.num_intCast]
  simpa [sub_eq_add_neg, Nat.add_comm] using Int.natAbs_add_le 1 (-(k : ℤ))

/-- Replace the aggregate complement by its value on the layer of sum `k`. -/
def freezeSumNegation (C : Circuit V s) (inv : Fin s) (k : ℕ) : Circuit V s where
  gates g := if g = inv then .affine (layerBias k) [] else C.gates g
  output := C.output

@[simp] theorem freezeSumNegation_output (C : Circuit V s) (inv : Fin s) (k : ℕ) :
    (freezeSumNegation C inv k).output = C.output := rfl

private theorem freeze_gate_self (C : Circuit V s) (inv : Fin s) (k : ℕ) :
    (freezeSumNegation C inv k).gates inv = .affine (layerBias k) [] := by
  simp [freezeSumNegation]

private theorem freeze_gate_ne (C : Circuit V s) (inv : Fin s) (k : ℕ) {g : Fin s}
    (different : g ≠ inv) : (freezeSumNegation C inv k).gates g = C.gates g := by
  simp [freezeSumNegation, different]

theorem freezeSumNegation_notGates (C : Circuit V s) (inv : Fin s) (k : ℕ)
    (unique : C.notGates = {inv}) : (freezeSumNegation C inv k).notGates = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g member
  have neg := (Circuit.mem_notGates _ _).mp member
  by_cases same : g = inv
  · subst g
    simp [freeze_gate_self, Gate.isNot] at neg
  · rw [freeze_gate_ne C inv k same] at neg
    have old := (Circuit.mem_notGates C g).mpr neg
    rw [unique, Finset.mem_singleton] at old
    exact same old

private theorem eval_freeze_wire (C : Circuit V s) (inv : Fin s) (k : ℕ)
    (w : V → ℝ) (fixed : eval C w inv = (layerBias k : ℝ)) (g : Fin s) :
    eval (freezeSumNegation C inv k) w g = eval C w g := by
  by_cases same : g = inv
  · subst g
    rw [fixed]
    conv_lhs => rw [eval, freeze_gate_self]
    simp
  · have prior (a : Fin g.val) :
        eval (freezeSumNegation C inv k) w (child g a) = eval C w (child g a) :=
      eval_freeze_wire C inv k w fixed (child g a)
    conv_lhs => rw [eval, freeze_gate_ne C inv k same]
    conv_rhs => rw [eval]
    cases C.gates g <;> simp only [prior]
termination_by g.val
decreasing_by exact child_lt _ _

theorem eval_freezeSumNegation {V : Type} [Fintype V] (C : Circuit V s) (inv : Fin s) (k : ℕ)
    (invValue : ∀ w, eval C w inv = 1 - ∑ v, w v)
    (w : V → ℝ) (layer : (∑ v, w v) = (k : ℝ)) (g : Fin s) :
    eval (freezeSumNegation C inv k) w g = eval C w g := by
  apply eval_freeze_wire
  rw [invValue w, layer, layerBias_real]

private theorem freeze_readCount_le (C : Circuit V s) (inv : Fin s) (k : ℕ) :
    (freezeSumNegation C inv k).readCount ≤ C.readCount := by
  unfold Circuit.readCount
  apply Finset.sum_le_sum
  intro g _
  by_cases same : g = inv
  · subst g
    simp [freeze_gate_self, Gate.readCount]
  · rw [freeze_gate_ne C inv k same]

private def denominatorBits (values : List ℚ) : ℕ :=
  (values.map fun a => a.den.log2+1).sum

private theorem denominatorBits_flatten (lists : List (List ℚ)) :
    denominatorBits lists.flatten = (lists.map denominatorBits).sum := by
  induction lists with
  | nil => rfl
  | cons head tail ih =>
    change ((head ++ tail.flatten).map fun a => a.den.log2+1).sum =
      denominatorBits head + (tail.map denominatorBits).sum
    rw [List.map_append, List.sum_append]
    change denominatorBits head + denominatorBits tail.flatten = _
    rw [ih]

private theorem denominatorBits_circuit (C : Circuit V s) :
    denominatorBits C.parameters = ∑ g : Fin s, denominatorBits (C.gates g).parameters := by
  rw [Circuit.parameters, denominatorBits_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem freeze_denominatorBits_le (C : Circuit V s) (inv : Fin s) (k : ℕ) :
    denominatorBits (freezeSumNegation C inv k).parameters ≤ denominatorBits C.parameters + 1 := by
  simp only [denominatorBits_circuit]
  calc
    _ ≤ ∑ g : Fin s, (denominatorBits (C.gates g).parameters + if g = inv then 1 else 0) := by
      apply Finset.sum_le_sum
      intro g _
      by_cases same : g = inv
      · subst g
        simp [freeze_gate_self, denominatorBits, Gate.parameters, layerBias]
      · simp [freeze_gate_ne C inv k same, same]
    _ = _ := by simp [Finset.sum_add_distrib]

theorem freezeSumNegation_descriptionBound (C : Circuit V s) (inv : Fin s) (k : ℕ)
    {S : ℕ} (bound : DescriptionBound C S) :
    DescriptionBound (freezeSumNegation C inv k) (S+k+1) := by
  constructor
  · have gates := bound.gates
    omega
  · exact (freeze_readCount_le C inv k).trans (bound.references.trans (by omega))
  · change denominatorBits (freezeSumNegation C inv k).parameters ≤ S+k+1
    have old : denominatorBits C.parameters ≤ S := bound.denominatorBits
    exact (freeze_denominatorBits_le C inv k).trans (by omega)
  · intro a member
    obtain ⟨values, atGate, inside⟩ := List.mem_flatten.mp member
    obtain ⟨g,rfl⟩ := List.mem_ofFn.mp atGate
    by_cases same : g = inv
    · subst g
      rw [freeze_gate_self] at inside
      have equal : a = layerBias k := by simpa [Gate.parameters] using inside
      rw [equal]
      exact (layerBias_num_le k).trans
        ((Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    · rw [freeze_gate_ne C inv k same] at inside
      exact (bound.numeratorAbs a (C.mem_parameters g inside)).trans
        (Nat.pow_le_pow_right (by decide) (by omega))

theorem exists_freeze_sum_negation {V : Type} [Fintype V] {S : ℕ}
    (C : Circuit V s) (bound : DescriptionBound C S) (single : UsesOnlySumNegation C) (k : ℕ) :
    ∃ D : Circuit V s, D.notGates = ∅ ∧ DescriptionBound D (S+k+1) ∧
      ∀ w, (∑ v, w v) = (k : ℝ) → eval D w D.output = eval C w C.output := by
  obtain ⟨inv, unique, value⟩ := single
  refine ⟨freezeSumNegation C inv k, freezeSumNegation_notGates C inv k unique,
    freezeSumNegation_descriptionBound C inv k bound, ?_⟩
  intro w layer
  exact eval_freezeSumNegation C inv k value w layer C.output

end PEqualNP.ResolutionCover.ExplicitReal
