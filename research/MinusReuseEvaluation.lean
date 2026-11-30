import MinusProbeWitnesses

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open BalancedSlice (rankProbe)
open Polytope (selectedCoordinates weightedScore)
open scoped BigOperators Pointwise

variable {V : Type} {s : ℕ}

/-- The fewest uses of the negative leaf among the choices attaining the
gate's value. Addition counts both operand occurrences. -/
noncomputable def minimumMinusUse (C : Circuit V s) (w : V → ℝ) (g : Fin s) : ℕ :=
  match C.gates g with
  | .input _ | .scale _ _ _ => 0
  | .constant c => if c = -1 then 1 else 0
  | .add l r => minimumMinusUse C w (child g l) + minimumMinusUse C w (child g r)
  | .maximum l r =>
    if eval C w (child g l) < eval C w (child g r) then minimumMinusUse C w (child g r)
    else if eval C w (child g r) < eval C w (child g l) then minimumMinusUse C w (child g l)
    else min (minimumMinusUse C w (child g l)) (minimumMinusUse C w (child g r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

noncomputable def minusMonomialValue [Fintype V] (w : V → ℝ) (p : (V ⊕ Bool) →₀ ℕ) : ℝ :=
  (p (.inr true):ℝ) - (p minusCoordinate:ℝ) + weightedScore w (fun v => (p (.inl v):ℝ))

private theorem minusMonomialValue_add [Fintype V] (w : V → ℝ) (p q : (V ⊕ Bool) →₀ ℕ) :
    minusMonomialValue w (p+q) = minusMonomialValue w p + minusMonomialValue w q := by
  simp only [minusMonomialValue,Finsupp.add_apply,Nat.cast_add,weightedScore,mul_add,
    Finset.sum_add_distrib]
  ring

private theorem minusMonomialValue_input [Fintype V] (w : V → ℝ) (v : V) :
    minusMonomialValue w (Finsupp.single (.inl v) 1) = w v := by
  classical
  simp [minusMonomialValue,minusCoordinate,weightedScore,Finsupp.single_apply,mul_ite]

/-- The gatewise count is attained by an integral monomial and bounds from
below the count of every monomial attaining the same value. -/
theorem minimumMinusUse_spec [Fintype V] (C : Circuit V s) (shape : SharedMinusUnit C)
    (w : V → ℝ) (g : Fin s) :
    (∃ p : (V ⊕ Bool) →₀ ℕ, p ∈ (taggedMinusCircuit C).monomials g ∧
      minusMonomialValue w p = eval C w g ∧ p minusCoordinate = minimumMinusUse C w g) ∧
    (∀ p ∈ (taggedMinusCircuit C).monomials g, minusMonomialValue w p ≤ eval C w g ∧
      (minusMonomialValue w p = eval C w g → minimumMinusUse C w g ≤ p minusCoordinate)) := by
  classical
  cases kind : C.gates g with
  | input v =>
    have compiled : (taggedMinusCircuit C).gates g =
        .monomial (Finsupp.single (.inl v) 1) := by
      simp only [taggedMinusCircuit,kind]
      rfl
    rw [NewtonFlow.Circuit.monomials,compiled,eval,kind,minimumMinusUse,kind]
    simp [minusMonomialValue_input,minusCoordinate]
  | constant c =>
    have compiled : (taggedMinusCircuit C).gates g = .monomial
        (if c = 1 then Finsupp.single (.inr true) 1 else
          if c = -1 then Finsupp.single (.inr false) 1 else 0) := by
      simp only [taggedMinusCircuit,kind]
      rfl
    have values := shape.basis g
    rw [kind] at values
    change c = 0 ∨ c = 1 ∨ c = -1 at values
    rw [NewtonFlow.Circuit.monomials,compiled,eval,kind,minimumMinusUse,kind]
    rcases values with rfl | rfl | rfl <;>
      norm_num [minusMonomialValue,minusCoordinate,Finsupp.single_apply,weightedScore]
  | add l r =>
    have compiled : (taggedMinusCircuit C).gates g = .mul l r := by
      simp only [taggedMinusCircuit,kind]
      rfl
    obtain ⟨⟨a,ha,valueA,countA⟩,left⟩ := minimumMinusUse_spec C shape w (child g l)
    obtain ⟨⟨b,hb,valueB,countB⟩,right⟩ := minimumMinusUse_spec C shape w (child g r)
    rw [NewtonFlow.Circuit.monomials,compiled,eval,kind,minimumMinusUse,kind]
    dsimp only
    constructor
    · refine ⟨a+b,Set.mem_add.mpr ⟨a,ha,b,hb,rfl⟩,?_ ,?_⟩
      · rw [minusMonomialValue_add,valueA,valueB]
      · rw [Finsupp.add_apply,countA,countB]
    · intro p hp
      obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hp
      have boundA := (left a ha).1
      have boundB := (right b hb).1
      rw [minusMonomialValue_add]
      refine ⟨add_le_add boundA boundB,?_⟩
      intro same
      have atA : minusMonomialValue w a = eval C w (child g l) := by
        linarith only [boundA,boundB,same]
      have atB : minusMonomialValue w b = eval C w (child g r) := by
        linarith only [boundA,boundB,same]
      exact Nat.add_le_add ((left a ha).2 atA) ((right b hb).2 atB)
  | maximum l r =>
    have compiled : (taggedMinusCircuit C).gates g = .add l r := by
      simp only [taggedMinusCircuit,kind]
      rfl
    obtain ⟨⟨a,ha,valueA,countA⟩,left⟩ := minimumMinusUse_spec C shape w (child g l)
    obtain ⟨⟨b,hb,valueB,countB⟩,right⟩ := minimumMinusUse_spec C shape w (child g r)
    rw [NewtonFlow.Circuit.monomials,compiled,eval,kind,minimumMinusUse,kind]
    dsimp only
    rcases lt_trichotomy (eval C w (child g l)) (eval C w (child g r)) with first | tied | second
    · rw [ite_eq_left first,max_eq_right first.le]
      refine ⟨⟨b,Or.inr hb,valueB,countB⟩,?_⟩
      intro p hp
      rcases hp with hp | hp
      · have strict := (left p hp).1.trans_lt first
        exact ⟨strict.le,fun same => (strict.ne same).elim⟩
      · exact right p hp
    · rw [ite_eq_right (not_lt_of_ge tied.ge),ite_eq_right (not_lt_of_ge tied.le),max_eq_left tied.ge]
      constructor
      · rcases le_total (minimumMinusUse C w (child g l)) (minimumMinusUse C w (child g r)) with le | le
        · exact ⟨a,Or.inl ha,valueA,countA.trans (min_eq_left le).symm⟩
        · exact ⟨b,Or.inr hb,valueB.trans tied.symm,countB.trans (min_eq_right le).symm⟩
      · intro p hp
        rcases hp with hp | hp
        · exact ⟨(left p hp).1,fun same => (min_le_left _ _).trans ((left p hp).2 same)⟩
        · exact ⟨(right p hp).1.trans_eq tied.symm,fun same =>
            (min_le_right _ _).trans ((right p hp).2 (same.trans tied))⟩
    · rw [ite_eq_right (not_lt_of_ge second.le),ite_eq_left second,max_eq_left second.le]
      refine ⟨⟨a,Or.inl ha,valueA,countA⟩,?_⟩
      intro p hp
      rcases hp with hp | hp
      · exact left p hp
      · have strict := (right p hp).1.trans_lt second
        exact ⟨strict.le,fun same => (strict.ne same).elim⟩
  | scale c positive j =>
    have impossible := shape.basis g
    rw [kind] at impossible
    exact impossible.elim
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- The flow assumption can be tested on each individual cover probe using
the usual gate values and one extra integer per gate. -/
theorem minusProbeWitnesses_iff_minimumMinusUse {B : Finset Triple} (C : Circuit ↥B s)
    (shape : SharedMinusUnit C) (K : ℕ) :
    MinusProbeWitnesses C K ↔
      ∀ b : ↥B → Bool, Satisfies b (perfectCNF B) →
        minimumMinusUse C (rankProbe (selectedCoordinates b)) C.output ≤ K := by
  constructor
  · intro witnesses b fit
    let w := rankProbe (selectedCoordinates b)
    obtain ⟨z,valid,attains,load⟩ := witnesses b fit
    obtain ⟨p,member,count,value⟩ := exists_monomial_of_attaining_flow C shape w z valid attains load
    have lower := ((minimumMinusUse_spec C shape w C.output).2 p member).2 value
    exact lower.trans (by exact_mod_cast count)
  · intro counts b fit
    let w := rankProbe (selectedCoordinates b)
    obtain ⟨p,member,value,count⟩ := (minimumMinusUse_spec C shape w C.output).1
    obtain ⟨z,valid,exponent⟩ := NewtonFlow.flow_complete_at (taggedMinusCircuit C) C.output member
    refine ⟨z,(tagged_feasible_iff C shape C.output z).mp valid,?_ ,?_⟩
    · change affineEval w (flowPoint C z) = eval C w C.output
      rw [affineEval,tagged_bias C shape z]
      simp only [tagged_slope C z,exponent]
      exact value
    · rw [exponent]
      change (p minusCoordinate:ℝ) ≤ (K:ℝ)
      exact_mod_cast count.trans_le (counts b fit)

end PEqualNP.ResolutionCover.ScaledMaxPlus
