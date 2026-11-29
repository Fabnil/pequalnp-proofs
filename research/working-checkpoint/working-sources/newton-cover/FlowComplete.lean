import NewtonFlow

namespace PEqualNP.ResolutionCover.NewtonFlow

open scoped Pointwise BigOperators

variable {V : Type} {s : Nat}

private def event (root : Fin s) (a b : ℝ) : Flow s := fun p =>
  if p.1 = root then
    if p.2 = 0 then 1 else if p.2 = 1 then a else b
  else 0

@[simp] private theorem event_use (i g : Fin s) (a b : ℝ) :
    use (event i a b) g = impulse i g := by
  simp [use,event,impulse]

@[simp] private theorem event_leftUse (i g : Fin s) (a b : ℝ) :
    leftUse (event i a b) g = if g = i then a else 0 := by
  simp [leftUse,event]

@[simp] private theorem event_rightUse (i g : Fin s) (a b : ℝ) :
    rightUse (event i a b) g = if g = i then b else 0 := by
  simp [rightUse,event]

private theorem event_nonneg (i : Fin s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ p, 0 ≤ event i a b p := by
  rintro ⟨g,k⟩
  unfold event
  split_ifs <;> first | exact ha | exact hb | exact zero_le_one | exact le_rfl

private theorem event_local {C : Circuit V s} {i : Fin s} {a b : ℝ}
    (h : gateEquations C (event i a b) i) : ∀ g, gateEquations C (event i a b) g := by
  intro g
  by_cases atRoot : g = i
  · simpa only [atRoot] using h
  · unfold gateEquations
    cases C.gates g <;> simp [impulse,atRoot]

private theorem use_add (z w : Flow s) (g : Fin s) :
    use (z+w) g = use z g + use w g := rfl

private theorem gateEquations_add (C : Circuit V s) (z w : Flow s) (g : Fin s)
    (hz : gateEquations C z g) (hw : gateEquations C w g) : gateEquations C (z+w) g := by
  cases shape : C.gates g with
  | zero =>
    simp only [gateEquations,shape] at hz hw ⊢
    obtain ⟨a,b,c⟩ := hz
    obtain ⟨d,e,f⟩ := hw
    simp [use,leftUse,rightUse,Pi.add_apply] at a b c d e f ⊢
    simp [a,b,c,d,e,f]
  | monomial _ =>
    simp only [gateEquations,shape] at hz hw ⊢
    obtain ⟨a,b⟩ := hz
    obtain ⟨c,d⟩ := hw
    simp [leftUse,rightUse,Pi.add_apply] at a b c d ⊢
    simp [a,b,c,d]
  | add _ _ =>
    simp only [gateEquations,shape,use,leftUse,rightUse,Pi.add_apply] at hz hw ⊢
    linarith only [hz,hw]
  | mul _ _ =>
    simp only [gateEquations,shape,use,leftUse,rightUse,Pi.add_apply] at hz hw ⊢
    exact ⟨congrArg₂ (· + ·) hz.1 hw.1,congrArg₂ (· + ·) hz.2 hw.2⟩

private theorem event_incoming (C : Circuit V s) (i g : Fin s) (a b : ℝ) :
    incoming C (event i a b) g =
      (if C.leftChild i = some g then a else 0) + (if C.rightChild i = some g then b else 0) := by
  unfold incoming
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

private theorem event_point (C : Circuit V s) (i : Fin s) (a b : ℝ) :
    flowPoint C (event i a b) = C.leafExponent i := by
  unfold flowPoint
  simp only [event_use]
  rw [Finset.sum_eq_single i]
  · simp [impulse]
  · intro j _ ne
    simp [impulse,ne]
  · simp

/-- The outgoing event accounts for the child impulses. The incoming traffic from the
combined child flows is added separately. -/
private theorem attach_event (C : Circuit V s) (i : Fin s) {a b : ℝ} (z : Flow s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (gate : gateEquations C (event i a b) i)
    (nonnegative : ∀ p, 0 ≤ z p) (localEq : ∀ g, gateEquations C z g)
    (balance : ∀ g, use z g = incoming C (event i a b) g + incoming C z g) :
    Feasible C i (event i a b + z) := by
  refine ⟨fun p => add_nonneg (event_nonneg i ha hb p) (nonnegative p),
    fun g => gateEquations_add C _ _ g (event_local gate g) (localEq g),fun g => ?_⟩
  rw [use_add,event_use,balance g,incoming_add]

/-- Each monomial in the support is realized by a nonnegative feasible gate-use flow. -/
theorem flow_complete_at (C : Circuit V s) (g : Fin s) {p : V →₀ ℕ} (hp : p ∈ C.monomials g) :
    ∃ z : Flow s, Feasible C g z ∧ flowPoint C z = Circuit.exponent p := by
  cases shape : C.gates g with
  | zero =>
    rw [Circuit.monomials,shape] at hp
    exact hp.elim
  | monomial a =>
    rw [Circuit.monomials,shape] at hp
    have same : p = a := Set.mem_singleton_iff.mp hp
    subst p
    have gate : gateEquations C (event g 0 0) g := by simp [gateEquations,shape]
    refine ⟨event g 0 0,⟨event_nonneg g le_rfl le_rfl,event_local gate,fun i => ?_⟩,?_⟩
    · simp [event_incoming]
    · simp [event_point,Circuit.leafExponent,shape]
  | add l r =>
    rw [Circuit.monomials,shape] at hp
    rcases hp with left | right
    · obtain ⟨z,hz,point⟩ := flow_complete_at C (child g l) left
      refine ⟨event g 1 0+z,?_,?_⟩
      · refine attach_event C g z zero_le_one le_rfl ?_ hz.1 hz.2.1 ?_
        · simp [gateEquations,shape,impulse]
        · intro i
          rw [hz.2.2 i,event_incoming]
          simp [Circuit.leftChild,Circuit.rightChild,shape,impulse,eq_comm]
      · rw [flowPoint_add,event_point,Circuit.leafExponent,shape,zero_add,point]
    · obtain ⟨z,hz,point⟩ := flow_complete_at C (child g r) right
      refine ⟨event g 0 1+z,?_,?_⟩
      · refine attach_event C g z le_rfl zero_le_one ?_ hz.1 hz.2.1 ?_
        · simp [gateEquations,shape,impulse]
        · intro i
          rw [hz.2.2 i,event_incoming]
          simp [Circuit.leftChild,Circuit.rightChild,shape,impulse,eq_comm]
      · rw [flowPoint_add,event_point,Circuit.leafExponent,shape,zero_add,point]
  | mul l r =>
    rw [Circuit.monomials,shape] at hp
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hp
    obtain ⟨z,hz,pointZ⟩ := flow_complete_at C (child g l) ha
    obtain ⟨w,hw,pointW⟩ := flow_complete_at C (child g r) hb
    refine ⟨event g 1 1+(z+w),?_,?_⟩
    · refine attach_event C g (z+w) zero_le_one zero_le_one ?_
        (fun i => add_nonneg (hz.1 i) (hw.1 i))
        (fun i => gateEquations_add C z w i (hz.2.1 i) (hw.2.1 i)) ?_
      · simp [gateEquations,shape,impulse]
      · intro i
        rw [use_add,hz.2.2 i,hw.2.2 i,incoming_add,event_incoming]
        simp [Circuit.leftChild,Circuit.rightChild,shape,impulse,eq_comm]
        ring
    · simp only [flowPoint_add,event_point,Circuit.leafExponent,shape,zero_add,pointZ,pointW,exponent_add]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem flow_complete (C : Circuit V s) {p : V →₀ ℕ} (hp : p ∈ C.monomials C.output) :
    ∃ z : Flow s, Feasible C C.output z ∧ flowPoint C z = Circuit.exponent p :=
  flow_complete_at C C.output hp

end PEqualNP.ResolutionCover.NewtonFlow
