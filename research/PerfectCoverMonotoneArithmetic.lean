import PerfectCoverPolytopes

/-!
# Monotone arithmetic addition bounds for perfect 3DM

An affine formulation of a monotone circuit's Newton polytope uses two
inequalities per addition gate. Its equations conserve the number of uses
of each gate, counting repeated reads as distinct operand occurrences.

For an enumerator of perfect 3DM matchings the Newton polytope is the matching
polytope. The earlier correlation-polytope construction gives unconditional
bounds on the number of additions. The stable-set application transfers an
input inequality lower bound. Hertrich–Loho (arXiv:2411.03006) give a
related bound for monotone networks via the support function.
-/
namespace PEqualNP.ResolutionCover.NewtonFlow

open scoped Pointwise BigOperators

variable {V : Type} {s : Nat}

/-- A monotone gate at position j. Its operands, if any, are earlier positions. -/
inductive Gate (V : Type) (j : Nat)
  | zero
  | monomial (a : V →₀ ℕ)
  | add (l r : Fin j)
  | mul (l r : Fin j)

/-- A topologically ordered DAG with one designated output. -/
structure Circuit (V : Type) (s : Nat) where
  gates : (g : Fin s) → Gate V g.val
  output : Fin s

def child (g : Fin s) (i : Fin g.val) : Fin s :=
  ⟨i.val,i.isLt.trans g.isLt⟩

theorem child_lt (g : Fin s) (i : Fin g.val) : (child g i).val < g.val := i.isLt

namespace Circuit

noncomputable def monomials (C : Circuit V s) (g : Fin s) : Set (V →₀ ℕ) :=
  match C.gates g with
  | .zero => ∅
  | .monomial a => {a}
  | .add l r => C.monomials (child g l) ∪ C.monomials (child g r)
  | .mul l r => C.monomials (child g l) + C.monomials (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

def leftChild (C : Circuit V s) (g : Fin s) : Option (Fin s) :=
  match C.gates g with
  | .add l _ | .mul l _ => some (child g l)
  | _ => none

def rightChild (C : Circuit V s) (g : Fin s) : Option (Fin s) :=
  match C.gates g with
  | .add _ r | .mul _ r => some (child g r)
  | _ => none

noncomputable def exponent (a : V →₀ ℕ) : V → ℝ := fun i => a i

noncomputable def leafExponent (C : Circuit V s) (g : Fin s) : V → ℝ :=
  match C.gates g with
  | .monomial a => exponent a
  | _ => 0

noncomputable def newton (C : Circuit V s) (g : Fin s) : Set (V → ℝ) :=
  convexHull ℝ (exponent '' C.monomials g)

end Circuit

/-- Gate usages and the usages of the two outgoing operand occurrences. -/
abbrev Flow (s : Nat) := Fin s × Fin 3 → ℝ

def use (z : Flow s) (g : Fin s) : ℝ := z (g,0)
def leftUse (z : Flow s) (g : Fin s) : ℝ := z (g,1)
def rightUse (z : Flow s) (g : Fin s) : ℝ := z (g,2)

noncomputable def incoming (C : Circuit V s) (z : Flow s) (g : Fin s) : ℝ :=
  ∑ p : Fin s,
    ((if C.leftChild p = some g then leftUse z p else 0) +
    (if C.rightChild p = some g then rightUse z p else 0))

noncomputable def impulse (root g : Fin s) : ℝ := if g = root then 1 else 0

def gateEquations (C : Circuit V s) (z : Flow s) (g : Fin s) : Prop :=
  match C.gates g with
  | .zero => use z g = 0 ∧ leftUse z g = 0 ∧ rightUse z g = 0
  | .monomial _ => leftUse z g = 0 ∧ rightUse z g = 0
  | .add _ _ => leftUse z g + rightUse z g = use z g
  | .mul _ _ => leftUse z g = use z g ∧ rightUse z g = use z g

/-- Conservation counts both operand occurrences, including when they read the same gate. -/
def Feasible (C : Circuit V s) (root : Fin s) (z : Flow s) : Prop :=
  (∀ i, 0 ≤ z i) ∧
  (∀ g, gateEquations C z g) ∧
  ∀ g, use z g = impulse root g + incoming C z g

noncomputable def flowPoint (C : Circuit V s) (z : Flow s) : V → ℝ :=
  ∑ g : Fin s, use z g • C.leafExponent g

@[simp] theorem exponent_add (a b : V →₀ ℕ) :
    Circuit.exponent (a+b) = Circuit.exponent a+Circuit.exponent b := by
  funext i
  simp [Circuit.exponent]

theorem incoming_add (C : Circuit V s) (z w : Flow s) (g : Fin s) :
    incoming C (z+w) g = incoming C z g + incoming C w g := by
  unfold incoming
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hl : C.leftChild p = some g <;> by_cases hr : C.rightChild p = some g <;>
    simp [hl,hr,leftUse,rightUse]
  ring

theorem flowPoint_add (C : Circuit V s) (z w : Flow s) :
    flowPoint C (z+w) = flowPoint C z + flowPoint C w := by
  simp [flowPoint,use,add_smul,Finset.sum_add_distrib]

@[simp] theorem incoming_zero (C : Circuit V s) (g : Fin s) : incoming C 0 g = 0 := by
  simp [incoming,leftUse,rightUse]

@[simp] theorem flowPoint_zero (C : Circuit V s) : flowPoint C 0 = 0 := by
  simp [flowPoint,use]

end PEqualNP.ResolutionCover.NewtonFlow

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

namespace PEqualNP.ResolutionCover.NewtonFlow

open scoped Pointwise BigOperators

variable {V : Type} {s : Nat}

private noncomputable def edgeUse (C : Circuit V s) (z : Flow s) (p g : Fin s) : ℝ :=
  (if C.leftChild p = some g then leftUse z p else 0) +
  (if C.rightChild p = some g then rightUse z p else 0)

private theorem leftEdge_nonnegative (C : Circuit V s) {z : Flow s}
    (nonnegative : ∀ i, 0 ≤ z i) (p g : Fin s) :
    0 ≤ (if C.leftChild p = some g then leftUse z p else 0) := by
  split
  · exact nonnegative (p,1)
  · rfl

private theorem rightEdge_nonnegative (C : Circuit V s) {z : Flow s}
    (nonnegative : ∀ i, 0 ≤ z i) (p g : Fin s) :
    0 ≤ (if C.rightChild p = some g then rightUse z p else 0) := by
  split
  · exact nonnegative (p,2)
  · rfl

private theorem edgeUse_nonnegative (C : Circuit V s) {z : Flow s}
    (nonnegative : ∀ i, 0 ≤ z i) (p g : Fin s) : 0 ≤ edgeUse C z p g :=
  add_nonneg (leftEdge_nonnegative C nonnegative p g) (rightEdge_nonnegative C nonnegative p g)

private theorem impulse_nonnegative (root g : Fin s) : 0 ≤ impulse root g := by
  unfold impulse
  split <;> norm_num

private theorem edgeUse_le_use (C : Circuit V s) {root : Fin s} {z : Flow s}
    (valid : Feasible C root z) (p g : Fin s) : edgeUse C z p g ≤ use z g := by
  calc
    _ ≤ incoming C z g := Finset.single_le_sum
      (f := fun p => edgeUse C z p g) (fun q _ => edgeUse_nonnegative C valid.1 q g)
      (Finset.mem_univ p)
    _ ≤ _ := by
      rw [valid.2.2 g]
      exact le_add_of_nonneg_left (impulse_nonnegative root g)

private theorem left_le_use (C : Circuit V s) {root : Fin s} {z : Flow s}
    (valid : Feasible C root z) {p g : Fin s} (same : C.leftChild p = some g) :
    leftUse z p ≤ use z g := by
  apply le_trans _ (edgeUse_le_use C valid p g)
  rw [edgeUse,ite_eq_left same]
  exact le_add_of_nonneg_right (rightEdge_nonnegative C valid.1 p g)

private theorem right_le_use (C : Circuit V s) {root : Fin s} {z : Flow s}
    (valid : Feasible C root z) {p g : Fin s} (same : C.rightChild p = some g) :
    rightUse z p ≤ use z g := by
  apply le_trans _ (edgeUse_le_use C valid p g)
  rw [edgeUse,ite_eq_left same]
  exact le_add_of_nonneg_left (leftEdge_nonnegative C valid.1 p g)

private theorem root_use_pos (C : Circuit V s) {root : Fin s} {z : Flow s}
    (valid : Feasible C root z) : 0 < use z root := by
  rw [valid.2.2 root,impulse,ite_eq_left rfl]
  exact zero_lt_one.trans_le (le_add_of_nonneg_right
    (Finset.sum_nonneg fun p _ => edgeUse_nonnegative C valid.1 p root))

private noncomputable def average (C : Circuit V s) (z : Flow s) (g : Fin s) : V → ℝ :=
  match C.gates g with
  | .zero => 0
  | .monomial a => Circuit.exponent a
  | .add l r => (leftUse z g / use z g) • average C z (child g l) +
      (rightUse z g / use z g) • average C z (child g r)
  | .mul l r => average C z (child g l) + average C z (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem average_mem (C : Circuit V s) (root : Fin s) (z : Flow s)
    (valid : Feasible C root z) (g : Fin s) (positive : 0 < use z g) :
    average C z g ∈ C.newton g := by
  rw [average]
  cases step : C.gates g with
  | zero =>
    have eq : use z g = 0 ∧ leftUse z g = 0 ∧ rightUse z g = 0 := by
      simpa only [gateEquations,step] using valid.2.1 g
    exact (positive.ne' eq.1).elim
  | monomial a =>
    apply subset_convexHull ℝ _
    exact ⟨a,by simp [Circuit.monomials,step],rfl⟩
  | add l r =>
    have support : C.monomials g = C.monomials (child g l) ∪ C.monomials (child g r) := by
      rw [Circuit.monomials,step]
    have keepL : C.newton (child g l) ⊆ C.newton g := by
      apply convexHull_mono
      apply Set.image_mono
      rw [support]
      exact Set.subset_union_left
    have keepR : C.newton (child g r) ⊆ C.newton g := by
      apply convexHull_mono
      apply Set.image_mono
      rw [support]
      exact Set.subset_union_right
    have rates : leftUse z g + rightUse z g = use z g := by
      simpa only [gateEquations,step] using valid.2.1 g
    have leL : leftUse z g ≤ use z (child g l) :=
      left_le_use C valid (by simp [Circuit.leftChild,step])
    have leR : rightUse z g ≤ use z (child g r) :=
      right_le_use C valid (by simp [Circuit.rightChild,step])
    by_cases noL : leftUse z g = 0
    · have fullR : rightUse z g = use z g := by linarith
      have posR : 0 < use z (child g r) := by linarith
      have memR := average_mem C root z valid (child g r) posR
      simpa [noL,fullR,div_self positive.ne'] using keepR memR
    · by_cases noR : rightUse z g = 0
      · have fullL : leftUse z g = use z g := by linarith
        have posL : 0 < use z (child g l) := by linarith
        have memL := average_mem C root z valid (child g l) posL
        simpa [noR,fullL,div_self positive.ne'] using keepL memL
      · have nonnegL : 0 ≤ leftUse z g := valid.1 (g,1)
        have nonnegR : 0 ≤ rightUse z g := valid.1 (g,2)
        have posL := (lt_of_le_of_ne nonnegL (Ne.symm noL)).trans_le leL
        have posR := (lt_of_le_of_ne nonnegR (Ne.symm noR)).trans_le leR
        have memL := average_mem C root z valid (child g l) posL
        have memR := average_mem C root z valid (child g r) posR
        exact (convex_convexHull ℝ _) (keepL memL) (keepR memR)
          (div_nonneg nonnegL positive.le) (div_nonneg nonnegR positive.le) (by
            rw [← add_div,rates,div_self positive.ne'])
  | mul l r =>
    have support : C.monomials g = C.monomials (child g l) + C.monomials (child g r) := by
      rw [Circuit.monomials,step]
    have rates : leftUse z g = use z g ∧ rightUse z g = use z g := by
      simpa only [gateEquations,step] using valid.2.1 g
    have leL : leftUse z g ≤ use z (child g l) :=
      left_le_use C valid (by simp [Circuit.leftChild,step])
    have leR : rightUse z g ≤ use z (child g r) :=
      right_le_use C valid (by simp [Circuit.rightChild,step])
    have posL : 0 < use z (child g l) := positive.trans_le (rates.1 ▸ leL)
    have posR : 0 < use z (child g r) := positive.trans_le (rates.2 ▸ leR)
    have memL := average_mem C root z valid (child g l) posL
    have memR := average_mem C root z valid (child g r) posR
    let L := Circuit.exponent '' C.monomials (child g l)
    let R := Circuit.exponent '' C.monomials (child g r)
    have inside : L + R ⊆ Circuit.exponent '' C.monomials g := by
      rintro _ ⟨x,⟨a,ha,rfl⟩,y,⟨b,hb,rfl⟩,rfl⟩
      refine ⟨a+b,?_,exponent_add _ _⟩
      rw [support]
      exact Set.add_mem_add ha hb
    have sum_mem : average C z (child g l) + average C z (child g r) ∈ convexHull ℝ (L+R) := by
      rw [convexHull_add]
      exact Set.add_mem_add memL memR
    exact convexHull_mono inside sum_mem
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private noncomputable def branchPoint (C : Circuit V s) (z : Flow s) (x : Fin s → V → ℝ)
    (g : Fin s) : V → ℝ :=
  leftUse z g • (C.leftChild g).elim 0 x + rightUse z g • (C.rightChild g).elim 0 x

private theorem weighted_average (C : Circuit V s) (root : Fin s) (z : Flow s)
    (valid : Feasible C root z) (g : Fin s) :
    use z g • average C z g = use z g • C.leafExponent g + branchPoint C z (average C z) g := by
  rw [average]
  cases step : C.gates g with
  | zero => simp [Circuit.leafExponent,Circuit.leftChild,Circuit.rightChild,branchPoint,step]
  | monomial _ => simp [Circuit.leafExponent,Circuit.leftChild,Circuit.rightChild,branchPoint,step]
  | add l r =>
    have rates : leftUse z g + rightUse z g = use z g := by
      simpa only [gateEquations,step] using valid.2.1 g
    simp only [Circuit.leafExponent,Circuit.leftChild,Circuit.rightChild,branchPoint,step,
      smul_zero,zero_add,Option.elim]
    by_cases zero : use z g = 0
    · have nonnegL : 0 ≤ leftUse z g := valid.1 (g,1)
      have nonnegR : 0 ≤ rightUse z g := valid.1 (g,2)
      have noL : leftUse z g = 0 := by linarith
      have noR : rightUse z g = 0 := by linarith
      simp [zero,noL,noR]
    · have cancel (a : ℝ) : use z g * (a / use z g) = a := by
        rw [mul_comm,div_mul_cancel₀ _ zero]
      rw [smul_add,smul_smul,smul_smul,cancel,cancel]
  | mul l r =>
    have rates : leftUse z g = use z g ∧ rightUse z g = use z g := by
      simpa only [gateEquations,step] using valid.2.1 g
    simp [Circuit.leafExponent,Circuit.leftChild,Circuit.rightChild,branchPoint,step,
      rates.1,rates.2,smul_add]

private theorem use_option_sum (o : Option (Fin s)) (w : ℝ) (x : Fin s → V → ℝ) :
    (∑ g : Fin s, (if o = some g then w else 0) • x g) = w • o.elim 0 x := by
  cases o with
  | none => simp
  | some j =>
    rw [Finset.sum_eq_single j]
    · simp
    · intro g _ different
      simp [Ne.symm different]
    · simp

private theorem branch_sum (C : Circuit V s) (z : Flow s) (x : Fin s → V → ℝ) :
    (∑ g : Fin s, incoming C z g • x g) = ∑ p : Fin s, branchPoint C z x p := by
  simp only [incoming,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [add_smul,Finset.sum_add_distrib,use_option_sum,branchPoint]

private theorem impulse_sum (root : Fin s) (x : Fin s → V → ℝ) :
    (∑ g : Fin s, impulse root g • x g) = x root := by
  rw [Finset.sum_eq_single root]
  · simp [impulse]
  · intro g _ different
    simp [impulse,different]
  · simp

/-- The projected leaf vector of each feasible flow belongs to the root Newton polytope. -/
theorem flow_sound_at (C : Circuit V s) (root : Fin s) {z : Flow s}
    (valid : Feasible C root z) : flowPoint C z ∈ C.newton root := by
  let x := average C z
  have conserve : (∑ g : Fin s, use z g • x g) = x root + ∑ g : Fin s, branchPoint C z x g := by
    calc
      _ = ∑ g : Fin s, (impulse root g • x g + incoming C z g • x g) :=
        Finset.sum_congr rfl fun g _ => by rw [valid.2.2 g,add_smul]
      _ = _ := by rw [Finset.sum_add_distrib,impulse_sum,branch_sum]
  have totals : (∑ g : Fin s, use z g • x g) = flowPoint C z + ∑ g : Fin s, branchPoint C z x g := by
    calc
      _ = ∑ g : Fin s, (use z g • C.leafExponent g + branchPoint C z x g) :=
        Finset.sum_congr rfl fun g _ => weighted_average C root z valid g
      _ = _ := by rw [Finset.sum_add_distrib,flowPoint]
  have same : x root = flowPoint C z := add_right_cancel (conserve.symm.trans totals)
  rw [← same]
  exact average_mem C root z valid root (root_use_pos C valid)

end PEqualNP.ResolutionCover.NewtonFlow

namespace PEqualNP.ResolutionCover.NewtonFlow

open Polytope (LinearFormulation readCoordinates)
open scoped BigOperators

variable {V : Type} {s : Nat}

def isAddition (C : Circuit V s) (g : Fin s) : Bool :=
  match C.gates g with
  | .add _ _ => true
  | _ => false

def additions (C : Circuit V s) : Finset (Fin s) :=
  Finset.univ.filter (fun g => isAddition C g)

private theorem left_before (C : Circuit V s) (p g : Fin s)
    (h : C.leftChild p = some g) : g.val < p.val := by
  cases hg : C.gates p with
  | zero => simp [Circuit.leftChild,hg] at h
  | monomial _ => simp [Circuit.leftChild,hg] at h
  | add l _ =>
    have he : child p l = g := by simpa [Circuit.leftChild,hg] using h
    exact he ▸ child_lt p l
  | mul l _ =>
    have he : child p l = g := by simpa [Circuit.leftChild,hg] using h
    exact he ▸ child_lt p l

private theorem right_before (C : Circuit V s) (p g : Fin s)
    (h : C.rightChild p = some g) : g.val < p.val := by
  cases hg : C.gates p with
  | zero => simp [Circuit.rightChild,hg] at h
  | monomial _ => simp [Circuit.rightChild,hg] at h
  | add _ r =>
    have he : child p r = g := by simpa [Circuit.rightChild,hg] using h
    exact he ▸ child_lt p r
  | mul _ r =>
    have he : child p r = g := by simpa [Circuit.rightChild,hg] using h
    exact he ▸ child_lt p r

private theorem operand_nonnegative (C : Circuit V s) (z : Flow s)
    (plus : ∀ g ∈ additions C, 0 ≤ leftUse z g ∧ 0 ≤ rightUse z g)
    (localOK : ∀ g, gateEquations C z g) (g : Fin s) (gnn : 0 ≤ use z g) :
    0 ≤ leftUse z g ∧ 0 ≤ rightUse z g := by
  have e := localOK g
  cases hg : C.gates g with
  | zero =>
    have zeros : use z g = 0 ∧ leftUse z g = 0 ∧ rightUse z g = 0 := by
      simpa [gateEquations,hg] using e
    simp [zeros.2.1,zeros.2.2]
  | monomial _ =>
    have zeros : leftUse z g = 0 ∧ rightUse z g = 0 := by
      simpa [gateEquations,hg] using e
    simp [zeros.1,zeros.2]
  | add _ _ =>
    apply plus g
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simp [isAddition,hg]
  | mul _ _ =>
    have same : leftUse z g = use z g ∧ rightUse z g = use z g := by
      simpa [gateEquations,hg] using e
    exact ⟨same.1.symm ▸ gnn,same.2.symm ▸ gnn⟩

private theorem usage_nonnegative (C : Circuit V s) (root : Fin s) (z : Flow s)
    (plus : ∀ g ∈ additions C, 0 ≤ leftUse z g ∧ 0 ≤ rightUse z g)
    (localOK : ∀ g, gateEquations C z g)
    (mass : ∀ g, use z g = impulse root g + incoming C z g) (g : Fin s) :
    0 ≤ use z g := by
  rw [mass g]
  apply add_nonneg (by unfold impulse; split <;> norm_num)
  apply Finset.sum_nonneg
  intro p _
  apply add_nonneg
  · split
    · have earlier := left_before C p g (by assumption)
      exact (operand_nonnegative C z plus localOK p
        (usage_nonnegative C root z plus localOK mass p)).1
    · exact le_rfl
  · split
    · have earlier := right_before C p g (by assumption)
      exact (operand_nonnegative C z plus localOK p
        (usage_nonnegative C root z plus localOK mass p)).2
    · exact le_rfl
termination_by s-g.val
decreasing_by all_goals have _h := p.isLt; omega

private noncomputable def incomingLinear (C : Circuit V s) (g : Fin s) :
    Flow s →ₗ[ℝ] ℝ :=
  ∑ p : Fin s,
    ((if C.leftChild p = some g then (LinearMap.proj (p,1) : Flow s →ₗ[ℝ] ℝ) else 0) +
     (if C.rightChild p = some g then (LinearMap.proj (p,2) : Flow s →ₗ[ℝ] ℝ) else 0))

@[simp] private theorem incomingLinear_apply (C : Circuit V s) (g : Fin s) (z : Flow s) :
    incomingLinear C g z = incoming C z g := by
  classical
  simp only [incomingLinear,incoming,LinearMap.sum_apply,LinearMap.add_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp [leftUse,rightUse]

private def localLinear (C : Circuit V s) (g : Fin s) (j : Fin 3) :
    Flow s →ₗ[ℝ] ℝ :=
  let u : Flow s →ₗ[ℝ] ℝ := LinearMap.proj (g,0)
  let l : Flow s →ₗ[ℝ] ℝ := LinearMap.proj (g,1)
  let r : Flow s →ₗ[ℝ] ℝ := LinearMap.proj (g,2)
  match C.gates g with
  | .zero => if j = 0 then u else if j = 1 then l else r
  | .monomial _ => if j = 0 then l else if j = 1 then r else 0
  | .add _ _ => if j = 0 then l+r-u else 0
  | .mul _ _ => if j = 0 then l-u else if j = 1 then r-u else 0

private noncomputable def inequality (C : Circuit V s) (i : ↥(additions C) × Fin 2) :
    Flow s →ᵃ[ℝ] ℝ :=
  (-LinearMap.proj (i.1.val,i.2.succ) : Flow s →ₗ[ℝ] ℝ).toAffineMap

private noncomputable def equation (C : Circuit V s) (root : Fin s) (i : Fin s × Option (Fin 3)) :
    Flow s →ᵃ[ℝ] ℝ :=
  match i.2 with
  | none =>
    (LinearMap.proj (i.1,0)-incomingLinear C i.1).toAffineMap -
      AffineMap.const ℝ (Flow s) (impulse root i.1)
  | some j => (localLinear C i.1 j).toAffineMap

private noncomputable def projection (C : Circuit V s) : Flow s →ₗ[ℝ] (V → ℝ) :=
  ∑ g : Fin s, (LinearMap.proj (g,0)).smulRight (C.leafExponent g)

@[simp] private theorem projection_apply (C : Circuit V s) (z : Flow s) :
    projection C z = flowPoint C z := by
  simp [projection,flowPoint,use]

private theorem localLinear_iff (C : Circuit V s) (z : Flow s) (g : Fin s) :
    (∀ j, localLinear C g j z = 0) ↔ gateEquations C z g := by
  constructor
  · intro h
    have at0 := h 0
    have at1 := h 1
    have at2 := h 2
    cases hg : C.gates g <;> simp_all [localLinear,gateEquations,sub_eq_zero,use,leftUse,rightUse]
  · intro h j
    fin_cases j <;> cases hg : C.gates g <;>
      simp_all [localLinear,gateEquations,use,leftUse,rightUse]

private theorem affineFeasible_iff (C : Circuit V s) (root : Fin s) (z : Flow s) :
    ((∀ i, inequality C i z ≤ 0) ∧ ∀ j, equation C root j z = 0) ↔ Feasible C root z := by
  constructor
  · rintro ⟨ineq,eqs⟩
    have plus (g : Fin s) (hg : g ∈ additions C) :
        0 ≤ leftUse z g ∧ 0 ≤ rightUse z g := by
      refine ⟨?_,?_⟩
      · simpa [inequality,leftUse] using ineq (⟨g,hg⟩,0)
      · simpa [inequality,rightUse] using ineq (⟨g,hg⟩,1)
    have localOK (g : Fin s) : gateEquations C z g :=
      (localLinear_iff C z g).mp (fun j => eqs (g,some j))
    have mass (g : Fin s) : use z g = impulse root g + incoming C z g := by
      have hg := eqs (g,none)
      simp [equation] at hg
      unfold use
      linarith
    refine ⟨?_,localOK,mass⟩
    rintro ⟨g,k⟩
    have useOK := usage_nonnegative C root z plus localOK mass g
    have operands := operand_nonnegative C z plus localOK g useOK
    fin_cases k
    · exact useOK
    · exact operands.1
    · exact operands.2
  · rintro ⟨nonnegative,localOK,mass⟩
    constructor
    · rintro ⟨g,k⟩
      fin_cases k
      · simpa [inequality] using nonnegative (g.val,1)
      · simpa [inequality] using nonnegative (g.val,2)
    · rintro ⟨g,k⟩
      cases k with
      | none =>
        have same := mass g
        simp [equation]
        unfold use at same
        linarith
      | some j => exact (localLinear_iff C z g).mpr (localOK g) j

theorem feasible_convex (C : Circuit V s) (root : Fin s) : Convex ℝ {z | Feasible C root z} := by
  have definition : {z | Feasible C root z} =
      (⋂ i, (inequality C i) ⁻¹' Set.Iic 0) ∩ (⋂ j, (equation C root j) ⁻¹' ({0} : Set ℝ)) := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage,
      Set.mem_Iic,Set.mem_singleton_iff,affineFeasible_iff]
  rw [definition]
  exact (convex_iInter fun i => (convex_Iic _).affine_preimage _).inter
    (convex_iInter fun j => (convex_singleton _).affine_preimage _)

theorem flowImage_convex (C : Circuit V s) (root : Fin s) :
    Convex ℝ (flowPoint C '' {z | Feasible C root z}) := by
  have fn : ((projection C).toAffineMap : Flow s → V → ℝ) = flowPoint C :=
    funext (projection_apply C)
  rw [← fn]
  exact (feasible_convex C root).affine_image (projection C).toAffineMap

private noncomputable def reindexFormulation
    {I J W : Type} [Fintype I] [Fintype J] [Fintype W] {P : Set (V → ℝ)}
    (ineq : I → (W → ℝ) →ᵃ[ℝ] ℝ) (eqs : J → (W → ℝ) →ᵃ[ℝ] ℝ)
    (project : (W → ℝ) →ᵃ[ℝ] (V → ℝ))
    (same : project '' {z | (∀ i, ineq i z ≤ 0) ∧ ∀ j, eqs j z = 0} = P) :
    LinearFormulation P (Fintype.card I) := by
  let wires := Fintype.equivFin W
  let inequations := Fintype.equivFin I
  let equations := Fintype.equivFin J
  let read := (readCoordinates wires).toAffineMap
  let le := fun i => (ineq (inequations.symm i)).comp read
  let eq := fun j => (eqs (equations.symm j)).comp read
  have headers (x : Fin (Fintype.card W) → ℝ) :
      (∀ i, le i x ≤ 0) ∧ (∀ j, eq j x = 0) ↔
        (∀ i, ineq i (read x) ≤ 0) ∧ ∀ j, eqs j (read x) = 0 := by
    constructor
    · rintro ⟨le',eq'⟩
      exact ⟨fun i => by simpa [le] using le' (inequations i),
        fun j => by simpa [eq] using eq' (equations j)⟩
    · rintro ⟨le',eq'⟩
      exact ⟨fun i => le' (inequations.symm i),fun j => eq' (equations.symm j)⟩
  refine { dimension := Fintype.card W, equations := Fintype.card J,
           le := le, eq := eq, projection := project.comp read, projects := ?_ }
  rw [← same]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨read x,(headers x).mp hx,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    let x : Fin (Fintype.card W) → ℝ := fun w => z (wires.symm w)
    have decoded : read x = z := by
      funext w
      change z (wires.symm (wires w)) = z w
      rw [Equiv.symm_apply_apply]
    refine ⟨x,(headers x).mpr (by simpa only [decoded,Set.mem_ofPred_eq] using hz),?_⟩
    change project (read x) = project z
    rw [decoded]

theorem formulation_of_flowImage (C : Circuit V s) (root : Fin s) {P : Set (V → ℝ)}
    (same : flowPoint C '' {z | Feasible C root z} = P) :
    Nonempty (LinearFormulation P (2*(additions C).card)) := by
  have exactImage :
      (projection C).toAffineMap '' {z | (∀ i, inequality C i z ≤ 0) ∧ ∀ j, equation C root j z = 0} = P := by
    rw [show ((projection C).toAffineMap : Flow s → V → ℝ) = flowPoint C
          from funext (projection_apply C)]
    simpa only [affineFeasible_iff] using same
  have result := reindexFormulation (inequality C) (equation C root) (projection C).toAffineMap exactImage
  simpa [Fintype.card_prod,Fintype.card_coe,Nat.mul_comm] using Nonempty.intro result

end PEqualNP.ResolutionCover.NewtonFlow

namespace PEqualNP.ResolutionCover.NewtonFlow

open MvPolynomial
open scoped Pointwise BigOperators

variable {V : Type} {s : Nat}

private def CoeffNonnegative (p : MvPolynomial V ℝ) : Prop :=
  ∀ a, 0 ≤ p.coeff a

private theorem coeff_nonnegative_add {p q : MvPolynomial V ℝ}
    (hp : CoeffNonnegative p) (hq : CoeffNonnegative q) : CoeffNonnegative (p + q) := by
  intro a
  simpa using add_nonneg (hp a) (hq a)

private theorem coeff_nonnegative_mul {p q : MvPolynomial V ℝ}
    (hp : CoeffNonnegative p) (hq : CoeffNonnegative q) : CoeffNonnegative (p * q) := by
  classical
  intro a
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hp e.1) (hq e.2)

private theorem support_add_of_nonnegative {p q : MvPolynomial V ℝ}
    (hp : CoeffNonnegative p) (hq : CoeffNonnegative q) :
    (↑(p + q).support : Set (V →₀ ℕ)) = (↑p.support : Set (V →₀ ℕ)) ∪ ↑q.support := by
  ext a
  simp only [Finset.mem_coe,Set.mem_union,MvPolynomial.mem_support_iff]
  rw [show (p + q).coeff a = p.coeff a + q.coeff a from by simp]
  constructor
  · intro nonzero
    by_cases left : p.coeff a = 0
    · exact Or.inr (fun right => nonzero (by simp [left,right]))
    · exact Or.inl left
  · rintro (left | right)
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hp a) left.symm) (hq a))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (hp a) (lt_of_le_of_ne (hq a) right.symm))

private theorem support_mul_of_nonnegative {p q : MvPolynomial V ℝ}
    (hp : CoeffNonnegative p) (hq : CoeffNonnegative q) :
    (↑(p * q).support : Set (V →₀ ℕ)) = (↑p.support : Set (V →₀ ℕ)) + ↑q.support := by
  classical
  ext a
  constructor
  · intro ha
    have inSum : a ∈ p.support + q.support := MvPolynomial.support_mul p q ha
    obtain ⟨l,hl,r,hr,eq⟩ := Finset.mem_add.mp inSum
    exact Set.mem_add.mpr ⟨l,hl,r,hr,eq⟩
  · intro ha
    obtain ⟨l,hl,r,hr,rfl⟩ := Set.mem_add.mp ha
    apply MvPolynomial.mem_support_iff.mpr
    rw [MvPolynomial.coeff_mul]
    refine ne_of_gt (Finset.sum_pos' (fun e _ => mul_nonneg (hp e.1) (hq e.2))
      ⟨(l,r),Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl,?_⟩)
    exact mul_pos
      (lt_of_le_of_ne (hp l) (MvPolynomial.mem_support_iff.mp hl).symm)
      (lt_of_le_of_ne (hq r) (MvPolynomial.mem_support_iff.mp hr).symm)

namespace Circuit

/-- Evaluate the real polynomial at a gate. The external coefficients matter only at monomial
leaves and the dedicated zero leaves contribute no exponent. -/
noncomputable def evaluate (C : Circuit V s) (coefficient : Fin s → ℝ) (g : Fin s) :
    MvPolynomial V ℝ :=
  match C.gates g with
  | .zero => 0
  | .monomial a => MvPolynomial.monomial a (coefficient g)
  | .add l r => C.evaluate coefficient (child g l) + C.evaluate coefficient (child g r)
  | .mul l r => C.evaluate coefficient (child g l) * C.evaluate coefficient (child g r)
termination_by g.val
decreasing_by all_goals exact child_lt _ _

def LeafPositive (C : Circuit V s) (coefficient : Fin s → ℝ) : Prop :=
  ∀ g a, C.gates g = .monomial a → 0 < coefficient g

private theorem evaluate_spec (C : Circuit V s) (coefficient : Fin s → ℝ)
    (positive : C.LeafPositive coefficient) (g : Fin s) :
    CoeffNonnegative (C.evaluate coefficient g) ∧
      (↑(C.evaluate coefficient g).support : Set (V →₀ ℕ)) = C.monomials g := by
  classical
  cases kind : C.gates g with
  | zero =>
    rw [evaluate,monomials,kind]
    simp [CoeffNonnegative]
  | monomial a =>
    rw [evaluate,monomials,kind]
    have pos := positive g a kind
    refine ⟨?_,?_⟩
    · intro b
      rw [MvPolynomial.coeff_monomial]
      split
      · exact pos.le
      · exact le_rfl
    · rw [MvPolynomial.support_monomial,ite_eq_right pos.ne']
      exact Finset.coe_singleton _
  | add l r =>
    rw [evaluate,monomials,kind]
    have left := evaluate_spec C coefficient positive (child g l)
    have right := evaluate_spec C coefficient positive (child g r)
    refine ⟨coeff_nonnegative_add left.1 right.1,?_⟩
    rw [support_add_of_nonnegative left.1 right.1,left.2,right.2]
  | mul l r =>
    rw [evaluate,monomials,kind]
    have left := evaluate_spec C coefficient positive (child g l)
    have right := evaluate_spec C coefficient positive (child g r)
    refine ⟨coeff_nonnegative_mul left.1 right.1,?_⟩
    rw [support_mul_of_nonnegative left.1 right.1,left.2,right.2]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem evaluate_nonnegative (C : Circuit V s) (coefficient : Fin s → ℝ)
    (positive : C.LeafPositive coefficient) (g : Fin s) (a : V →₀ ℕ) :
    0 ≤ (C.evaluate coefficient g).coeff a :=
  (evaluate_spec C coefficient positive g).1 a

theorem support_evaluate (C : Circuit V s) (coefficient : Fin s → ℝ)
    (positive : C.LeafPositive coefficient) (g : Fin s) :
    (↑(C.evaluate coefficient g).support : Set (V →₀ ℕ)) = C.monomials g :=
  (evaluate_spec C coefficient positive g).2

theorem newton_eq_convexHull_support (C : Circuit V s) (coefficient : Fin s → ℝ)
    (positive : C.LeafPositive coefficient) (g : Fin s) :
    C.newton g = convexHull ℝ (exponent '' (↑(C.evaluate coefficient g).support :
      Set (V →₀ ℕ))) := by
  rw [support_evaluate C coefficient positive g]
  rfl

end Circuit

end PEqualNP.ResolutionCover.NewtonFlow

namespace PEqualNP.ResolutionCover.NewtonFlow

open PEqualNP.ProofComplexity
open PerfectCover (Triple perfectCNF)
open scoped BigOperators

/-- The zero-one exponent indexed by the selected coordinates. -/
noncomputable def bitExponent {I : Type} [Finite I] (b : I → Bool) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if b i then 1 else 0)

@[simp] theorem bitExponent_apply {I : Type} [Finite I] (b : I → Bool) (i : I) :
    bitExponent b i = if b i then 1 else 0 := rfl

theorem bitExponent_injective {I : Type} [Finite I] :
    Function.Injective (bitExponent : (I → Bool) → I →₀ ℕ) := by
  intro b c same
  funext i
  have equal := congrArg (fun f : I →₀ ℕ => f i) same
  simp only [bitExponent_apply] at equal
  cases hb : b i <;> cases hc : c i <;> simp_all

@[simp] theorem exponent_bitExponent {I : Type} [Finite I] (b : I → Bool) :
    Circuit.exponent (bitExponent b) = Polytope.point b := by
  funext i
  cases h : b i <;> simp [Circuit.exponent,Polytope.point,h]

/-- The real polynomial with one monomial for each perfect matching on the board. -/
noncomputable def matchingPolynomial (B : Finset Triple) : MvPolynomial ↥B ℝ := by
  classical
  exact ∑ b ∈ Finset.univ.filter (fun b : ↥B → Bool => Satisfies b (perfectCNF B)),
    MvPolynomial.monomial (bitExponent b) 1

theorem mem_matchingPolynomial_support (B : Finset Triple) (p : ↥B →₀ ℕ) :
    p ∈ (matchingPolynomial B).support ↔ ∃ b, Satisfies b (perfectCNF B) ∧ bitExponent b = p := by
  classical
  rw [MvPolynomial.mem_support_iff,matchingPolynomial,MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  constructor
  · intro nonzero
    by_contra absent
    apply nonzero
    refine Finset.sum_eq_zero fun b hb => ?_
    have valid := (Finset.mem_filter.mp hb).2
    have neq : bitExponent b ≠ p := fun h => absent ⟨b,valid,h⟩
    simp [neq]
  · rintro ⟨b,valid,same⟩
    apply ne_of_gt
    refine Finset.sum_pos' (fun a _ => ?_) ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid⟩,?_⟩
    · split_ifs <;> norm_num
    · simp [same]

theorem bitExponent_mem_matchingPolynomial_support (B : Finset Triple) (b : ↥B → Bool) :
    bitExponent b ∈ (matchingPolynomial B).support ↔ Satisfies b (perfectCNF B) := by
  rw [mem_matchingPolynomial_support]
  constructor
  · rintro ⟨c,valid,same⟩
    exact bitExponent_injective same ▸ valid
  · exact fun valid => ⟨b,valid,rfl⟩

/-- The Newton polytope of the matching polynomial is the perfect-matching polytope. -/
theorem matchingPolynomial_newton (B : Finset Triple) :
    convexHull ℝ (Circuit.exponent '' (↑(matchingPolynomial B).support : Set (↥B →₀ ℕ))) =
      Polytope.matchingPolytope B := by
  unfold Polytope.matchingPolytope Polytope.satPolytope Polytope.satPoints
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨b,valid,rfl⟩ := (mem_matchingPolynomial_support B p).mp hp
    exact ⟨b,valid,(exponent_bitExponent b).symm⟩
  · rintro ⟨b,valid,rfl⟩
    exact ⟨bitExponent b,(bitExponent_mem_matchingPolynomial_support B b).mpr valid,
      exponent_bitExponent b⟩

end PEqualNP.ResolutionCover.NewtonFlow

namespace PEqualNP.ResolutionCover.NewtonFlow

open Polytope (LinearFormulation matchingPolytope)
open PerfectCover (Triple)
open PEqualNP.Outside.L_meta_61145 (NoShort)

variable {V : Type} {s : Nat}

/-- The image of the gate-use flow polyhedron is exactly the Newton polytope. -/
theorem flowImage_eq_newton (C : Circuit V s) (root : Fin s) :
    flowPoint C '' {z | Feasible C root z} = C.newton root := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,valid,rfl⟩
    exact flow_sound_at C root valid
  · apply convexHull_min ?_ (flowImage_convex C root)
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨z,valid,point⟩ := flow_complete_at C root hp
    exact ⟨z,valid,point⟩

/-- Only additions require inequalities in the extended formulation, two at each gate. -/
theorem newton_formulation (C : Circuit V s) (g : Fin s) :
    Nonempty (LinearFormulation (C.newton g) (2*(additions C).card)) :=
  formulation_of_flowImage C g (flowImage_eq_newton C g)

/-- The Newton polytope of a real monotone arithmetic output has the same formulation. -/
theorem real_arithmetic_newton_formulation (C : Circuit V s) (coefficient : Fin s → ℝ)
    (positive : C.LeafPositive coefficient) :
    Nonempty (LinearFormulation
      (convexHull ℝ (Circuit.exponent ''
        (↑(C.evaluate coefficient C.output).support : Set (V →₀ ℕ))))
      (2*(additions C).card)) := by
  rw [← C.newton_eq_convexHull_support coefficient positive C.output]
  exact newton_formulation C C.output

theorem matchingPolynomial_formulation (B : Finset Triple) (C : Circuit ↥B s)
    (coefficient : Fin s → ℝ) (positive : C.LeafPositive coefficient)
    (computes : C.evaluate coefficient C.output = matchingPolynomial B) :
    Nonempty (LinearFormulation (matchingPolytope B) (2*(additions C).card)) := by
  have same := real_arithmetic_newton_formulation C coefficient positive
  rw [computes,matchingPolynomial_newton] at same
  exact same

/-- High-girth perfect 3DM enumerators require exponentially many monotone additions
in the correlation input parameter. -/
theorem matching_polynomial_addition_bound (n h : Nat) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : Nat),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      ∀ s (C : Circuit ↥B s) (coefficient : Fin s → ℝ),
        C.LeafPositive coefficient →
        C.evaluate coefficient C.output = matchingPolynomial B →
        (3/2 : ℝ)^n ≤ 2*((additions C).card : ℝ)+1 := by
  obtain ⟨B,k,lower,upper,girth,kpos,parts,degree,hard⟩ :=
    Polytope.correlation_matching_extension_bound n h nPos hTwo
  refine ⟨B,k,lower,upper,girth,kpos,parts,degree,?_⟩
  intro s C coefficient positive computes
  obtain ⟨E⟩ := matchingPolynomial_formulation B C coefficient positive computes
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hard (2*(additions C).card) E

/-- Under logarithmic incidence girth, the addition bound holds with n=2^h. -/
theorem matching_polynomial_addition_growing_girth (h : Nat) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : Nat),
      (2^h)^2 ≤ B.card ∧ B.card ≤ 3234*(2^h)^3 ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      ∀ s (C : Circuit ↥B s) (coefficient : Fin s → ℝ),
        C.LeafPositive coefficient →
        C.evaluate coefficient C.output = matchingPolynomial B →
        (3/2 : ℝ)^(2^h) ≤ 2*((additions C).card : ℝ)+1 := by
  obtain ⟨B,k,lower,upper,girth,kpos,parts,degree,hard⟩ :=
    Polytope.correlation_matching_growing_girth h hTwo
  refine ⟨B,k,lower,upper,girth,kpos,parts,degree,?_⟩
  intro s C coefficient positive computes
  obtain ⟨E⟩ := matchingPolynomial_formulation B C coefficient positive computes
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hard (2*(additions C).card) E

/-- The stronger stable-set inequality bound also transfers to addition gates. -/
theorem stableSet_matching_polynomial_addition_bound {n : Nat} (G : SimpleGraph (Fin n))
    (nTwo : 2 ≤ n) (d h : Nat) (hTwo : 2 ≤ h)
    (degree : ∀ u, (G.neighborSet u).ncard ≤ d) (c : ℝ) (cpos : 0 < c)
    (hard : ∀ r : Nat, LinearFormulation (Polytope.stableSetPolytope G) r →
      Real.exp (c*(n : ℝ)/Real.log n) ≤ (r : ℝ)) :
    ∃ (B : Finset Triple) (k : Nat),
      n ≤ B.card ∧ B.card ≤ 294*(1+2*d)*2^h*n ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      ∀ s (C : Circuit ↥B s) (coefficient : Fin s → ℝ),
        C.LeafPositive coefficient →
        C.evaluate coefficient C.output = matchingPolynomial B →
        Real.exp (c*(B.card : ℝ)/(294*(1+2*(d : ℝ))*(2 : ℝ)^h*Real.log B.card)) ≤
          2*((additions C).card : ℝ) := by
  obtain ⟨B,k,lower,upper,girth,kpos,parts,degreeB,hardB⟩ :=
    Polytope.stableSet_matching_extension_bound G nTwo d h hTwo degree c cpos hard
  refine ⟨B,k,lower,upper,girth,kpos,parts,degreeB,?_⟩
  intro s C coefficient positive computes
  obtain ⟨E⟩ := matchingPolynomial_formulation B C coefficient positive computes
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hardB (2*(additions C).card) E

end PEqualNP.ResolutionCover.NewtonFlow
