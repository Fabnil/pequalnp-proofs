import HornSelectorSaturation
import MonotoneThresholdComposition

namespace PEqualNP.ResolutionCover.SliceComparator.HornCut.GuardedClosure

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_1196.DervishBuild1196 (Build)
open PEqualNP.Outside.L_lib_1196.DervishBuild1196.Build (Read Ext)
open PEqualNP.ResolutionCover.MinPlus
open scoped BigOperators

variable {n : ℕ}

private abbrev Stock (n : ℕ) := Build (n+2)
private abbrev Value (n : ℕ) := (Fin n → Bool) → Bool

private theorem input_length (X : Fin n → Bool) : (input X).length = n+2 := by
  simp [input]

private theorem persist {s t : Stock n} {a : ℕ} {f : Value n}
    (extend : Ext s t) (read : Read input s a f) : Read input t a f :=
  Build.read_persist input_length extend read

private def foldValue (orGate : Bool) (tests : List (Value n)) (X : Fin n → Bool) : Bool :=
  if orGate then tests.any (fun f => f X) else tests.all (fun f => f X)

private theorem emit_fold (orGate : Bool) (s : Stock n) (tests : List (Value n))
    (reads : ∀ f ∈ tests, ∃ a, Read input s a f) :
    ∃ (t : Stock n) (a : ℕ), Ext s t ∧ t.cost ≤ s.cost+tests.length ∧ t.nots = s.nots ∧
      Read input t a (foldValue orGate tests) := by
  induction tests with
  | nil =>
    refine ⟨s,n+(!orGate).toNat,List.prefix_rfl,by simp,rfl,?_⟩
    have ready := shared_read_constant s (!orGate)
    exact ⟨ready.1, fun X => (ready.2 X).trans (by cases orGate <;> rfl)⟩
  | cons f fs ih =>
    obtain ⟨t,a,extend,cost,nots,read⟩ := ih (fun g member => reads g (List.mem_cons_of_mem _ member))
    obtain ⟨b,head⟩ := reads f List.mem_cons_self
    have lift := persist extend head
    cases orGate with
    | false =>
      obtain ⟨u,c,add,value,budget,count⟩ := Build.emitAnd input_length lift read
      refine ⟨u,c,extend.trans add,?_,count.trans nots,?_⟩
      · exact budget.trans (by simp only [List.length_cons]; omega)
      · refine ⟨value.1,fun X => (value.2 X).trans ?_⟩
        simp [foldValue]
    | true =>
      obtain ⟨u,c,add,value,budget,count⟩ := Build.emitOr input_length lift read
      refine ⟨u,c,extend.trans add,?_,count.trans nots,?_⟩
      · exact budget.trans (by simp only [List.length_cons]; omega)
      · refine ⟨value.1,fun X => (value.2 X).trans ?_⟩
        simp [foldValue]

private theorem emit_family {A : Type} (s : Stock n) (indices : List A)
    (values : A → Value n) (costs : A → ℕ)
    (build : ∀ (t : Stock n), Ext s t → ∀ a ∈ indices,
      ∃ u k, Ext t u ∧ u.cost ≤ t.cost+costs a ∧ u.nots = t.nots ∧ Read input u k (values a)) :
    ∃ t : Stock n, Ext s t ∧ t.cost ≤ s.cost+(indices.map costs).sum ∧ t.nots = s.nots ∧
      ∀ a ∈ indices, ∃ k, Read input t k (values a) := by
  induction indices generalizing s with
  | nil => exact ⟨s,List.prefix_rfl,by simp,rfl,by simp⟩
  | cons a rest ih =>
    obtain ⟨t,k,extend,cost,nots,read⟩ := build s List.prefix_rfl a List.mem_cons_self
    obtain ⟨u,add,budget,count,wires⟩ := ih t (fun v next b member =>
      build v (extend.trans next) b (List.mem_cons_of_mem _ member))
    refine ⟨u,extend.trans add,?_,count.trans nots,?_⟩
    · simp only [List.map_cons,List.sum_cons]
      omega
    · intro b used
      rcases List.mem_cons.mp used with rfl | later
      · exact ⟨k,persist add read⟩
      · exact wires b later

variable {V : Type}

private def literalCount (r : GuardedRule (Fin n) V) : ℕ :=
  r.guards.length + r.rule.body.length

private theorem emit_firing (r : GuardedRule (Fin n) V)
    (f : V → Value n) (s : Stock n) (ready : ∀ v, ∃ a, Read input s a (f v)) :
    ∃ (t : Stock n) (a : ℕ), Ext s t ∧ t.cost ≤ s.cost+literalCount r ∧ t.nots = s.nots ∧
      Read input t a (fun X => r.fires X (fun v => f v X)) := by
  let tests := (r.guards.map (fun j (X : Fin n → Bool) => X j)) ++ r.rule.body.map f
  obtain ⟨t,a,extend,cost,nots,read⟩ := emit_fold false s tests (by
    intro g used
    rcases List.mem_append.mp used with guard | body
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp guard
      exact ⟨j.val, shared_read_variable s j⟩
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp body
      exact ready v)
  refine ⟨t,a,extend,?_,nots,?_⟩
  · simpa [tests,literalCount] using cost
  · refine ⟨read.1,fun X => (read.2 X).trans ?_⟩
    simp [tests,foldValue,GuardedRule.fires,List.all_append,List.all_map,Function.comp_def]

private theorem emit_all_firings (rules : List (GuardedRule (Fin n) V))
    (f : V → Value n) (s : Stock n) (ready : ∀ v, ∃ a, Read input s a (f v)) :
    ∃ t : Stock n, Ext s t ∧ t.cost ≤ s.cost+(rules.map literalCount).sum ∧ t.nots = s.nots ∧
      ∀ r ∈ rules, ∃ a, Read input t a (fun X => r.fires X (fun v => f v X)) :=
  emit_family s rules (fun r X => r.fires X (fun v => f v X)) literalCount
    (fun t advance r _ => emit_firing r f t (fun v => by
      obtain ⟨a,read⟩ := ready v
      exact ⟨a,persist advance read⟩))

variable [DecidableEq V] [Fintype V]

/-- One round uses shared previous wires and one firing expression per rule. -/
def roundBudget (rules : List (GuardedRule (Fin n) V)) : ℕ :=
  (rules.map literalCount).sum + rules.length + Fintype.card V

private theorem head_count (rules : List (GuardedRule (Fin n) V)) :
    (∑ v : V, (atHead rules (some v)).length) ≤ rules.length := by
  classical
  induction rules with
  | nil => simp [atHead]
  | cons r rest ih =>
    have next (v : V) :
        (atHead (r::rest) (some v)).length =
          (atHead rest (some v)).length + (if r.rule.head = some v then 1 else 0) := by
      by_cases h : r.rule.head = some v
      · simp [atHead,h,Nat.add_comm]
      · simp [atHead,h]
    have one : (∑ v : V, (if r.rule.head = some v then 1 else 0)) ≤ 1 := by
      cases r.rule.head with
      | none => simp
      | some v => simp
    rw [Finset.sum_congr rfl (fun v _ => next v), Finset.sum_add_distrib]
    exact Nat.add_le_add ih one

private theorem emit_round (rules : List (GuardedRule (Fin n) V))
    (f : V → Value n) (s : Stock n) (ready : ∀ v, ∃ a, Read input s a (f v)) :
    ∃ t : Stock n, Ext s t ∧ t.cost ≤ s.cost+roundBudget rules ∧ t.nots = s.nots ∧
      ∀ v, ∃ a, Read input t a (fun X => step rules X (fun w => f w X) v) := by
  classical
  obtain ⟨t,extend,budget,count,firings⟩ := emit_all_firings rules f s ready
  let terms (v : V) : List (Value n) :=
    f v :: (atHead rules (some v)).map (fun r X => r.fires X (fun w => f w X))
  let vars : List V := (Finset.univ : Finset V).toList
  have costBounds :
      (vars.map (fun v => (terms v).length)).sum ≤ Fintype.card V + rules.length := by
    have readSum (s : Finset V) : (s.toList.map (fun v => (terms v).length)).sum =
        ∑ v ∈ s, (terms v).length := by
      change ((s.toList.map (fun v => (terms v).length) : List ℕ) : Multiset ℕ).sum = _
      rw [← Multiset.map_coe,Finset.coe_toList]
      rfl
    rw [readSum]
    simp only [terms,List.length_cons,List.length_map,Finset.sum_add_distrib]
    have units : (∑ _v : V, (1 : ℕ)) = Fintype.card V := by simp
    rw [units,Nat.add_comm]
    exact Nat.add_le_add_left (head_count rules) _
  obtain ⟨u,extra,cost,nots,read⟩ := emit_family t vars
    (fun v => foldValue true (terms v)) (fun v => (terms v).length) (fun t' after v _ =>
      emit_fold true t' (terms v) (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | other
        · obtain ⟨a,raw⟩ := ready v
          exact ⟨a,persist (extend.trans after) raw⟩
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp other
          obtain ⟨a,wire⟩ := firings r ((mem_atHead rules _ r).mp hr).1
          exact ⟨a,persist after wire⟩))
  refine ⟨u,extend.trans extra,?_,nots.trans count,?_⟩
  · unfold roundBudget
    omega
  · intro v
    obtain ⟨a,wire⟩ := read v (by simp [vars])
    refine ⟨a,wire.1,fun X => (wire.2 X).trans ?_⟩
    simp [foldValue,terms,step,feed,List.any_map,Function.comp_def]

private theorem emit_rounds (rules : List (GuardedRule (Fin n) V)) (k : ℕ) :
    ∃ t : Stock n, t.cost ≤ k*roundBudget rules ∧ t.nots = 0 ∧
      ∀ v, ∃ a, Read input t a (fun X => rounds rules X k v) := by
  induction k with
  | zero =>
    refine ⟨Build.empty _,by simp [Build.cost,Build.empty],rfl,fun v => ?_⟩
    exact ⟨n,shared_read_constant _ false⟩
  | succ k ih =>
    obtain ⟨s,budget,count,ready⟩ := ih
    obtain ⟨t,_,cap,nots,read⟩ := emit_round rules (fun v X => rounds rules X k v) s ready
    exact ⟨t,cap.trans (by rw [Nat.succ_mul]; omega),nots.trans count,read⟩

private theorem mono_stock (s : Stock n) (a : ℕ) (zero : s.nots = 0) :
    Monotone2 (⟨s.gates,a⟩ : Circuit) := by
  intro g used
  obtain ⟨kind,arity⟩ := s.fan g used
  refine ⟨?_,arity⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at kind ⊢
  rcases kind with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have noNot := List.length_eq_zero_iff.mp zero
    have impossible := List.filter_eq_nil_iff.mp noNot g used
    simp [h] at impossible

/-- The selected Horn rules have no model exactly when an ordinary monotone
circuit accepts the selector word. Previous saturation rounds are shared. -/
theorem monotone_decides_no_model (rules : List (GuardedRule (Fin n) V)) :
    MonotoneDecides ((Fintype.card V+1)*roundBudget rules) (fun X => ¬ HasModel rules X) := by
  let f (v : V) (X : Fin n → Bool) := rounds rules X (Fintype.card V) v
  obtain ⟨s,budget,count,ready⟩ := emit_rounds rules (Fintype.card V)
  obtain ⟨t,_,cap,nots,firings⟩ := emit_all_firings rules f s ready
  let tests := (atHead rules none).map (fun r X => r.fires X (fun v => f v X))
  obtain ⟨u,a,_,cost,zero,read⟩ := emit_fold true t tests (by
    intro g hg
    obtain ⟨r,member,rfl⟩ := List.mem_map.mp hg
    exact firings r ((mem_atHead rules _ r).mp member).1)
  refine ⟨⟨u.gates,a⟩,⟨u.fan,u.back,read.1,?_⟩,mono_stock u a ((zero.trans nots).trans count),?_⟩
  · have length : tests.length ≤ rules.length := by
      simpa [tests,atHead] using
        (List.length_filter_le (fun r : GuardedRule (Fin n) V => decide (r.rule.head = none)) rules)
    unfold roundBudget
    rw [Nat.succ_mul]
    exact cost.trans (by unfold roundBudget at budget; omega)
  · intro X
    change (u.circ.wires (input X)).getD a false = true ↔ _
    rw [read.2 X]
    simpa [foldValue,tests,contradiction,feed,f,List.any_map,Function.comp_def] using
      contradiction_iff rules X

end PEqualNP.ResolutionCover.SliceComparator.HornCut.GuardedClosure
