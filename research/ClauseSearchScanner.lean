namespace ClauseSearchScanner

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover ClauseSearchProgram

def Shape (g : Gate) : Prop :=
  ((g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2) ∨ g.op = .mod 2 ∨
  (g.op = .not ∧ g.inputs.length = 1)

def Legal (n : ℕ) (gs : List Gate) : Prop := ReadsBack n ⟨gs, 0⟩ ∧ ∀ g ∈ gs, Shape g

def nonlinear (g : Gate) : Bool :=
  match g.op with
  | .and => true
  | .or => true
  | _ => false

def cost (gs : List Gate) : ℕ := gs.countP nonlinear

theorem emptyLegal (n : ℕ) : Legal n [] := by
  constructor <;> simp [ReadsBack]

theorem legalSnoc {n : ℕ} {gs : List Gate} {g : Gate} (ok : Legal n gs)
    (reads : ∀ i ∈ g.inputs, i < n+gs.length) (shape : Shape g) : Legal n (gs ++ [g]) := by
  refine ⟨readsBack_append ok.1 ?_, ?_⟩
  · intro j hj i hi
    have zero : j = 0 := by simp at hj; omega
    subst j
    exact (reads i (by simpa using hi)).trans_le (Nat.le_add_right _ _)
  · intro g' mem
    rcases List.mem_append.mp mem with old | new
    · exact ok.2 _ old
    · have eq : g' = g := List.mem_singleton.mp new
      rwa [eq]

theorem prefixValue {gs hs : List Gate} (extend : gs <+: hs)
    (inputs : List Bool) {i : ℕ} (before : i < inputs.length + gs.length) :
    (wiresOf hs inputs).getD i false = (wiresOf gs inputs).getD i false := by
  obtain ⟨tail, rfl⟩ := extend
  exact wiresOf_append_getD_lt _ _ _ before

private def literalFalseGate {n : ℕ} (lit : Fin n × Bool) : Gate :=
  ⟨.mod 2, lit.1.val :: (if lit.2 then [] else [1])⟩

private theorem literalFalseValue {n : ℕ} (lit : Fin n × Bool) (w : List Bool)
    (one : w.getD 1 false = true) :
    gateValue w (literalFalseGate lit) = !(w.getD lit.1.val false == lit.2) := by
  rcases lit with ⟨i, sign⟩
  cases sign with
  | false =>
    change decide (([w.getD i.val false, w.getD 1 false]).count true % 2 = 0) = !(w.getD i.val false == false)
    rw [one]
    cases w.getD i.val false <;> decide
  | true =>
    change decide (([w.getD i.val false]).count true % 2 = 0) = !(w.getD i.val false == true)
    cases w.getD i.val false <;> decide

def testLiterals {n : ℕ} (lits : List (Fin n × Bool)) (inputs : List Bool) : Bool :=
  lits.all (fun l => !(inputs.getD l.1.val false == l.2))

def conjoin (n : ℕ) : List (Fin n × Bool) → List Gate → ℕ → List Gate × ℕ
  | [], gs, a => (gs, a)
  | l :: ls, gs, a =>
    let k := n + gs.length
    let gates := (gs ++ [literalFalseGate l]) ++ [⟨.and, [a, k]⟩]
    conjoin n ls gates (k+1)

/-- Conjoin comparisons with a literal list, using one AND per literal.
The incoming accumulator and all earlier wires are preserved. -/
theorem conjoinCorrect {n : ℕ} (space : 2 ≤ n) (lits : List (Fin n × Bool))
    (gs : List Gate) (a : ℕ) (ok : Legal n gs) (earlier : a < n+gs.length) :
    let run := conjoin n lits gs a
    gs <+: run.1 ∧ Legal n run.1 ∧ run.2 < n+run.1.length ∧
      cost run.1 = cost gs + lits.length ∧
      ∀ (inputs : List Bool), inputs.length = n → inputs.getD 1 false = true →
        (wiresOf run.1 inputs).getD run.2 false =
          ((wiresOf gs inputs).getD a false && testLiterals lits inputs) := by
  induction lits generalizing gs a with
  | nil => simp [conjoin, ok, earlier, testLiterals]
  | cons l ls ih =>
    let k := n+gs.length
    let gate := literalFalseGate l
    let middle := gs ++ [gate]
    let out := middle ++ [⟨.and,[a,k]⟩]
    have middleLen : n+middle.length = k+1 := by simp [middle, k, Nat.add_assoc]
    have outLen : n+out.length = k+2 := by simp [out, middle, k, Nat.add_assoc]
    have canGate : ∀ i ∈ gate.inputs, i < n+gs.length := by
      intro i mem
      change i ∈ l.1.val :: (if l.2 then [] else [1]) at mem
      rcases List.mem_cons.mp mem with h | h
      · rw [h]
        exact l.1.isLt.trans_le (Nat.le_add_right _ _)
      · split_ifs at h <;> simp_all <;> omega
    have midOk : Legal n middle := legalSnoc ok canGate (Or.inr (Or.inl rfl))
    have andReads : ∀ i ∈ ([a,k] : List ℕ), i < n+middle.length := by
      intro i mem
      rw [List.mem_cons, List.mem_singleton] at mem
      rw [middleLen]
      rcases mem with rfl | rfl <;> omega
    have outOk : Legal n out := legalSnoc midOk andReads (Or.inl ⟨Or.inl rfl, rfl⟩)
    have outEarlier : k+1 < n+out.length := by omega
    have outPref : gs <+: out := (List.prefix_append gs [gate]).trans (List.prefix_append middle _)
    obtain ⟨extend, nextOk, field, budget, output⟩ := ih out (k+1) outOk outEarlier
    refine ⟨outPref.trans extend, nextOk, field, ?_, ?_⟩
    · change cost (conjoin n ls out (k+1)).1 = _
      rw [budget]
      simp [cost, out, middle, gate, literalFalseGate, nonlinear]
      omega
    · intro inputs len one
      have atOld : (wiresOf middle inputs).getD a false = (wiresOf gs inputs).getD a false :=
        wiresOf_append_getD_lt gs [gate] inputs (by omega)
      have atOne : (wiresOf gs inputs).getD 1 false = true :=
        (wiresOf_getD_lt gs inputs (by omega)).trans one
      have atVar : (wiresOf gs inputs).getD l.1.val false = inputs.getD l.1.val false :=
        wiresOf_getD_lt gs inputs (by rw [len]; exact l.1.isLt)
      have atK : (wiresOf middle inputs).getD k false = !(inputs.getD l.1.val false == l.2) := by
        rw [wiresOf_snoc_last_eq gs gate inputs len]
        change gateValue (wiresOf gs inputs) (literalFalseGate l) = _
        rw [literalFalseValue _ _ atOne, atVar]
      have atNew : (wiresOf out inputs).getD (k+1) false =
          ((wiresOf gs inputs).getD a false && !(inputs.getD l.1.val false == l.2)) := by
        rw [← middleLen, wiresOf_snoc_last_eq middle _ inputs len]
        simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, id_eq, List.all_nil,
          Bool.and_true, atOld, atK]
      change (wiresOf (conjoin n ls out (k+1)).1 inputs).getD (conjoin n ls out (k+1)).2 false = _
      rw [output inputs len one, atNew]
      simp [testLiterals, Bool.and_assoc]

private theorem gateValueAnd (w : List Bool) (a b : ℕ) :
    gateValue w ⟨.and, [a,b]⟩ = (w.getD a false && w.getD b false) := by
  simp only [gateValue, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    id_eq, Bool.and_true]

private theorem gateValueNot (w : List Bool) (a : ℕ) :
    gateValue w ⟨.not, [a]⟩ = !w.getD a false := rfl

def decision (n : ℕ) (lits : List (Fin n × Bool)) (gs : List Gate) (active : ℕ) : List Gate × ℕ × ℕ :=
  let tested := conjoin n lits gs 1
  let k := n+tested.1.length
  let selected := tested.1 ++ [⟨.and, [active, tested.2]⟩]
  let negate := selected ++ [⟨.not, [tested.2]⟩]
  let next := negate ++ [⟨.and, [active, k+1]⟩]
  (next, k+2, k)

private theorem decisionCorrect {n : ℕ} (space : 2 ≤ n) (lits : List (Fin n × Bool))
    (gs : List Gate) (active : ℕ) (ok : Legal n gs) (earlier : active < n+gs.length) :
    let run := decision n lits gs active
    gs <+: run.1 ∧ Legal n run.1 ∧ run.2.1 < n+run.1.length ∧ run.2.2 < n+run.1.length ∧
      cost run.1 = cost gs + (lits.length+2) ∧
      ∀ (inputs : List Bool), inputs.length = n → inputs.getD 1 false = true →
        (wiresOf run.1 inputs).getD run.2.1 false =
          ((wiresOf gs inputs).getD active false && !testLiterals lits inputs) ∧
        (wiresOf run.1 inputs).getD run.2.2 false =
          ((wiresOf gs inputs).getD active false && testLiterals lits inputs) := by
  let tested := conjoin n lits gs 1
  obtain ⟨p, testedOk, valid, testedCost, testValue⟩ := conjoinCorrect space lits gs 1 ok (by omega)
  change gs <+: tested.1 at p
  change Legal n tested.1 at testedOk
  let k := n+tested.1.length
  let selected := tested.1 ++ [⟨.and, [active, tested.2]⟩]
  let negate := selected ++ [⟨.not,[tested.2]⟩]
  let next := negate ++ [⟨.and,[active,k+1]⟩]
  have prefixLen := p.length_le
  have activeEarly : active < k := by dsimp [k]; omega
  have testedEarly : tested.2 < k := valid
  have selectedLen : n+selected.length = k+1 := by simp [selected, k, Nat.add_assoc]
  have negateLen : n+negate.length = k+2 := by
    simp only [negate, List.length_append, List.length_singleton]
    omega
  have nextLen : n+next.length = k+3 := by
    simp only [next, List.length_append, List.length_singleton]
    omega
  have selectedOk : Legal n selected := legalSnoc testedOk (by
      intro i hi; simp at hi
      rcases hi with rfl | rfl <;> assumption) (Or.inl ⟨Or.inl rfl, rfl⟩)
  have negateOk : Legal n negate := legalSnoc selectedOk (by
      intro i hi; obtain rfl := List.mem_singleton.mp hi
      rw [selectedLen]; omega) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have nextOk : Legal n next := legalSnoc negateOk (by
      intro i hi; simp at hi
      rw [negateLen]; rcases hi with rfl | rfl <;> omega) (Or.inl ⟨Or.inl rfl, rfl⟩)
  have p₁ : tested.1 <+: selected := List.prefix_append _ _
  have p₂ : selected <+: negate := List.prefix_append _ _
  have p₃ : negate <+: next := List.prefix_append _ _
  change gs <+: next ∧ Legal n next ∧ k+2 < n+next.length ∧ k < n+next.length ∧ _
  refine ⟨p.trans (p₁.trans (p₂.trans p₃)), nextOk, by omega, by omega, ?_, ?_⟩
  · change cost next = cost gs + (lits.length+2)
    change cost tested.1 = cost gs + lits.length at testedCost
    have more : cost next = cost tested.1 + 2 := by
      simp only [cost, next, negate, selected, List.countP_append]
      rfl
    rw [more, testedCost, Nat.add_assoc]
  · intro inputs len one
    have kept : (wiresOf tested.1 inputs).getD active false = (wiresOf gs inputs).getD active false :=
      prefixValue p inputs (by omega)
    have kValue : (wiresOf tested.1 inputs).getD tested.2 false = testLiterals lits inputs := by
      have actual := testValue inputs len one
      have start : (wiresOf gs inputs).getD 1 false = true :=
        (wiresOf_getD_lt gs inputs (by omega)).trans one
      change (wiresOf tested.1 inputs).getD tested.2 false = _ at actual
      simpa only [start, Bool.true_and] using actual
    have selectedValue : (wiresOf selected inputs).getD k false =
        ((wiresOf gs inputs).getD active false && testLiterals lits inputs) := by
      rw [wiresOf_snoc_last_eq tested.1 _ inputs len]
      change gateValue (wiresOf tested.1 inputs) ⟨.and, [active,tested.2]⟩ = _
      rw [gateValueAnd, kept, kValue]
    have negatedValue : (wiresOf negate inputs).getD (k+1) false = !testLiterals lits inputs := by
      rw [← selectedLen, wiresOf_snoc_last_eq selected _ inputs len]
      change gateValue (wiresOf selected inputs) ⟨.not,[tested.2]⟩ = _
      rw [gateValueNot, prefixValue p₁ inputs (by omega), kValue]
    have readyValue : (wiresOf next inputs).getD (k+2) false =
        ((wiresOf gs inputs).getD active false && !testLiterals lits inputs) := by
      rw [← negateLen, wiresOf_snoc_last_eq negate _ inputs len]
      change gateValue (wiresOf negate inputs) ⟨.and, [active,k+1]⟩ = _
      rw [gateValueAnd, prefixValue (p.trans (p₁.trans p₂)) inputs (by omega), negatedValue]
    change (wiresOf next inputs).getD (k+2) false = _ ∧ (wiresOf next inputs).getD k false = _
    exact ⟨readyValue, (prefixValue (p₂.trans p₃) inputs (by omega)).trans selectedValue⟩

def firstFlags : Bool → List Bool → List Bool
  | _, [] => []
  | active, v :: vs => (active && v) :: firstFlags (active && !v) vs

def scan (n : ℕ) : List (List (Fin n × Bool)) → List Gate → ℕ → List Gate × List ℕ
  | [], gs, _ => (gs, [])
  | t :: ts, gs, active =>
    let block := decision n t gs active
    let after := scan n ts block.1 block.2.1
    (after.1, block.2.2 :: after.2)

/-- Scan the tests in order with one flag for the first failed test. -/
theorem scanCorrect {n : ℕ} (space : 2 ≤ n) (tests : List (List (Fin n × Bool)))
    (gs : List Gate) (active : ℕ) (ok : Legal n gs) (earlier : active < n+gs.length) :
    let run := scan n tests gs active
    gs <+: run.1 ∧ Legal n run.1 ∧ run.2.length = tests.length ∧
      (∀ a ∈ run.2, a < n+run.1.length) ∧
      cost run.1 = cost gs + (tests.map (fun t => t.length+2)).sum ∧
      ∀ (inputs : List Bool), inputs.length = n → inputs.getD 1 false = true →
        run.2.map (fun i => (wiresOf run.1 inputs).getD i false) =
          firstFlags ((wiresOf gs inputs).getD active false) (tests.map (fun t => testLiterals t inputs)) := by
  induction tests generalizing gs active with
  | nil => simp [scan, ok, firstFlags]
  | cons t ts ih =>
    let block := decision n t gs active
    let after := scan n ts block.1 block.2.1
    obtain ⟨old, blockOk, next, selected, blockCost, values⟩ := decisionCorrect space t gs active ok earlier
    obtain ⟨extend, tailOk, len, allEarlier, tailCost, evalTail⟩ := ih block.1 block.2.1 blockOk next
    have grows := extend.length_le
    have finalLen : (scan n (t::ts) gs active).2.length = (t::ts).length := by
      change after.2.length+1 = ts.length+1
      exact congrArg (·+1) len
    refine ⟨old.trans extend, tailOk, finalLen, ?_, ?_, ?_⟩
    · intro a ha
      change a ∈ block.2.2 :: after.2 at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · change block.2.2 < n+block.1.length at selected
        change block.1.length ≤ after.1.length at grows
        change block.2.2 < n+after.1.length
        omega
      · exact allEarlier _ ha
    · change cost after.1 = _
      rw [tailCost, blockCost]
      simp [Nat.add_assoc]
    · intro inputs size one
      change (block.2.2 :: after.2).map (fun i => (wiresOf after.1 inputs).getD i false) = _
      have before : block.2.2 < inputs.length+block.1.length := by simpa only [size] using selected
      have kept := prefixValue extend inputs before
      obtain ⟨bActive, bFlag⟩ := values inputs size one
      rw [List.map_cons, kept, bFlag, evalTail inputs size one, bActive]
      rfl

private theorem flagsOff (values : List Bool) (i : ℕ) :
    (firstFlags false values).getD i false = false := by
  induction values generalizing i with
  | nil => cases i <;> rfl
  | cons v vs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem firstFlagsCases (values : List Bool) :
    (∀ i < values.length, values.getD i false = false ∧ (firstFlags true values).getD i false = false) ∨
    ∃ k < values.length, values.getD k false = true ∧
      ∀ i < values.length, (firstFlags true values).getD i false = decide (i = k) := by
  induction values with
  | nil => exact Or.inl (fun i h => (Nat.not_lt_zero _ h).elim)
  | cons v vs ih =>
    cases v with
    | true =>
      refine Or.inr ⟨0, by simp, rfl, ?_⟩
      intro i _
      cases i with
      | zero => rfl
      | succ i =>
        change (firstFlags false vs).getD i false = decide (i+1 = 0)
        exact (flagsOff _ _).trans (by simp)
    | false =>
      rcases ih with no | ⟨k, hk, fail, flags⟩
      · refine Or.inl (fun i h => ?_)
        cases i with
        | zero => exact ⟨rfl, rfl⟩
        | succ i => exact no i (by simpa using h)
      · refine Or.inr ⟨k+1, by simpa using hk, fail, ?_⟩
        intro i h
        cases i with
        | zero => simp [firstFlags]
        | succ i => simpa [firstFlags] using flags i (by simpa using h)

end ClauseSearchScanner

#print axioms ClauseSearchScanner.scanCorrect
