import PEqualNP.Defs

namespace ClauseSearchProgram

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

-- The wire-index and append lemmas follow L-meta-29780.
def wiresOf (gs : List Gate) (inputs : List Bool) : List Bool :=
  (⟨gs, 0⟩ : Circuit).wires inputs

lemma wiresOf_len (gs : List Gate) (x : List Bool) :
    (wiresOf gs x).length = x.length + gs.length := by
  unfold wiresOf Circuit.wires
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

lemma wiresOf_append (gs1 gs2 : List Gate) (x : List Bool) :
    wiresOf (gs1 ++ gs2) x = wiresOf gs2 (wiresOf gs1 x) := by
  unfold wiresOf Circuit.wires
  exact List.foldl_append

lemma wiresOf_getD_lt (gs : List Gate) (x : List Bool) {i : ℕ} (hi : i < x.length) :
    (wiresOf gs x).getD i false = x.getD i false := by
  unfold wiresOf Circuit.wires
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hi' : i < (x ++ [g.op.eval (g.inputs.map fun idx => x.getD idx false)]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [ih _ hi']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma wiresOf_append_getD_lt (gs1 gs2 : List Gate) (x : List Bool) {i : ℕ}
    (hi : i < x.length + gs1.length) :
    (wiresOf (gs1 ++ gs2) x).getD i false = (wiresOf gs1 x).getD i false := by
  rw [wiresOf_append, wiresOf_getD_lt gs2 (wiresOf gs1 x) (by rw [wiresOf_len]; exact hi)]

lemma wiresOf_snoc_last (gs : List Gate) (g : Gate) (x : List Bool) :
    (wiresOf (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (wiresOf gs x).getD i false) := by
  rw [wiresOf_append]
  set w := wiresOf gs x
  have hlen : w.length = x.length + gs.length := wiresOf_len gs x
  change (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).getD (x.length + gs.length) false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show x.length + gs.length - w.length = 0 by omega]
  rfl

lemma wiresOf_snoc_last_eq {n : ℕ} (gs : List Gate) (g : Gate) (x : List Bool) (hx : x.length = n) :
    (wiresOf (gs ++ [g]) x).getD (n + gs.length) false =
      g.op.eval (g.inputs.map fun i => (wiresOf gs x).getD i false) := by
  have h := wiresOf_snoc_last gs g x
  rw [hx] at h
  exact h

lemma readsBack_append {n : ℕ} {gs1 gs2 : List Gate}
    (h1 : ReadsBack n ⟨gs1, 0⟩)
    (h2 : ∀ j < gs2.length, ∀ i ∈ (gs2.getD j ⟨.or, []⟩).inputs, i < n + gs1.length + j) :
    ReadsBack n ⟨gs1 ++ gs2, 0⟩ := by
  intro j hj i hi
  simp only [gateAt] at hi
  simp only [List.length_append] at hj
  by_cases hlt : j < gs1.length
  · have hget : (gs1 ++ gs2).getD j ⟨.or, []⟩ = gs1.getD j ⟨.or, []⟩ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [hget] at hi
    exact h1 j hlt i hi
  · have hge : gs1.length ≤ j := by omega
    have hget : (gs1 ++ gs2).getD j ⟨.or, []⟩ = gs2.getD (j - gs1.length) ⟨.or, []⟩ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
    rw [hget] at hi
    have := h2 (j - gs1.length) (by omega) i hi
    omega

def gateValue (w : List Bool) (g : Gate) : Bool := g.op.eval (g.inputs.map fun i => w.getD i false)

theorem readBeforeAppend (u v : List Bool) {i : ℕ} (earlier : i < u.length) :
    (u ++ v).getD i false = u.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left earlier]

private theorem independentSuffix (gs : List Gate) (w : List Bool)
    (back : ∀ g ∈ gs, ∀ i ∈ g.inputs, i < w.length) :
    wiresOf gs w = w ++ gs.map (gateValue w) := by
  induction gs generalizing w with
  | nil => simp [wiresOf, Circuit.wires]
  | cons g gs ih =>
    let new := w ++ [gateValue w g]
    have valueUnchanged : ∀ t ∈ gs, gateValue new t = gateValue w t := by
      intro t mem
      unfold gateValue
      congr 1
      exact List.map_congr_left (fun i hit => readBeforeAppend w _ (back t (List.mem_cons_of_mem _ mem) i hit))
    have staysEarlier : ∀ t ∈ gs, ∀ i ∈ t.inputs, i < new.length := by
      intro t mem i hit
      exact (back t (List.mem_cons_of_mem _ mem) i hit).trans_le (by simp [new])
    change wiresOf gs new = w ++ (g :: gs).map (gateValue w)
    rw [ih new staysEarlier, List.map_congr_left valueUnchanged]
    simp [new, List.append_assoc]

private theorem binaryField (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z
  decide

private theorem modOfCount (l : List Bool) :
    (((GateOp.mod 2).eval l).toNat : ZMod 2) = 1 + (l.count true : ZMod 2) := by
  change ((decide (l.count true % 2 = 0)).toNat : ZMod 2) = 1 + (l.count true : ZMod 2)
  rw [← ZMod.natCast_mod (l.count true) 2]
  rcases Nat.mod_two_eq_zero_or_one (l.count true) with h | h <;> rw [h] <;> decide

def selectedWires {m : ℕ} (idx : List (Fin m)) (coeff : Fin m → ZMod 2) (wire : Fin m → ℕ) : List ℕ :=
  idx.filterMap (fun i => if coeff i = 1 then some (wire i) else none)

private theorem selectedCount {m : ℕ} (idx : List (Fin m)) (coeff : Fin m → ZMod 2)
    (wire : Fin m → ℕ) (w : List Bool) :
    ((((selectedWires idx coeff wire).map (fun i => w.getD i false)).count true : ℕ) : ZMod 2) =
      (idx.map (fun i => coeff i * ((w.getD (wire i) false).toNat : ZMod 2))).sum := by
  induction idx with
  | nil => simp [selectedWires]
  | cons i idx ih =>
    rcases binaryField (coeff i) with zero | one
    · simpa [selectedWires, zero] using ih
    · have selected : selectedWires (i::idx) coeff wire = wire i :: selectedWires idx coeff wire := by
        simp [selectedWires, one]
      rw [selected, List.map_cons, List.map_cons, List.sum_cons, one, one_mul]
      cases bit : w.getD (wire i) false <;>
        rw [bit] <;> simp [List.count_cons, Nat.cast_add, ih, add_comm]

private theorem sumListOfFinset {ι A : Type} [AddCommMonoid A] (s : Finset ι) (f : ι → A) :
    (s.toList.map f).sum = ∑ i ∈ s, f i := by
  change ((s.toList.map f : List A) : Multiset A).sum = _
  rw [← Multiset.map_coe, Finset.coe_toList]
  rfl

noncomputable def affineGate {m : ℕ} (β : ZMod 2) (coeff : Fin m → ZMod 2) (wire : Fin m → ℕ) : Gate :=
  ⟨.mod 2, (if β = 1 then [] else [1]) ++ selectedWires (Finset.univ.toList) coeff wire⟩

private theorem affineGateCorrect {m : ℕ} (β : ZMod 2) (coeff : Fin m → ZMod 2)
    (wire : Fin m → ℕ) (w : List Bool) (one : w.getD 1 false = true) :
    ((gateValue w (affineGate β coeff wire)).toNat : ZMod 2) =
      β + ∑ i, coeff i * ((w.getD (wire i) false).toNat : ZMod 2) := by
  change (((GateOp.mod 2).eval (((if β = 1 then [] else [1]) ++
        selectedWires (Finset.univ.toList) coeff wire).map (fun i => w.getD i false))).toNat : ZMod 2) = _
  rw [modOfCount]
  have body := selectedCount (Finset.univ.toList : List (Fin m)) coeff wire w
  rw [sumListOfFinset] at body
  rcases binaryField β with zero | high
  · simp only [zero, show (0 : ZMod 2) ≠ 1 by decide, ite_false, List.singleton_append,
      List.map_cons, one, List.count_cons, beq_self_eq_true, ite_true, Nat.cast_add, Nat.cast_one, body, zero_add]
    have two : (1 : ZMod 2) + 1 = 0 := by decide
    rw [add_right_comm, two, zero_add]
  · simp only [high, ite_true, List.nil_append, body]

/-- Append arbitrary affine output bits on a fixed bank of earlier wires.
The added gates all have operation MOD 2. -/
theorem appendAffineEncoder {n m b : ℕ} (space : 2 ≤ n) (gs : List Gate)
    (reads : ReadsBack n ⟨gs, 0⟩) (wire : Fin m → Fin (n + gs.length))
    (offset : Fin b → ZMod 2) (coeff : Fin b → Fin m → ZMod 2) :
    ∃ (tail : List Gate) (pick : Fin b → Fin (n + (gs ++ tail).length)),
      ReadsBack n ⟨gs ++ tail, 0⟩ ∧ (∀ g ∈ tail, g.op = .mod 2) ∧
      ∀ (inputs : List Bool), inputs.length = n → inputs.getD 1 false = true → ∀ j,
        (((wiresOf (gs ++ tail) inputs).getD (pick j).val false).toNat : ZMod 2) =
          offset j + ∑ i, coeff j i * (((wiresOf gs inputs).getD (wire i).val false).toNat : ZMod 2) := by
  let gate (j : Fin b) := affineGate (offset j) (coeff j) (fun i => (wire i).val)
  let tail := List.ofFn gate
  let pick (j : Fin b) : Fin (n + (gs ++ tail).length) := ⟨n + gs.length + j.val, by
    simp only [List.length_append, tail, List.length_ofFn]
    omega⟩
  have below : ∀ g ∈ tail, ∀ i ∈ g.inputs, i < n + gs.length := by
    intro g mem i arg
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
    change i ∈ (if offset j = 1 then [] else [1]) ++
      selectedWires (Finset.univ.toList) (coeff j) (fun i => (wire i).val) at arg
    rcases List.mem_append.mp arg with constant | variableArg
    · split_ifs at constant <;> simp_all <;> omega
    · obtain ⟨k, _, selected⟩ := List.mem_filterMap.mp variableArg
      by_cases h : coeff j k = 1
      · have eq : (wire k).val = i := by simpa only [h, ite_true, Option.some.injEq] using selected
        rw [← eq]
        exact (wire k).isLt
      · simp [h] at selected
  refine ⟨tail, pick, readsBack_append reads ?_, ?_, ?_⟩
  · intro j hj i mem
    have inTail : tail.getD j ⟨.or, []⟩ ∈ tail := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] using
        List.get_mem tail ⟨j, hj⟩
    exact (below _ inTail _ mem).trans_le (Nat.le_add_right _ _)
  · intro g mem
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp mem
    rfl
  · intro inputs len one j
    let w := wiresOf gs inputs
    have wlen : w.length = n+gs.length := by simp [w, wiresOf_len, len]
    have wone : w.getD 1 false = true := (wiresOf_getD_lt gs inputs (by omega)).trans one
    have evaluate := independentSuffix tail w (by rw [wlen]; exact below)
    have atOutput : (wiresOf (gs ++ tail) inputs).getD (pick j).val false = gateValue w (gate j) := by
      rw [wiresOf_append, evaluate]
      change (w ++ tail.map (gateValue w)).getD (n+gs.length+j.val) false = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [wlen, Nat.add_sub_cancel_left, List.getElem?_map, tail, List.getElem?_ofFn, j.isLt, dite_true,
        Option.map_some, Option.getD_some]
    rw [atOutput]
    exact affineGateCorrect _ _ _ w wone

end ClauseSearchProgram

#print axioms ClauseSearchProgram.appendAffineEncoder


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
  cases sign <;> cases bit : w.getD i.val false <;>
    simp [gateValue, literalFalseGate, GateOp.eval, List.getD_eq_getElem?_getD] at one bit ⊢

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
    obtain ⟨extends, nextOk, field, budget, output⟩ := ih out (k+1) outOk outEarlier
    refine ⟨outPref.trans extends, nextOk, field, ?_, ?_⟩
    · change cost (conjoin n ls out (k+1)).1 = _
      rw [budget]
      simp [cost, out, middle, gate, literalFalseGate, nonlinear, Nat.add_assoc, Nat.add_right_comm]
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

end ClauseSearchScanner

#print axioms ClauseSearchScanner.conjoinCorrect
