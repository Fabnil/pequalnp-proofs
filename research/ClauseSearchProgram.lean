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
      cases w.getD (wire i) false <;> simpa [Nat.cast_add, add_comm] using ih

theorem sumListOfFinset {ι A : Type} [AddCommMonoid A] (s : Finset ι) (f : ι → A) :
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
    calc
      _ = (1+1) + ∑ i, coeff i * ((w.getD (wire i) false).toNat : ZMod 2) := by ac_rfl
      _ = _ := by rw [two, zero_add]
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
    · split_ifs at constant <;> simp_all
      omega
    · obtain ⟨k, _, selected⟩ := List.mem_filterMap.mp variableArg
      by_cases h : coeff j k = 1
      · have eq : (wire k).val = i := by simpa only [h, ite_true, Option.some.injEq] using selected
        rw [← eq]
        exact (wire k).isLt
      · simp [h] at selected
  refine ⟨tail, pick, readsBack_append reads ?_, ?_, ?_⟩
  · intro j hj i mem
    have inTail : tail.getD j ⟨.or, []⟩ ∈ tail := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem hj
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
