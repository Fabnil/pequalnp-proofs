import PEqualNP.Defs

/-!
# A single NOT on a decreasing Boolean table

If an AND/OR/NOT circuit with one NOT outputs true at the bottom of the
Boolean cube and false at the top, the circuit agrees everywhere with
that NOT wire. The prefix before the NOT computes the complement of the
original function. Its gates are all AND/OR and it has strictly smaller size.
-/

namespace PEqualNP.Research.OneNotAntitone

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)

private def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private theorem run_append (a b : List Gate) (w : List Bool) :
    run (a ++ b) w = run b (run a w) :=
  List.foldl_append

private theorem run_length (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).length = _
    rw [ih]
    simp
    omega

private def WiresLE (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, a.getD i false ≤ b.getD i false

private theorem WiresLE.push {a b : List Bool} (le : WiresLE a b) {x y : Bool} (bit : x ≤ y) :
    WiresLE (a ++ [x]) (b ++ [y]) := by
  refine ⟨by simp [le.1], ?_⟩
  intro i
  by_cases old : i < a.length
  · have oldB : i < b.length := by simpa only [le.1] using old
    rw [List.getD_append _ _ _ _ old, List.getD_append _ _ _ _ oldB]
    exact le.2 i
  · by_cases last : i = a.length
    · subst i
      conv_rhs => rw [le.1]
      simp [List.getD_eq_getElem?_getD]
      exact bit
    · have aEnd : (a ++ [x]).length ≤ i := by simp; omega
      have bEnd : (b ++ [y]).length ≤ i := by simp [← le.1]; omega
      rw [List.getD_eq_default _ _ aEnd, List.getD_eq_default _ _ bEnd]

private theorem ao_le {g : Gate} (ok : g.op = .and ∨ g.op = .or)
    {a b : List Bool} (le : WiresLE a b) :
    g.op.eval (g.inputs.map fun i => a.getD i false) ≤
      g.op.eval (g.inputs.map fun i => b.getD i false) := by
  apply Bool.le_iff_imp.mpr
  intro truth
  rcases ok with andGate | orGate
  · simp only [andGate, GateOp.eval, List.all_map, Function.comp_apply, id_eq, List.all_eq_true] at truth ⊢
    intro i member
    have upper := le.2 i
    rw [truth i member] at upper
    exact Bool.le_iff_imp.mp upper rfl
  · simp only [orGate, GateOp.eval, List.any_map, Function.comp_apply, id_eq, List.any_eq_true] at truth ⊢
    obtain ⟨i,member,yes⟩ := truth
    have upper := le.2 i
    rw [yes] at upper
    exact ⟨i,member,Bool.le_iff_imp.mp upper rfl⟩

private theorem run_le (gs : List Gate) (ok : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {a b : List Bool} (le : WiresLE a b) : WiresLE (run gs a) (run gs b) := by
  induction gs generalizing a b with
  | nil => exact le
  | cons g gs ih =>
    exact ih (fun h mem => ok h (List.mem_cons_of_mem _ mem))
      (le.push (ao_le (ok g (List.mem_cons_self)) le))

private theorem fn_le {n : ℕ} {x y : Fin n → Bool} (le : x ≤ y) :
    WiresLE (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases raw : i < n
  · simpa [List.getD_eq_getElem?_getD, raw] using le ⟨i,raw⟩
  · rw [List.getD_eq_default, List.getD_eq_default] <;> simp [Nat.le_of_not_gt raw]

private theorem ao_of_legal {g : Gate}
    (op : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (notNot : g.op ≠ .not) : g.op = .and ∨ g.op = .or := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op
  exact op.elim Or.inl (fun h => h.elim Or.inr (fun e => (notNot e).elim))

/-- The input of the unique NOT computes the complement of the output.
The statement handles the project's default value on reads of nonexistent wires. -/
theorem prefix_computes_complement {n : ℕ} (before after : List Gate) (g : Gate) (out : ℕ)
    (neg : g.op = .not)
    (other : ∀ k ∈ before ++ after, k.op ≠ .not)
    (legal : FanInTwo ⟨before ++ g :: after,out⟩)
    (bottom : (⟨before ++ g :: after,out⟩ : Circuit).eval (List.ofFn (fun _ : Fin n => false)) = true)
    (top : (⟨before ++ g :: after,out⟩ : Circuit).eval (List.ofFn (fun _ : Fin n => true)) = false) :
    let D : Circuit := ⟨before,g.inputs.headD (n+before.length)⟩
    PEqualNP.MetaComplexity.Monotone2 D ∧
      D.size+1 ≤ (⟨before ++ g :: after,out⟩ : Circuit).size ∧
      ∀ x : Fin n → Bool, (!(D.eval (List.ofFn x))) = (⟨before ++ g :: after,out⟩ : Circuit).eval (List.ofFn x) := by
  let D : Circuit := ⟨before,g.inputs.headD (n+before.length)⟩
  let C : Circuit := ⟨before ++ g :: after,out⟩
  have monotoneBefore (h : Gate) (mem : h ∈ before) : h.op = .and ∨ h.op = .or :=
    ao_of_legal (legal h (List.mem_append_left _ mem)).1 (other h (List.mem_append_left _ mem))
  have monotoneAfter (h : Gate) (mem : h ∈ after) : h.op = .and ∨ h.op = .or :=
    ao_of_legal (legal h (List.mem_append_right _ (List.mem_cons_of_mem _ mem))).1
      (other h (List.mem_append_right _ mem))
  let inv (x : Fin n → Bool) := !(D.eval (List.ofFn x))
  have inv_eq (x : Fin n → Bool) :
      g.op.eval (g.inputs.map fun i => (run before (List.ofFn x)).getD i false) = inv x := by
    rw [neg]
    simp only [inv, GateOp.eval, D, Circuit.eval, Circuit.wires]
    change (!((g.inputs.map fun i => (run before (List.ofFn x)).getD i false).headD false)) =
      (!((run before (List.ofFn x)).getD (g.inputs.headD (n+before.length)) false))
    cases inp : g.inputs with
    | nil =>
      have cap : (run before (List.ofFn x)).length ≤ n+before.length := by simp [run_length]
      change true = (!(run before (List.ofFn x)).getD (n+before.length) false)
      rw [List.getD_eq_default _ _ cap]
      rfl
    | cons i is => rfl
  have invAnti : Antitone inv := by
    intro x y ordered
    have pref := (run_le before monotoneBefore (fn_le ordered)).2 (g.inputs.headD (n+before.length))
    change D.eval (List.ofFn x) ≤ D.eval (List.ofFn y) at pref
    dsimp only [inv]
    cases hx : D.eval (List.ofFn x) <;> cases hy : D.eval (List.ofFn y) <;> simp_all
  have compare (x y : Fin n → Bool) (ordered : x ≤ y) (same : inv x = inv y) :
      C.eval (List.ofFn x) ≤ C.eval (List.ofFn y) := by
    have pref := run_le before monotoneBefore (fn_le ordered)
    have propagated := run_le after monotoneAfter (pref.push same.le)
    change (run (before ++ g :: after) (List.ofFn x)).getD out false ≤
      (run (before ++ g :: after) (List.ofFn y)).getD out false
    rw [run_append, run_append]
    change (run after ((run before (List.ofFn x)) ++ [_])).getD out false ≤
      (run after ((run before (List.ofFn y)) ++ [_])).getD out false
    rw [inv_eq, inv_eq]
    exact propagated.2 out
  let lo : Fin n → Bool := fun _ => false
  let hi : Fin n → Bool := fun _ => true
  have under (x : Fin n → Bool) : lo ≤ x := fun i => Bool.false_le (x i)
  have above (x : Fin n → Bool) : x ≤ hi := fun i => Bool.le_true (x i)
  have diff : inv lo ≠ inv hi := by
    intro same
    have order := compare lo hi (under hi) same
    change C.eval (List.ofFn lo) = true at bottom
    change C.eval (List.ofFn hi) = false at top
    rw [bottom,top] at order
    exact (by decide : ¬ true ≤ false) order
  have edgeOrder := invAnti (under hi)
  have impossible : ¬ true ≤ false := by decide
  have openAtLo : inv lo = true := by
    cases a : inv lo <;> cases b : inv hi <;> simp_all
  have shutAtHi : inv hi = false := by
    cases a : inv lo <;> cases b : inv hi <;> simp_all
  refine ⟨?_,by simp [Circuit.size],?_⟩
  · intro h mem
    refine ⟨?_,(legal h (List.mem_append_left _ mem)).2⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using monotoneBefore h mem
  · intro x
    change inv x = C.eval (List.ofFn x)
    cases bit : inv x with
    | false =>
      have order := compare x hi (above x) (bit.trans shutAtHi.symm)
      change C.eval (List.ofFn hi) = false at top
      rw [top] at order
      cases value : C.eval (List.ofFn x) with
      | false => rfl
      | true => cases Bool.le_iff_imp.mp order value
    | true =>
      have order := compare lo x (under x) (openAtLo.trans bit.symm)
      change C.eval (List.ofFn lo) = true at bottom
      rw [bottom] at order
      exact (Bool.le_iff_imp.mp order rfl).symm

end PEqualNP.Research.OneNotAntitone
