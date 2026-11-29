namespace PEqualNP.Outside.L_meta_61133

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def RowLe (a b : List Bool) : Prop :=
  ∀ i, a.getD i false = true → b.getD i false = true

private theorem andOrEval (g : Gate) (hg : g.op = .and ∨ g.op = .or)
    {a b : List Bool} (h : RowLe a b) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
      g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with hg | hg
  · simp only [hg, GateOp.eval, List.all_eq_true, List.mem_map, id]
    rintro ha _ ⟨i, hi, rfl⟩
    exact h i (ha _ ⟨i, hi, rfl⟩)
  · simp only [hg, GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨_, ⟨i, hi, rfl⟩, ha⟩
    exact ⟨_, ⟨i, hi, rfl⟩, h i ha⟩

private theorem appendWireLe {a b : List Bool} (hlen : a.length = b.length)
    (hle : RowLe a b) {p q : Bool} (hpq : p = true → q = true) :
    RowLe (a ++ [p]) (b ++ [q]) := by
  intro i hi
  by_cases inside : i < a.length
  · rw [List.getD_append _ _ _ _ (hlen ▸ inside)]
    exact hle i (by simpa only [List.getD_append _ _ _ _ inside] using hi)
  · have bound : a.length ≤ i := Nat.le_of_not_lt inside
    rw [List.getD_append_right _ _ _ _ bound] at hi
    rw [List.getD_append_right _ _ _ _ (hlen ▸ bound), ← hlen]
    cases hn : i - a.length with
    | zero => exact hpq (by simpa [hn] using hi)
    | succ k => simp [hn] at hi

private theorem wiresAndOrLe (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : RowLe a b) :
    RowLe ((Circuit.mk gs 0).wires a) ((Circuit.mk gs 0).wires b) := by
  induction gs generalizing a b with
  | nil => exact hle
  | cons g gs ih =>
    simp only [Circuit.wires, List.foldl_cons]
    apply ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
    · simp [hlen]
    · exact appendWireLe hlen hle (andOrEval g (hgs g List.mem_cons_self) hle)

theorem existsNot (C : Circuit) (hC : FanInTwo C)
    (ev : ∀ r ∈ rows, C.eval (List.ofFn fun i : Fin 4 => r.testBit i.val) = target r) :
    ∃ g ∈ C.gates, g.op = .not := by
  by_contra! noNot
  have andOr (g : Gate) (hg : g ∈ C.gates) : g.op = .and ∨ g.op = .or := by
    have ops : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
      simpa using (hC g hg).1
    exact ops.imp_right (fun rest => rest.resolve_right (noNot g hg))
  have inputLe : RowLe (List.ofFn fun i : Fin 4 => (1 : Nat).testBit i.val)
      (List.ofFn fun i : Fin 4 => (3 : Nat).testBit i.val) := by
    change RowLe [true, false, false, false] [true, true, false, false]
    intro i hi
    rcases i with _ | (_ | i)
    · rfl
    · rfl
    · exact hi
  have h1 : C.eval (List.ofFn fun i : Fin 4 => (1 : Nat).testBit i.val) = true :=
    ev 1 (by decide)
  have h3 : C.eval (List.ofFn fun i : Fin 4 => (3 : Nat).testBit i.val) = false :=
    ev 3 (by decide)
  have output := wiresAndOrLe C.gates andOr _ _ (by simp) inputLe C.output h1
  change C.eval (List.ofFn fun i : Fin 4 => (3 : Nat).testBit i.val) = true at output
  rw [h3] at output
  contradiction

end PEqualNP.Outside.L_meta_61133
