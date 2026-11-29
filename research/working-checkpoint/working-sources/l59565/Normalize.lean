namespace PEqualNP.Outside.L_meta_59565.Normalize

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gate (bound : ℕ) (g : Gate) : Gate :=
  match g.op with
  | .and => if g.inputs.any (fun j => decide (bound ≤ j)) then ⟨.or,[]⟩ else g
  | .or => ⟨.or,g.inputs.filter (fun j => decide (j < bound))⟩
  | .not => ⟨.not,(g.inputs.take 1).filter (fun j => decide (j < bound))⟩
  | _ => g

def valid (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

theorem cleaned_valid (b : ℕ) (g : Gate) (h : valid g) :
    valid (gate b g) ∧ ∀ i ∈ (gate b g).inputs, i < b := by
  rcases g with ⟨op,ins⟩
  cases op with
  | and =>
    by_cases bad : ins.any (fun j => decide (b ≤ j)) = true
    · simp [gate,valid,bad]
    · have ok (i : ℕ) (hi : i ∈ ins) : i < b := by
        by_contra! hb
        exact bad (List.any_eq_true.mpr ⟨i,hi,by simp [hb]⟩)
      simpa [gate,bad] using And.intro h ok
  | or =>
    simpa [gate,valid] using (List.length_filter_le _ ins).trans h.2
  | not =>
    have short := (List.length_filter_le (fun j => decide (j < b)) (ins.take 1))
    simp [gate,valid]
    omega
  | mod m => simp [valid] at h
  | maj => simp [valid] at h

private theorem any_clean (w : List Bool) (xs : List ℕ) :
    ((xs.filter (fun j => decide (j < w.length))).map (fun j => w.getD j false)).any id =
      (xs.map (fun j => w.getD j false)).any id := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : i < w.length
    · simp [h,ih]
    · have out : w.getD i false = false := List.getD_eq_default _ _ (by omega)
      simp [h,ih,out]

theorem eval_gate (w : List Bool) (g : Gate) (h : valid g) :
    (gate w.length g).op.eval ((gate w.length g).inputs.map (fun i => w.getD i false)) =
      g.op.eval (g.inputs.map (fun i => w.getD i false)) := by
  rcases g with ⟨op,ins⟩
  cases op with
  | and =>
    by_cases bad : ins.any (fun j => decide (w.length ≤ j)) = true
    · obtain ⟨i,hi,hl⟩ := List.any_eq_true.mp bad
      have out : w.getD i false = false := List.getD_eq_default _ _ (by simpa using hl)
      have zero : (ins.map (fun j => w.getD j false)).all id = false := by
        apply Bool.eq_false_of_not_eq_true
        intro all
        have yes := List.all_eq_true.mp all (w.getD i false) (List.mem_map_of_mem hi)
        simp [out] at yes
      simp [gate,bad,GateOp.eval,zero]
    · simp [gate,bad]
  | or => simpa only [gate,GateOp.eval] using any_clean w ins
  | not =>
    cases ins with
    | nil => rfl
    | cons i ins =>
      by_cases hi : i < w.length
      · simp [gate,GateOp.eval,hi]
      · have out : w.getD i false = false := List.getD_eq_default _ _ (by omega)
        simp [gate,GateOp.eval,hi,out]
  | mod m => simp [valid] at h
  | maj => simp [valid] at h

def list (b : ℕ) : List Gate → List Gate
  | [] => []
  | g::gs => gate b g :: list (b+1) gs

theorem length_list (b : ℕ) (gs : List Gate) : (list b gs).length = gs.length := by
  induction gs generalizing b with
  | nil => rfl
  | cons g gs ih => simp [list,ih]

def run (w : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun ws g => ws ++ [g.op.eval (g.inputs.map (fun j => ws.getD j false))]) w

theorem run_equal (gs : List Gate) (h : ∀ g ∈ gs, valid g) (w : List Bool) :
    run w (list w.length gs) = run w gs := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    let next := w ++ [g.op.eval (g.inputs.map (fun j => w.getD j false))]
    have len : next.length = w.length + 1 := by simp [next]
    change run (w ++ [(gate w.length g).op.eval
      ((gate w.length g).inputs.map (fun j => w.getD j false))]) (list (w.length+1) gs) = run next gs
    rw [eval_gate w g (h g List.mem_cons_self)]
    change run next (list (w.length+1) gs) = run next gs
    rw [← len]
    exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) next

theorem list_valid (b : ℕ) (gs : List Gate) (h : ∀ g ∈ gs, valid g) :
    ∀ (i : ℕ) (g : Gate), (list b gs)[i]? = some g →
      valid g ∧ ∀ j ∈ g.inputs, j < b+i := by
  induction gs generalizing b with
  | nil => simp [list]
  | cons g gs ih =>
    intro i v hv
    cases i with
    | zero =>
      have same : gate b g = v := by simpa [list] using hv
      rw [← same,Nat.add_zero]
      exact cleaned_valid b g (h g List.mem_cons_self)
    | succ i =>
      have r := ih (b+1) (fun g hg => h g (List.mem_cons_of_mem _ hg)) i v (by simpa [list] using hv)
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using r

def circuit (n : ℕ) (C : Circuit) : Circuit := ⟨list n C.gates,C.output⟩

theorem normalized (n : ℕ) (C : Circuit) (h : ∀ g ∈ C.gates, valid g) :
    (circuit n C).size = C.size ∧ NestedCover.ReadsBack n (circuit n C) ∧
    (∀ g ∈ (circuit n C).gates, valid g) ∧
    ∀ x : Fin n → Bool, (circuit n C).eval (List.ofFn x) = C.eval (List.ofFn x) := by
  refine ⟨length_list n C.gates,?_,?_,?_⟩
  · intro j g hg i hi
    exact (list_valid n C.gates h j g hg).2 i hi
  · intro g hg
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hg
    have take : (circuit n C).gates[i]? = some g := by rw [List.getElem?_eq_getElem hi,eq]
    exact (list_valid n C.gates h i g take).1
  · intro x
    have len : (List.ofFn x).length = n := by simp
    have eq := run_equal C.gates h (List.ofFn x)
    rw [len] at eq
    exact congrArg (fun ws => ws.getD C.output false) eq

end PEqualNP.Outside.L_meta_59565.Normalize
