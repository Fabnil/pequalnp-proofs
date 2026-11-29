import PEqualNP.Defs

namespace PnpResearch.CircuitCopies

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem length_step (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

private theorem length_fold (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih, length_step, Nat.add_left_comm, Nat.add_comm]

theorem wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := length_fold C.gates x

private theorem keep_fold (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by rw [length_step]; omega)]
    exact List.getD_append _ _ _ _ hi

private def bound (n : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, ∀ w ∈ (gs.getD j ⟨.or, []⟩).inputs, w < n + j

private theorem bound_cons (n : ℕ) (g : Gate) (gs : List Gate) :
    bound n (g :: gs) ↔ (∀ w ∈ g.inputs, w < n) ∧ bound (n + 1) gs := by
  constructor
  · intro h
    refine ⟨fun w hw => by simpa using h 0 (by simp) w (by simpa using hw), ?_⟩
    intro j hj w hw
    have h' := h (j + 1) (by simpa using hj) w (by simpa using hw)
    omega
  · rintro ⟨first, later⟩ j hj w hw
    cases j with
    | zero => simpa using first w (by simpa using hw)
    | succ j =>
      have h' := later j (by simpa using hj) w (by simpa using hw)
      omega

private theorem bound_append {n : ℕ} {left right : List Gate}
    (hl : bound n left) (hr : bound (n + left.length) right) : bound n (left ++ right) := by
  induction left generalizing n with
  | nil => simpa using hr
  | cons g gs ih =>
    obtain ⟨first, later⟩ := (bound_cons _ _ _).mp hl
    exact (bound_cons _ _ _).mpr ⟨first, ih later (by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr)⟩

private def rename (r : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map r⟩

private theorem bound_rename {n m : ℕ} {gs : List Gate} (h : bound n gs) (r : ℕ → ℕ)
    (legal : ∀ j w, w < n + j → r w < m + j) : bound m (gs.map (rename r)) := by
  induction gs generalizing n m with
  | nil => intro j hj; simp at hj
  | cons g gs ih =>
    obtain ⟨first, later⟩ := (bound_cons _ _ _).mp h
    apply (bound_cons _ _ _).mpr
    constructor
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      simpa using legal 0 u (by simpa using first u hu)
    · apply ih later
      intro j w hw
      have h' := legal (j + 1) w (by omega)
      omega

private structure Tracks (r : ℕ → ℕ) (small big : List Bool) : Prop where
  value : ∀ j < small.length, big.getD (r j) false = small.getD j false
  valid : ∀ j < small.length, r j < big.length
  next : ∀ j : ℕ, r (small.length + j) = big.length + j

private theorem tracks_step {r : ℕ → ℕ} {small big : List Bool} (h : Tracks r small big)
    (g : Gate) (legal : ∀ j ∈ g.inputs, j < small.length) :
    Tracks r (step small g) (step big (rename r g)) := by
  have operands : ((g.inputs.map r).map fun i => big.getD i false) =
      (g.inputs.map fun i => small.getD i false) := by
    rw [List.map_map]
    exact List.map_congr_left (fun i hi => h.value i (legal i hi))
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    by_cases old : j < small.length
    · unfold step
      rw [List.getD_append _ _ _ _ (h.valid j old), List.getD_append _ _ _ _ old]
      exact h.value j old
    · rw [length_step] at hj
      have eq : j = small.length := by omega
      subst j
      have next := h.next 0
      simp only [Nat.add_zero] at next
      rw [next]
      unfold step
      rw [List.getD_append_right _ _ _ _ (Nat.le_refl _),
        List.getD_append_right _ _ _ _ (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getD_cons_zero, rename, operands]
  · intro j hj
    rw [length_step] at hj ⊢
    by_cases old : j < small.length
    · exact Nat.lt_succ_of_lt (h.valid j old)
    · have eq : j = small.length := by omega
      rw [eq, show r small.length = big.length from by simpa using h.next 0]
      exact Nat.lt_succ_self _
  · intro j
    simp only [length_step, Nat.add_assoc]
    exact h.next (1 + j)

private theorem tracks_fold {r : ℕ → ℕ} (gs : List Gate) (small big : List Bool)
    (h : Tracks r small big) (legal : bound small.length gs) :
    Tracks r (gs.foldl step small) ((gs.map (rename r)).foldl step big) := by
  induction gs generalizing small big with
  | nil => exact h
  | cons g gs ih =>
    obtain ⟨first, later⟩ := (bound_cons _ _ _).mp legal
    exact ih _ _ (tracks_step h g first) (by simpa [length_step] using later)

private def wireMap {n m : ℕ} (place : Fin n → Fin m) (base j : ℕ) : ℕ :=
  if h : j < n then (place ⟨j, h⟩).val else base + (j - n)

private theorem wireMap_bound {n m base : ℕ} (place : Fin n → Fin m) (hbase : m ≤ base)
    (j w : ℕ) (hw : w < n + j) : wireMap place base w < base + j := by
  unfold wireMap
  split
  · next h => have := (place ⟨w, h⟩).isLt; omega
  · omega

private def attach {n m : ℕ} (C D : Circuit) (place : Fin n → Fin m) : Circuit :=
  let r := wireMap place (m + D.size)
  ⟨D.gates ++ C.gates.map (rename r), r C.output⟩

private theorem attach_size {n m : ℕ} (C D : Circuit) (place : Fin n → Fin m) :
    (attach C D place).size = D.size + C.size := by
  simp [attach, Circuit.size]

private theorem attach_valid {n m : ℕ} (C D : Circuit) (place : Fin n → Fin m)
    (hc : IsAO2 n C) (hd : IsAO2 m D) (ho : C.output < n + C.size) :
    IsAO2 m (attach C D place) ∧ (attach C D place).output < m + (attach C D place).size := by
  let r := wireMap place (m + D.size)
  change IsAO2 m ⟨D.gates ++ C.gates.map (rename r), r C.output⟩ ∧ _
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hd' | hc'
    · exact hd.1 g hd'
    · obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hc'
      rw [← eq]
      exact hc.1 old oldMem
  · exact bound_append (show bound m D.gates from hd.2.1)
      (bound_rename (show bound n C.gates from hc.2.1) r
        (wireMap_bound place (Nat.le_add_right m D.size)))
  · intro g hg
    rcases List.mem_append.mp hg with hd' | hc'
    · exact hd.2.2 g hd'
    · obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hc'
      rw [← eq]
      simpa [rename] using hc.2.2 old oldMem
  · rw [attach_size]
    change wireMap place (m + D.size) C.output < m + (D.size + C.size)
    simpa [Nat.add_assoc] using
      wireMap_bound place (Nat.le_add_right m D.size) C.size C.output ho

private theorem attach_eval {n m : ℕ} (C D : Circuit) (place : Fin n → Fin m)
    (hc : IsAO2 n C) (ho : C.output < n + C.size) (x : Fin m → Bool) :
    circuitFun m (attach C D place) x = circuitFun n C (x ∘ place) := by
  let small := List.ofFn (x ∘ place)
  let big := D.gates.foldl step (List.ofFn x)
  let r := wireMap place (m + D.size)
  have ls : small.length = n := by simp [small]
  have lb : big.length = m + D.size := by simp [big, length_fold, Circuit.size]
  have initial : Tracks r small big := by
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rw [ls] at hj
      have hj' : (place ⟨j, hj⟩).val < (List.ofFn x).length := by simp
      change big.getD (wireMap place (m + D.size) j) false = small.getD j false
      rw [show wireMap place (m + D.size) j = (place ⟨j, hj⟩).val by simp [wireMap, hj]]
      rw [show big = D.gates.foldl step (List.ofFn x) by rfl, keep_fold _ _ _ hj']
      simp [small, List.getD_eq_getElem?_getD, hj, (place ⟨j, hj⟩).isLt]
    · intro j hj
      rw [ls] at hj
      have := (place ⟨j, hj⟩).isLt
      rw [lb]
      simpa [r, wireMap, hj] using (show (place ⟨j, hj⟩).val < m + D.size by omega)
    · intro j
      rw [ls, lb]
      simp [r, wireMap, show ¬n + j < n by omega]
  have legal : bound small.length C.gates := by rw [ls]; exact hc.2.1
  have final := tracks_fold C.gates small big initial legal
  have stepBound : C.output < (C.gates.foldl step small).length := by
    rw [length_fold, ls]
    exact ho
  change ((D.gates ++ C.gates.map (rename r)).foldl step (List.ofFn x)).getD (r C.output) false =
    (C.gates.foldl step small).getD C.output false
  rw [List.foldl_append]
  exact final.value _ stepBound

private theorem attach_keeps {n m : ℕ} (C D : Circuit) (place : Fin n → Fin m) (x : Fin m → Bool)
    (i : ℕ) (hi : i < m + D.size) :
    ((attach C D place).wires (List.ofFn x)).getD i false = (D.wires (List.ofFn x)).getD i false := by
  change ((D.gates ++ C.gates.map _).foldl step _).getD i false = (D.gates.foldl step _).getD i false
  rw [List.foldl_append, keep_fold _ _ _ (by simpa [length_fold, Circuit.size] using hi)]

private def addOr (m : ℕ) (D : Circuit) (left right : ℕ) : Circuit :=
  ⟨D.gates ++ [⟨.or, [left, right]⟩], m + D.size⟩

private theorem addOr_valid {m : ℕ} (D : Circuit) (left right : ℕ) (hd : IsAO2 m D)
    (hl : left < m + D.size) (hr : right < m + D.size) : IsAO2 m (addOr m D left right) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact hd.1 g h
    · obtain rfl := List.mem_singleton.mp h
      exact Or.inr rfl
  · apply bound_append (show bound m D.gates from hd.2.1)
    apply (bound_cons _ _ _).mpr
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption
    · intro j hj
      simp at hj
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact hd.2.2 g h
    · obtain rfl := List.mem_singleton.mp h
      rfl

private theorem addOr_eval {m : ℕ} (D : Circuit) (left right : ℕ) (x : Fin m → Bool) :
    circuitFun m (addOr m D left right) x =
      (((D.wires (List.ofFn x)).getD left false) || ((D.wires (List.ofFn x)).getD right false)) := by
  let w := D.gates.foldl step (List.ofFn x)
  have len : w.length = m + D.size := by simp [w, length_fold, Circuit.size]
  change ((D.gates ++ [(⟨.or, [left, right]⟩ : Gate)]).foldl step _).getD (m + D.size) false =
    (w.getD left false || w.getD right false)
  rw [List.foldl_append, ← len]
  change (step w ⟨.or, [left, right]⟩).getD w.length false = _
  simp [step, GateOp.eval, List.getD_eq_getElem?_getD]

/-- The disjunction of a nonempty list of copies uses one OR per join.
Each copy may place its inputs anywhere among the common raw wires. -/
theorem orCopies {n m : ℕ} (C : Circuit) (hc : IsAO2 n C) (ho : C.output < n + C.size)
    (placements : List (Fin n → Fin m)) (nonempty : placements ≠ []) :
    ∃ D : Circuit, IsAO2 m D ∧ D.output < m + D.size ∧
      D.size + 1 = placements.length * (C.size + 1) ∧
      ∀ x : Fin m → Bool, circuitFun m D x =
        placements.any (fun place => circuitFun n C (x ∘ place)) := by
  induction placements with
  | nil => exact (nonempty rfl).elim
  | cons place rest ih =>
    by_cases empty : rest = []
    · subst rest
      let base : Circuit := ⟨[], 0⟩
      have baseOk : IsAO2 m base := by
        refine ⟨?_, ?_, ?_⟩
        · intro g hg; simp [base] at hg
        · intro j hj; simp [base] at hj
        · intro g hg; simp [base] at hg
      obtain ⟨ok, out⟩ := attach_valid C base place hc baseOk ho
      refine ⟨attach C base place, ok, out, ?_, fun x => ?_⟩
      · rw [attach_size]
        simp [base, Circuit.size]
      · simpa using attach_eval C base place hc ho x
    · obtain ⟨D, dOk, dOut, dSize, dEval⟩ := ih empty
      let joined := attach C D place
      obtain ⟨jOk, jOut⟩ := attach_valid C D place hc dOk ho
      have dOut' : D.output < m + joined.size := by
        rw [show joined.size = D.size + C.size from attach_size _ _ _]
        omega
      refine ⟨addOr m joined joined.output D.output, addOr_valid joined _ _ jOk jOut dOut', ?_, ?_, ?_⟩
      · simp [addOr, Circuit.size]
      · have extra : (addOr m joined joined.output D.output).size = joined.size + 1 := by
          simp [addOr, Circuit.size]
        rw [extra, show joined.size = D.size + C.size from attach_size _ _ _]
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · intro x
        rw [addOr_eval, show ((joined.wires (List.ofFn x)).getD joined.output false) =
          circuitFun n C (x ∘ place) from attach_eval C D place hc ho x]
        rw [show ((joined.wires (List.ofFn x)).getD D.output false) = circuitFun m D x from
          attach_keeps C D place x D.output dOut, dEval]
        rfl

end PnpResearch.CircuitCopies
