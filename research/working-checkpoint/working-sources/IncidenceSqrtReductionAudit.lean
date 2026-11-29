import PEqualNP.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

namespace PnpResearch.IncidenceDisjointCopies

variable {a b k : ℕ}

/-- Vertex `u` in copy `i` is at offset `i * n` in its own side of the graph. -/
def vertex {n : ℕ} (i : Fin k) (u : Fin n) : Fin (k * n) :=
  finProdFinEquiv (i, u)

theorem vertex_val {n : ℕ} (i : Fin k) (u : Fin n) :
    (vertex i u).val = u.val + n * i.val := rfl

private def edgeEmbedding : (Fin k × (Fin a × Fin b)) ↪ (Fin (k * a) × Fin (k * b)) where
  toFun e := (vertex e.1 e.2.1, vertex e.1 e.2.2)
  inj' := by
    rintro ⟨i, p, l⟩ ⟨j, q, m⟩ h
    have hp : (i, p) = (j, q) := finProdFinEquiv.injective (congrArg Prod.fst h)
    have hl : (i, l) = (j, m) := finProdFinEquiv.injective (congrArg Prod.snd h)
    have hij : i = j := congrArg Prod.fst hp
    have hpq : p = q := congrArg Prod.snd hp
    have hlm : l = m := congrArg Prod.snd hl
    exact Prod.ext hij (Prod.ext hpq hlm)

def copies (k : ℕ) (E : Finset (Fin a × Fin b)) : Finset (Fin (k * a) × Fin (k * b)) :=
  (Finset.univ ×ˢ E).map edgeEmbedding

@[simp]
theorem mem_copies_vertex {E : Finset (Fin a × Fin b)} {i j : Fin k} {p : Fin a} {l : Fin b} :
    (vertex i p, vertex j l) ∈ copies k E ↔ i = j ∧ (p, l) ∈ E := by
  simp only [copies, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨s, u, v⟩, huv, h⟩
    have hp : (s, u) = (i, p) := finProdFinEquiv.injective (congrArg Prod.fst h)
    have hl : (s, v) = (j, l) := finProdFinEquiv.injective (congrArg Prod.snd h)
    have hi : s = i := congrArg Prod.fst hp
    have hj : s = j := congrArg Prod.fst hl
    have hu : u = p := congrArg Prod.snd hp
    have hv : v = l := congrArg Prod.snd hl
    exact ⟨hi.symm.trans hj, by simpa only [hu, hv] using huv⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(i, p, l), h, rfl⟩

theorem mem_copies {E : Finset (Fin a × Fin b)} {p : Fin (k * a)} {l : Fin (k * b)} :
    (p, l) ∈ copies k E ↔
      (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm l).1 ∧
        ((finProdFinEquiv.symm p).2, (finProdFinEquiv.symm l).2) ∈ E := by
  obtain ⟨⟨i, u⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin a ≃ Fin (k * a)).surjective p
  obtain ⟨⟨j, v⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin b ≃ Fin (k * b)).surjective l
  simpa only [vertex, Equiv.symm_apply_apply] using
    (mem_copies_vertex (E := E) (i := i) (j := j) (p := u) (l := v))

theorem card_copies (k : ℕ) (E : Finset (Fin a × Fin b)) : (copies k E).card = k * E.card := by
  simp [copies]

theorem copies_mono (k : ℕ) {M E : Finset (Fin a × Fin b)} (h : M ⊆ E) : copies k M ⊆ copies k E := by
  rintro ⟨p, l⟩ hm
  obtain ⟨hs, he⟩ := mem_copies.mp hm
  exact mem_copies.mpr ⟨hs, h he⟩

theorem exists_edge_iff {E : Finset (Fin a × Fin b)} {F : Fin (k * a) → Fin (k * b) → Prop} :
    (∃ p l, (p, l) ∈ copies k E ∧ F p l) ↔
      ∃ i : Fin k, ∃ p l, (p, l) ∈ E ∧ F (vertex i p) (vertex i l) := by
  constructor
  · rintro ⟨p, l, he, hf⟩
    obtain ⟨⟨i, u⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin a ≃ Fin (k * a)).surjective p
    obtain ⟨⟨j, v⟩, rfl⟩ := (finProdFinEquiv : Fin k × Fin b ≃ Fin (k * b)).surjective l
    obtain ⟨rfl, hu⟩ := mem_copies_vertex.mp he
    exact ⟨i, u, v, hu, hf⟩
  · rintro ⟨i, p, l, he, hf⟩
    exact ⟨vertex i p, vertex i l, mem_copies_vertex.mpr ⟨rfl, he⟩, hf⟩

theorem copies_fourCycleFree (k : ℕ) {E : Finset (Fin a × Fin b)}
    (hE : ∀ (p q : Fin a) (l m : Fin b), p ≠ q → l ≠ m →
      ¬ ((p, l) ∈ E ∧ (p, m) ∈ E ∧ (q, l) ∈ E ∧ (q, m) ∈ E)) :
    ∀ (p q : Fin (k * a)) (l m : Fin (k * b)), p ≠ q → l ≠ m →
      ¬ ((p, l) ∈ copies k E ∧ (p, m) ∈ copies k E ∧ (q, l) ∈ copies k E ∧ (q, m) ∈ copies k E) := by
  rintro p q l m hpq hlm ⟨hpl, hpm, hql, hqm⟩
  obtain ⟨hpl, epl⟩ := mem_copies.mp hpl
  obtain ⟨hpm, epm⟩ := mem_copies.mp hpm
  obtain ⟨hql, eql⟩ := mem_copies.mp hql
  have eqm := (mem_copies.mp hqm).2
  refine hE _ _ _ _ ?_ ?_ ⟨epl, epm, eql, eqm⟩
  · intro he
    exact hpq (finProdFinEquiv.symm.injective (Prod.ext (hpl.trans hql.symm) he))
  · intro he
    exact hlm (finProdFinEquiv.symm.injective (Prod.ext (hpl.symm.trans hpm) he))

theorem copies_matchingLeft (k : ℕ) {M : Finset (Fin a × Fin b)}
    (hM : ∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') :
    ∀ e ∈ copies k M, ∀ e' ∈ copies k M, e.1 = e'.1 → e = e' := by
  rintro ⟨p, l⟩ he ⟨q, m⟩ he' hpq
  change p = q at hpq
  subst q
  obtain ⟨hs, h⟩ := mem_copies.mp he
  obtain ⟨hs', h'⟩ := mem_copies.mp he'
  have hlm : (finProdFinEquiv.symm l).2 = (finProdFinEquiv.symm m).2 :=
    congrArg (fun e : Fin a × Fin b => e.2) (hM _ h _ h' rfl)
  exact Prod.ext rfl (finProdFinEquiv.symm.injective (Prod.ext (hs.symm.trans hs') hlm))

theorem copies_matchingRight (k : ℕ) {M : Finset (Fin a × Fin b)}
    (hM : ∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') :
    ∀ e ∈ copies k M, ∀ e' ∈ copies k M, e.2 = e'.2 → e = e' := by
  rintro ⟨p, l⟩ he ⟨q, m⟩ he' hlm
  change l = m at hlm
  subst m
  obtain ⟨hs, h⟩ := mem_copies.mp he
  obtain ⟨hs', h'⟩ := mem_copies.mp he'
  refine Prod.ext (finProdFinEquiv.symm.injective ?_) rfl
  exact Prod.ext (hs.trans hs'.symm) (congrArg (fun e : Fin a × Fin b => e.1) (hM _ h _ h' rfl))

end PnpResearch.IncidenceDisjointCopies

namespace PnpResearch

/-- A one-unit saving per disjoint copy eventually outweighs a square-root error. -/
theorem sqrtDeficitAmplification (k v : ℕ) :
    ∃ t : ℕ, 0 < t ∧ k * (t * v + 1).sqrt < t := by
  let t := (k + 1)^2 * (v + 1)
  let bound := (k + 1) * (v + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hb : 0 < bound := by dsimp [bound]; positivity
  have square : bound^2 = t * v + t := by dsimp [bound, t]; ring
  have squareLe : t * v + 1 ≤ bound^2 := by rw [square]; omega
  have squareLt : bound^2 < (bound + 1)^2 :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
  have hSqrt : (t * v + 1).sqrt ≤ bound :=
    Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (squareLe.trans_lt squareLt))
  refine ⟨t, ht, (Nat.mul_le_mul_left k hSqrt).trans_lt ?_⟩
  calc
    k * bound < (k + 1) * bound := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) hb
    _ = t := by dsimp [bound, t]; ring

end PnpResearch

namespace PnpResearch.IncidenceSqrtReduction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open PnpResearch.CircuitCopies PnpResearch.IncidenceDisjointCopies

private def edgeTest {a b : ℕ} (E : Finset (Fin a × Fin b)) (x : Fin (a + b) → Bool) : Prop :=
  ∃ p : Fin a, ∃ l : Fin b,
    (p, l) ∈ E ∧ x (Fin.castAdd b p) = true ∧ x (Fin.natAdd a l) = true

private instance {a b : ℕ} (E : Finset (Fin a × Fin b)) (x : Fin (a + b) → Bool) :
    Decidable (edgeTest E x) := by unfold edgeTest; infer_instance

private def placement {a b k : ℕ} (i : Fin k) : Fin (a + b) → Fin (k * a + k * b) :=
  Fin.addCases (fun p => Fin.castAdd (k * b) (vertex i p))
    (fun l => Fin.natAdd (k * a) (vertex i l))

private theorem copied_test {a b k : ℕ} (E : Finset (Fin a × Fin b))
    (x : Fin (k * a + k * b) → Bool) :
    (List.ofFn (placement (a := a) (b := b) (k := k))).any
      (fun embed => decide (edgeTest E (x ∘ embed))) = decide (edgeTest (copies k E) x) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_ofFn, decide_eq_true_eq]
  change (∃ f, (∃ i, placement i = f) ∧ edgeTest E (x ∘ f)) ↔ edgeTest (copies k E) x
  unfold edgeTest
  rw [exists_edge_iff]
  constructor
  · rintro ⟨f, ⟨i, rfl⟩, p, l, he, hp, hl⟩
    exact ⟨i, p, l, he, by simpa [placement, Function.comp_def] using hp,
      by simpa [placement, Function.comp_def] using hl⟩
  · rintro ⟨i, p, l, he, hp, hl⟩
    exact ⟨placement i, ⟨i, rfl⟩, p, l, he, by simpa [placement, Function.comp_def],
      by simpa [placement, Function.comp_def]⟩

/-- The positive statement underlying Desk refute L-meta-4961, with a specified constant. -/
def Bound (k : ℕ) : Prop :=
  ∀ (a b : ℕ) (E M : Finset (Fin a × Fin b)) (C : Circuit),
    (∀ (p q : Fin a) (l m : Fin b), p ≠ q → l ≠ m →
      ¬ ((p, l) ∈ E ∧ (p, m) ∈ E ∧ (q, l) ∈ E ∧ (q, m) ∈ E)) →
    IsAO2 (a + b) C →
    (∀ x : Fin (a + b) → Bool, circuitFun (a + b) C x = decide (edgeTest E x)) →
    M ⊆ E →
    (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') →
    (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') →
    E.card + M.card ≤ C.size + 1 + k * (a + b + 1).sqrt

/-- A uniform square-root loss is equivalent to no loss at all, by disjoint copies. -/
theorem sqrt_bound_iff_exact : (∃ k : ℕ, Bound k) ↔ Bound 0 := by
  constructor
  · rintro ⟨k, global⟩ a b E M C noC4 ao eval incl left right
    by_contra! violation
    have strict : C.size + 1 < E.card + M.card := by simpa using violation
    have cardM := Finset.card_le_card incl
    obtain ⟨⟨p, l⟩, edge⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
    have accepts : circuitFun (a + b) C (fun _ => true) = true := by
      rw [eval, decide_eq_true_eq]
      exact ⟨p, l, edge, rfl, rfl⟩
    have out : C.output < a + b + C.size := by
      by_contra! far
      change (C.wires (List.ofFn fun _ : Fin (a + b) => true)).getD C.output false = true at accepts
      rw [List.getD_eq_default _ _ (by simpa [wires_length] using far)] at accepts
      contradiction
    obtain ⟨t, tpos, tsqrt⟩ := sqrtDeficitAmplification k (a + b)
    let placements := List.ofFn (placement (a := a) (b := b) (k := t))
    have plen : placements.length = t := by simp [placements]
    have nonempty : placements ≠ [] := by
      intro eq
      rw [eq] at plen
      simp at plen
      omega
    obtain ⟨D, da, _, size, deval⟩ := orCopies C ao out placements nonempty
    have dCorrect (x : Fin (t * a + t * b) → Bool) :
        circuitFun (t * a + t * b) D x = decide (edgeTest (copies t E) x) := by
      rw [deval]
      simp only [eval]
      exact copied_test E x
    have counted := global (t * a) (t * b) (copies t E) (copies t M) D
      (copies_fourCycleFree t noC4) da dCorrect (copies_mono t incl)
      (copies_matchingLeft t left) (copies_matchingRight t right)
    rw [plen] at size
    rw [card_copies, card_copies, size, ← Nat.mul_add, ← Nat.mul_add] at counted
    have multiplied := Nat.mul_le_mul_left t (show C.size + 1 + 1 ≤ E.card + M.card by omega)
    rw [Nat.mul_add, Nat.mul_one] at multiplied
    omega
  · intro exactBound
    exact ⟨0, exactBound⟩

/-- A finite counterexample with one saved gate refutes the original uniform bound. -/
theorem refute_of_finite_deficit {a b : ℕ} {E M : Finset (Fin a × Fin b)} {C : Circuit}
    (noC4 : ∀ (p q : Fin a) (l m : Fin b), p ≠ q → l ≠ m →
      ¬ ((p, l) ∈ E ∧ (p, m) ∈ E ∧ (q, l) ∈ E ∧ (q, m) ∈ E))
    (ao : IsAO2 (a + b) C)
    (eval : ∀ x : Fin (a + b) → Bool, circuitFun (a + b) C x = decide (edgeTest E x))
    (incl : M ⊆ E) (left : ∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e')
    (right : ∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e')
    (deficit : C.size + 1 < E.card + M.card) : ¬ (∃ k : ℕ, Bound k) := by
  intro existsBound
  have lower := (sqrt_bound_iff_exact.mp existsBound) a b E M C noC4 ao eval incl left right
  simp at lower
  omega

end PnpResearch.IncidenceSqrtReduction

theorem PnpResearch.L4961DeskMatch : (¬ ∃ k : ℕ, PnpResearch.IncidenceSqrtReduction.Bound k) ↔
  (¬ (∃ (x1 : ℕ), ∀ (x2 x3 : ℕ) (x4 x5 : Finset (Fin x2 × Fin x3)) (x6 : PEqualNP.CircuitLowerBounds.Circuit), (∀ (x7 x8 : Fin x2) (x9 x10 : Fin x3), x7 ≠ x8 → x9 ≠ x10 → ¬((x7, x9) ∈ x4 ∧ (x7, x10) ∈ x4 ∧ (x8, x9) ∈ x4 ∧ (x8, x10) ∈ x4)) → PEqualNP.TopForm.IsAO2 (x2 + x3) x6 → (∀ (x9 : Fin (x2 + x3) → Bool), PEqualNP.MetaComplexity.circuitFun (x2 + x3) x6 x9 = Decidable.decide (∃ (x10 : Fin x2) (x11 : Fin x3), (x10, x11) ∈ x4 ∧ x9 (Fin.castAdd x3 x10) = Bool.true ∧ x9 (Fin.natAdd x2 x11) = Bool.true)) → x5 ⊆ x4 → (∀ x11 ∈ x5, ∀ x13 ∈ x5, x11.1 = x13.1 → x11 = x13) → (∀ x12 ∈ x5, ∀ x14 ∈ x5, x12.2 = x14.2 → x12 = x14) → x4.card + x5.card ≤ x6.size + (1 : ℕ) + x1 * (x2 + x3 + (1 : ℕ)).sqrt)) := by rfl

#print axioms PnpResearch.IncidenceSqrtReduction.sqrt_bound_iff_exact
#print axioms PnpResearch.IncidenceSqrtReduction.refute_of_finite_deficit
#print axioms PnpResearch.L4961DeskMatch
