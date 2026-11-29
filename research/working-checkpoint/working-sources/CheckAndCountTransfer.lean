import PEqualNP.Defs


namespace AndCountCover

open PEqualNP.AndCount AndCountCircuit

private theorem sideCongr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k))
    (i : Fin k) (v w : Fin k → Bool) (agree : ∀ j < i, v j = w j) :
    sideTrue U B F i v = sideTrue U B F i w := by
  unfold sideTrue
  apply decide_eq_decide.mpr
  constructor
  · rintro (h | ⟨j, hj, earlier, hit⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, earlier, (agree j earlier).symm.trans hit⟩
  · rintro (h | ⟨j, hj, earlier, hit⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, earlier, (agree j earlier).trans hit⟩

private theorem fuelAgree {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (d e : ℕ) (i : Fin C.size), i.val < d → i.val < e →
      C.gateValFuel U d i = C.gateValFuel U e i := by
  intro d
  induction d with
  | zero => omega
  | succ d ih =>
    intro e i hd he
    cases e with
    | zero => omega
    | succ e =>
      have agree : ∀ j : Fin C.size, j < i → C.gateValFuel U d j = C.gateValFuel U e j := by
        intro j earlier
        exact ih e j (by omega) (by omega)
      simp only [gateValFuel]
      rw [sideCongr U _ _ i _ _ agree, sideCongr U _ _ i _ _ agree]

theorem gateEquation {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have full : C.gateVal U i = C.gateValFuel U (i.val + 1) i :=
    fuelAgree C U C.size (i.val + 1) i i.isLt (Nat.lt_succ_self _)
  have agree : ∀ j : Fin C.size, j < i → C.gateValFuel U i.val j = C.gateVal U j :=
    fun j earlier => fuelAgree C U i.val C.size j earlier j.isLt
  rw [full, gateValFuel, sideCongr U _ _ i _ _ agree, sideCongr U _ _ i _ _ agree]

theorem distinguishInput {n : ℕ} (C : AndCountCircuit n) (empty : C.outVars = ∅)
    (p q : Fin n) (U : Finset (Fin n)) (present : q ∈ U)
    (essential : C.eval (insert p U) ≠ C.eval U) :
    ∃ i, (p ∈ C.leftVars i ∧ q ∉ C.leftVars i) ∨ (p ∈ C.rightVars i ∧ q ∉ C.rightVars i) := by
  by_contra absent
  have equal (i : Fin C.size) : C.gateVal (insert p U) i = C.gateVal U i := by
    refine (wellFounded_lt (α := Fin C.size)).induction
      (C := fun j => C.gateVal (insert p U) j = C.gateVal U j) i ?_
    intro i ih
    have evalSide (B : Finset (Fin n)) (F : Finset (Fin C.size)) (contained : p ∈ B → q ∈ B) :
        sideTrue (insert p U) B F i (C.gateVal (insert p U)) = sideTrue U B F i (C.gateVal U) := by
      rw [sideCongr (insert p U) B F i _ _ ih]
      unfold sideTrue
      apply decide_eq_decide.mpr
      constructor
      · rintro (⟨v, hv, member⟩ | gates)
        · rcases Finset.mem_insert.mp member with rfl | old
          · exact Or.inl ⟨q, contained hv, present⟩
          · exact Or.inl ⟨v, hv, old⟩
        · exact Or.inr gates
      · rintro (⟨v, hv, member⟩ | gates)
        · exact Or.inl ⟨v, hv, Finset.mem_insert_of_mem member⟩
        · exact Or.inr gates
    have left : p ∈ C.leftVars i → q ∈ C.leftVars i := by
      intro hp
      by_contra hq
      exact absent ⟨i, Or.inl ⟨hp, hq⟩⟩
    have right : p ∈ C.rightVars i → q ∈ C.rightVars i := by
      intro hp
      by_contra hq
      exact absent ⟨i, Or.inr ⟨hp, hq⟩⟩
    rw [gateEquation C (insert p U) i, gateEquation C U i, evalSide _ _ left, evalSide _ _ right]
  exact essential (by simp [eval, empty, equal])

theorem separateRead {n : ℕ} (C : AndCountCircuit n) (G : SimpleGraph (Fin n))
    (computes : C.Computes G) (empty : C.outVars = ∅) {p q w : Fin n}
    (adjacent : G.Adj p w) (miss : ¬ G.Adj q w) :
    ∃ i, (p ∈ C.leftVars i ∧ q ∉ C.leftVars i) ∨ (p ∈ C.rightVars i ∧ q ∉ C.rightVars i) := by
  apply distinguishInput C empty p q {q, w} (by simp)
  intro equal
  have on := (computes (insert p {q,w})).mpr ⟨p, by simp, w, by simp, adjacent⟩
  rw [equal] at on
  obtain ⟨a, ha, b, hb, edge⟩ := (computes {q,w}).mp on
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact G.loopless.irrefl _ edge
  · exact miss edge
  · exact miss edge.symm
  · exact G.loopless.irrefl _ edge

theorem readsOfSharedSide {n : ℕ} (C : AndCountCircuit n) (G : SimpleGraph (Fin n))
    (computes : C.Computes G) (empty : C.outVars = ∅)
    (separate : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    {p q w : Fin n} (adjacent : G.Adj p w) (miss : ¬ G.Adj q w) (i : Fin C.size)
    (shared : (p ∈ C.leftVars i ∧ q ∈ C.leftVars i) ∨ (p ∈ C.rightVars i ∧ q ∈ C.rightVars i)) :
    2 ≤ {j : Fin C.size | p ∈ C.leftVars j ∨ p ∈ C.rightVars j}.ncard := by
  obtain ⟨j, other⟩ := separateRead C G computes empty adjacent miss
  have distinct : i ≠ j := by
    rintro rfl
    rcases shared with ⟨hl, ql⟩ | ⟨hr, qr⟩ <;> rcases other with ⟨jl, nq⟩ | ⟨jr, nq⟩
    · exact nq ql
    · exact Finset.disjoint_left.mp (separate i) hl jr
    · exact Finset.disjoint_left.mp (separate i) jl hr
    · exact nq qr
  let reads := Finset.univ.filter fun g : Fin C.size => p ∈ C.leftVars g ∨ p ∈ C.rightVars g
  have found : ({i, j} : Finset (Fin C.size)) ⊆ reads := by
    intro k mem
    rcases Finset.mem_insert.mp mem with rfl | eq
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, shared.imp And.left And.left⟩
    · rw [Finset.mem_singleton.mp eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, other.imp And.left And.left⟩
  have repr : {g : Fin C.size | p ∈ C.leftVars g ∨ p ∈ C.rightVars g} = ↑reads := by
    ext g
    simp [reads]
  rw [repr, Set.ncard_coe_finset, ← Finset.card_pair distinct]
  exact Finset.card_le_card found

end AndCountCover

namespace AndCountTransfer

open PEqualNP.AndCount AndCountCircuit

def bareVars {n : ℕ} (C : AndCountCircuit n) (i : Fin C.size) (left : Bool) : Finset (Fin n) :=
  if left then C.leftVars i else C.rightVars i

def sources {n : ℕ} (C : AndCountCircuit n) (i : Fin C.size) (left : Bool) : Finset (Fin C.size) :=
  if left then C.leftGates i else C.rightGates i

def sideValue {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) (left : Bool) : Bool :=
  sideTrue U (bareVars C i left) (sources C i left) i (C.gateVal U)

private theorem onBoth {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = true ↔ ∀ left, sideValue C U i left = true := by
  rw [AndCountCover.gateEquation C U i, Bool.and_eq_true]
  constructor
  · intro h left
    cases left
    · exact h.2
    · exact h.1
  · intro h
    exact ⟨h true, h false⟩

theorem directlyOn {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size)
    (reads : ∀ left, ∃ v ∈ bareVars C i left, v ∈ U) : C.gateVal U i = true := by
  apply (onBoth C U i).mpr
  intro left
  exact decide_eq_true (Or.inl (reads left))

private theorem sideTransfer {n : ℕ} {C : AndCountCircuit n} {U W : Finset (Fin n)}
    {i : Fin C.size} {left : Bool}
    (bare : ∀ v ∈ bareVars C i left, v ∈ U → v ∈ W)
    (previous : ∀ k < i, C.gateVal U k = true → C.gateVal W k = true) :
    sideValue C U i left = true → sideValue C W i left = true := by
  simp only [sideValue, sideTrue, decide_eq_true_eq]
  rintro (⟨v, hv, mem⟩ | ⟨k, read, earlier, on⟩)
  · exact Or.inl ⟨v, hv, bare v hv mem⟩
  · exact Or.inr ⟨k, read, earlier, previous k earlier on⟩

theorem gatesBefore {n : ℕ} (C : AndCountCircuit n) (U W : Finset (Fin n)) (bound : ℕ)
    (step : ∀ i : Fin C.size, i.val < bound →
      (C.gateVal U i = true → C.gateVal W i = true) ∨
      ∀ left v, v ∈ bareVars C i left → v ∈ U → v ∈ W) :
    ∀ i : Fin C.size, i.val < bound → C.gateVal U i = true → C.gateVal W i = true := by
  intro i
  refine (wellFounded_lt (α := Fin C.size)).induction
    (C := fun j => j.val < bound → C.gateVal U j = true → C.gateVal W j = true) i ?_
  intro i ih less hot
  rcases step i less with known | bare
  · exact known hot
  · apply (onBoth C W i).mpr
    intro left
    exact sideTransfer (bare left) (fun k earlier => ih k earlier (earlier.trans less))
      ((onBoth C U i).mp hot left)

theorem outputFromTwo {n : ℕ} (C : AndCountCircuit n) (empty : C.outVars = ∅)
    (U W : Finset (Fin n)) (i k : Fin C.size)
    (only : ∀ j, j ≠ i → j ≠ k → ∀ left v, v ∈ bareVars C j left → v ∉ U)
    (a : C.gateVal U i = true → C.gateVal W i = true)
    (b : C.gateVal U k = true → C.gateVal W k = true)
    (on : C.eval U = true) : C.eval W = true := by
  have step (j : Fin C.size) (_ : j.val < C.size) :
      (C.gateVal U j = true → C.gateVal W j = true) ∨
      ∀ left v, v ∈ bareVars C j left → v ∈ U → v ∈ W := by
    by_cases same : j = i
    · subst j
      exact Or.inl a
    by_cases same' : j = k
    · subst j
      exact Or.inl b
    exact Or.inr fun left v hv inU => (only j same same' left v hv inU).elim
  simp only [eval, empty, Finset.notMem_empty, false_and, exists_false, false_or, decide_eq_true_eq] at on ⊢
  obtain ⟨j, read, hot⟩ := on
  exact ⟨j, read, gatesBefore C U W C.size step j j.isLt hot⟩

private theorem noneAtEmpty {n : ℕ} (C : AndCountCircuit n) (i : Fin C.size) :
    C.gateVal ∅ i = false := by
  have off (d : ℕ) : ∀ j : Fin C.size, C.gateValFuel ∅ d j = false := by
    induction d with
    | zero => intro j; rfl
    | succ d ih => intro j; simp [gateValFuel, sideTrue, ih]
  exact off _ i

set_option maxHeartbeats 1000000 in
theorem forcedOperand {n : ℕ} (C : AndCountCircuit n) (empty : C.outVars = ∅)
    (U W : Finset (Fin n)) (i k : Fin C.size) (side : Bool)
    (only : ∀ j, j ≠ i → j ≠ k → ∀ left v, v ∈ bareVars C j left → v ∉ U)
    (silent : ∀ v ∈ bareVars C i side, v ∉ U)
    (positive : C.eval U = true) (negative : C.eval W = false) (cross : C.gateVal W k = true) :
    C.gateVal U i = true ∧ k < i ∧
      ∀ X, C.gateVal X k = true → sideValue C X i side = true := by
  have on : C.gateVal U i = true := by
    by_contra off
    have yes := outputFromTwo C empty U W i k only (fun h => (off h).elim) (fun _ => cross) positive
    rw [negative] at yes
    contradiction
  have operand := (onBoth C U i).mp on side
  have blocked (X : Finset (Fin n)) (backup : k < i → C.gateVal X k = true) :
      sideValue C X i side = true := by
    have step (j : Fin C.size) (early : j.val < i.val) :
        (C.gateVal U j = true → C.gateVal X j = true) ∨
        ∀ left v, v ∈ bareVars C j left → v ∈ U → v ∈ X := by
      by_cases eq : j = k
      · subst j
        exact Or.inl (fun _ => backup early)
      exact Or.inr (fun left v hv inU => (only j (ne_of_lt early) eq left v hv inU).elim)
    exact sideTransfer (fun v hv inU => (silent v hv inU).elim)
      (gatesBefore C U X i.val step) operand
  have earlier : k < i := by
    by_contra h
    have impossible := blocked ∅ (fun lt => (h lt).elim)
    simp [sideValue, sideTrue, noneAtEmpty] at impossible
  exact ⟨on, earlier, fun X hx => blocked X (fun _ => hx)⟩

private theorem gateMono {n : ℕ} (C : AndCountCircuit n) {U W : Finset (Fin n)}
    (sub : U ⊆ W) (i : Fin C.size) : C.gateVal U i = true → C.gateVal W i = true :=
  gatesBefore C U W C.size (fun _ _ => Or.inr (fun _ _ _ hit => sub hit)) i i.isLt

private theorem falseOnIndependentSides {n : ℕ} (C : AndCountCircuit n) (G : SimpleGraph (Fin n))
    (computes : C.Computes G) (color : Fin n → Bool)
    (bipartite : ∀ v w, G.Adj v w → color v ≠ color w)
    (P L : Finset (Fin n)) (points : ∀ v ∈ P, color v = true) (lines : ∀ w ∈ L, color w = false)
    (miss : ∀ v ∈ P, ∀ w ∈ L, ¬ G.Adj v w) : C.eval (P ∪ L) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨v,hv,w,hw,adj⟩ := (computes _).mp h
  rcases Finset.mem_union.mp hv with hp | hl <;> rcases Finset.mem_union.mp hw with hq | hk
  · exact (bipartite v w adj) ((points v hp).trans (points w hq).symm)
  · exact miss v hp w hk adj
  · exact miss w hq v hl adj.symm
  · exact (bipartite v w adj) ((lines v hl).trans (lines w hk).symm)

set_option maxHeartbeats 2000000 in
theorem rectangleForSharedGate {n : ℕ} (C : AndCountCircuit n) (G : SimpleGraph (Fin n))
    (computes : C.Computes G) (empty : C.outVars = ∅) (color : Fin n → Bool)
    (bipartite : ∀ v w, G.Adj v w → color v ≠ color w)
    (A B P Q R S : Finset (Fin n)) (i k h : Fin C.size)
    (onlyA : ∀ j, j ≠ i → j ≠ k → ∀ left v, v ∈ bareVars C j left → v ∉ A)
    (onlyB : ∀ j, j ≠ i → j ≠ h → ∀ left v, v ∈ bareVars C j left → v ∉ B)
    (silentA : ∀ v ∈ bareVars C i false, v ∉ A) (silentB : ∀ v ∈ bareVars C i true, v ∉ B)
    (onA : C.eval A = true) (onB : C.eval B = true)
    (points : ∀ v ∈ P ∪ R, color v = true) (lines : ∀ w ∈ Q ∪ S, color w = false)
    (missA : ∀ v ∈ P, ∀ w ∈ Q, ¬ G.Adj v w) (missB : ∀ v ∈ R, ∀ w ∈ S, ¬ G.Adj v w)
    (crossA : ∀ v ∈ P, ∀ w ∈ Q, C.gateVal {v,w} k = true)
    (crossB : ∀ v ∈ R, ∀ w ∈ S, C.gateVal {v,w} h = true) :
    (∀ v ∈ P, ∀ w ∈ S, G.Adj v w) ∨ (∀ v ∈ R, ∀ w ∈ Q, G.Adj v w) := by
  by_contra! both
  obtain ⟨⟨p,hp,s,hs,noPS⟩,⟨r,hr,q,hq,noRQ⟩⟩ := both
  have pp := points p (Finset.mem_union_left _ hp)
  have pq := lines q (Finset.mem_union_left _ hq)
  have pr := points r (Finset.mem_union_right _ hr)
  have ps := lines s (Finset.mem_union_right _ hs)
  have offPQ : C.eval {p,q} = false := by
    rw [← Finset.singleton_union p {q}]
    apply falseOnIndependentSides C G computes color bipartite {p} {q}
    · simpa using pp
    · simpa using pq
    · simpa using missA p hp q hq
  have offRS : C.eval {r,s} = false := by
    rw [← Finset.singleton_union r {s}]
    apply falseOnIndependentSides C G computes color bipartite {r} {s}
    · simpa using pr
    · simpa using ps
    · simpa using missB r hr s hs
  have forceR := (forcedOperand C empty A {p,q} i k false onlyA silentA onA offPQ (crossA p hp q hq)).2.2
  have forceL := (forcedOperand C empty B {r,s} i h true onlyB silentB onB offRS (crossB r hr s hs)).2.2
  let U : Finset (Fin n) := {p,r} ∪ {q,s}
  have off : C.eval U = false := by
    apply falseOnIndependentSides C G computes color bipartite {p,r} {q,s}
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    · intro v hv w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact missA _ hp _ hq
      · exact noPS
      · exact noRQ
      · exact missB _ hr _ hs
  have kOn : C.gateVal U k = true := gateMono C (by simp [U]) k (crossA p hp q hq)
  have hOn : C.gateVal U h = true := gateMono C (by simp [U]) h (crossB r hr s hs)
  have iOn : C.gateVal U i = true := (onBoth C U i).mpr (fun b => by
    cases b
    · exact forceR U kOn
    · exact forceL U hOn)
  have output := outputFromTwo C empty A U i k onlyA (fun _ => iOn) (fun _ => kOn) onA
  rw [off] at output
  contradiction

end AndCountTransfer

#print axioms AndCountTransfer.forcedOperand
#print axioms AndCountTransfer.rectangleForSharedGate
