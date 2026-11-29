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

#print axioms AndCountCover.separateRead
#print axioms AndCountCover.readsOfSharedSide
