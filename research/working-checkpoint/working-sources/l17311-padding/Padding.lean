import PEqualNP.Defs

namespace PnpResearch.L17311Padding

open PEqualNP.AndCount AndCountCircuit

-- Specializes the `snocCircuit` construction in the accepted L_meta_9051.
private def appendUnused {n : ℕ} (C : AndCountCircuit n) (A B : Finset (Fin n)) :
    AndCountCircuit n where
  size := C.size + 1
  leftVars := Fin.lastCases A C.leftVars
  rightVars := Fin.lastCases B C.rightVars
  leftGates := Fin.lastCases ∅ (fun i => (C.leftGates i).map Fin.castSuccEmb)
  rightGates := Fin.lastCases ∅ (fun i => (C.rightGates i).map Fin.castSuccEmb)
  outVars := C.outVars
  outGates := C.outGates.map Fin.castSuccEmb

private theorem append_wellFormed {n : ℕ} (C : AndCountCircuit n)
    (A B : Finset (Fin n)) (wf : C.WellFormed) : (appendUnused C A B).WellFormed := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · constructor <;> intro k hk <;>
      simp only [appendUnused, Fin.lastCases_last] at hk <;>
      exact (Finset.notMem_empty k hk).elim
  · have earlier (F : Finset (Fin C.size)) (h : ∀ k ∈ F, k < i) :
        ∀ k ∈ F.map Fin.castSuccEmb, k < i.castSucc := by
      intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hk
      exact h a ha
    simpa [appendUnused] using ⟨earlier _ (wf i).1, earlier _ (wf i).2⟩

private theorem append_disjoint {n : ℕ} (C : AndCountCircuit n)
    (A B : Finset (Fin n)) (h : Disjoint A B)
    (disjoint : ∀ j, Disjoint (C.leftVars j) (C.rightVars j)) :
    ∀ j, Disjoint ((appendUnused C A B).leftVars j) ((appendUnused C A B).rightVars j) := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa [appendUnused] using h
  · simpa [appendUnused] using disjoint i

private theorem append_fuel {n : ℕ} (C : AndCountCircuit n) (A B U : Finset (Fin n))
    (d : ℕ) (i : Fin C.size) :
    (appendUnused C A B).gateValFuel U d i.castSucc = C.gateValFuel U d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    have side (V : Finset (Fin n)) (F : Finset (Fin C.size)) :
        sideTrue U V (F.map Fin.castSuccEmb) i.castSucc ((appendUnused C A B).gateValFuel U d) =
        sideTrue U V F i (C.gateValFuel U d) := by
      simp only [sideTrue, decide_eq_decide]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨j, hj, early, on⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
        exact ⟨k, hk, early, (ih k).symm.trans on⟩
      · rintro ⟨k, hk, early, on⟩
        exact ⟨k.castSucc, Finset.mem_map.mpr ⟨k, hk, rfl⟩, early, (ih k).trans on⟩
    simp only [gateValFuel, appendUnused, Fin.lastCases_castSucc] at *
    rw [side, side]

private theorem fuel_succ {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (d : ℕ) (i : Fin C.size) (hi : i.val < d) :
    C.gateValFuel U (d + 1) i = C.gateValFuel U d i := by
  induction d generalizing i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ d ih =>
    have side (V : Finset (Fin n)) (F : Finset (Fin C.size)) :
        sideTrue U V F i (C.gateValFuel U (d + 1)) = sideTrue U V F i (C.gateValFuel U d) := by
      simp only [sideTrue, decide_eq_decide]
      refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj => ?_)
      rw [ih j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi))]
    change (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U (d + 1)) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U (d + 1))) =
      (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateValFuel U d) &&
        sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateValFuel U d))
    rw [side, side]

private theorem append_gateVal {n : ℕ} (C : AndCountCircuit n) (A B U : Finset (Fin n))
    (i : Fin C.size) : (appendUnused C A B).gateVal U i.castSucc = C.gateVal U i :=
  (append_fuel C A B U (C.size + 1) i).trans (fuel_succ C U C.size i i.isLt)

private theorem append_eval {n : ℕ} (C : AndCountCircuit n) (A B U : Finset (Fin n)) :
    (appendUnused C A B).eval U = C.eval U := by
  rw [Bool.eq_iff_iff]
  simp only [eval, decide_eq_true_eq]
  change ((∃ v ∈ C.outVars, v ∈ U) ∨
    ∃ j ∈ C.outGates.map Fin.castSuccEmb, (appendUnused C A B).gateVal U j = true) ↔
    (∃ v ∈ C.outVars, v ∈ U) ∨ ∃ j ∈ C.outGates, C.gateVal U j = true
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨j, hj, on⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨k, hk, (append_gateVal C A B U k).symm.trans on⟩
  · rintro ⟨k, hk, on⟩
    exact ⟨k.castSucc, Finset.mem_map.mpr ⟨k, hk, rfl⟩, (append_gateVal C A B U k).trans on⟩

private def readers {n : ℕ} (C : AndCountCircuit n) (v : Fin n) : Finset (Fin C.size) :=
  Finset.univ.filter fun i => v ∈ C.leftVars i ∨ v ∈ C.rightVars i

private theorem readers_mem {n : ℕ} (C : AndCountCircuit n) (v : Fin n) (i : Fin C.size) :
    i ∈ readers C v ↔ v ∈ C.leftVars i ∨ v ∈ C.rightVars i := by
  simp [readers]

private theorem append_readers {n : ℕ} (C : AndCountCircuit n) (A B : Finset (Fin n))
    (u v : Fin n) :
    (readers (appendUnused C A B) u ∪ readers (appendUnused C A B) v).card ≤
      (readers C u ∪ readers C v).card + 1 := by
  let old := (readers C u ∪ readers C v).map Fin.castSuccEmb
  have incl : readers (appendUnused C A B) u ∪ readers (appendUnused C A B) v ⊆
      insert (Fin.last C.size) old := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact fun _ => Finset.mem_insert_self _ _
    · intro hj
      apply Finset.mem_insert_of_mem
      refine Finset.mem_map.mpr ⟨i, ?_, rfl⟩
      have project (w : Fin n) (h : i.castSucc ∈ readers (appendUnused C A B) w) :
          i ∈ readers C w := by
        have raw := (readers_mem (appendUnused C A B) w i.castSucc).mp h
        exact (readers_mem C w i).mpr (by simpa [appendUnused] using raw)
      exact Finset.mem_union.mpr ((Finset.mem_union.mp hj).imp (project u) (project v))
  have card := Finset.card_insert_le (Fin.last C.size) old
  have old_card : old.card = (readers C u ∪ readers C v).card := Finset.card_map _
  rw [old_card] at card
  exact (Finset.card_le_card incl).trans card

private theorem readers_ncard {n : ℕ} (C : AndCountCircuit n) (v : Fin n) :
    (readers C v).card = {i : Fin C.size | v ∈ C.leftVars i ∨ v ∈ C.rightVars i}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [readers]

private theorem pair_readers_ncard {n : ℕ} (C : AndCountCircuit n) (u v : Fin n) :
    (readers C u ∪ readers C v).card =
      {i : Fin C.size | u ∈ C.leftVars i ∨ u ∈ C.rightVars i ∨
        v ∈ C.leftVars i ∨ v ∈ C.rightVars i}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [readers, or_assoc]

/-- Desk L-meta-17311. -/
abbrev Statement17311 : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) =>
    ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧
      (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)];
  ∀ (x2 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)),
    x2.WellFormed → x2.Computes x1 → x2.outVars = ∅ →
    (∀ (x6 : Fin x2.size), Disjoint (x2.leftVars x6) (x2.rightVars x6)) →
    x2.size = (20 : ℕ) →
    have x8 : Fin (42 : ℕ) → Finset (Fin x2.size) := fun (x8 : Fin (42 : ℕ)) =>
      {x9 : Fin x2.size | x8 ∈ x2.leftVars x9 ∨ x8 ∈ x2.rightVars x9};
    (∀ (x9 : Fin (42 : ℕ)), (x8 x9).card ≤ (4 : ℕ)) →
    (∀ (x10 x11 : Fin (42 : ℕ)), ↑x10 < (21 : ℕ) → (21 : ℕ) ≤ ↑x11 →
      ¬x1.Adj x10 x11 → (x8 x10 ∪ x8 x11).card ≤ (6 : ℕ)) →
    have x11 : Fin x2.size → Fin (42 : ℕ) → Fin (42 : ℕ) → Prop :=
      fun (x11 : Fin x2.size) (x12 x13 : Fin (42 : ℕ)) =>
        x12 ∈ x2.leftVars x11 ∧ x13 ∈ x2.rightVars x11 ∨
          x13 ∈ x2.leftVars x11 ∧ x12 ∈ x2.rightVars x11;
    (∃ (x12 : Fin x2.size), x11 x12 (0 : Fin (42 : ℕ)) (21 : Fin (42 : ℕ)) ∧
      x11 x12 (2 : Fin (42 : ℕ)) (23 : Fin (42 : ℕ))) → False

/-- Desk L-meta-5060. -/
abbrev Statement5060 : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) =>
    ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧
      (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)];
  ∀ (x2 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)),
    x2.WellFormed → x2.Computes x1 → x2.outVars = ∅ →
    (∀ (x6 : Fin x2.size) (x7 : Fin (42 : ℕ)), x2.gateVal {x7} x6 = Bool.false) →
    (∀ (x7 : Fin x2.size), Disjoint (x2.leftVars x7) (x2.rightVars x7)) →
    x2.size = (19 : ℕ) →
    (∀ (x9 : Fin (42 : ℕ)),
      {x10 : Fin x2.size | x9 ∈ x2.leftVars x10 ∨ x9 ∈ x2.rightVars x10}.ncard ≤ (3 : ℕ)) →
    (∀ (x10 x11 : Fin (42 : ℕ)), ↑x10 < (21 : ℕ) → (21 : ℕ) ≤ ↑x11 → ¬x1.Adj x10 x11 →
      {x15 : Fin x2.size | x10 ∈ x2.leftVars x15 ∨ x10 ∈ x2.rightVars x15 ∨
        x11 ∈ x2.leftVars x15 ∨ x11 ∈ x2.rightVars x15}.ncard ≤ (5 : ℕ)) → False

/-- A counterexample to L-meta-5060 can be padded with a single unused gate. -/
theorem L17311_implies_L5060 : Statement17311 → Statement5060 := by
  intro excludes
  dsimp only [Statement17311] at excludes
  dsimp only [Statement5060]
  intro C wf comp out _ disjoint size degree pair
  let A : Finset (Fin 42) := {0, 2}
  let B : Finset (Fin 42) := {21, 23}
  let D := appendUnused C A B
  have compD : D.Computes (SimpleGraph.fromRel fun (p l : Fin 42) =>
      p.val < 21 ∧ 21 ≤ l.val ∧ (l.val + 21 - p.val) % 21 ∈ ([0, 5, 7, 17, 20] : List ℕ)) := by
    intro U
    rw [show D.eval U = C.eval U from append_eval C A B U]
    exact comp U
  have sizeD : D.size = 20 := by change C.size + 1 = 20; rw [size]
  refine excludes D (append_wellFormed C A B wf) compD out
    (append_disjoint C A B (by decide) disjoint) sizeD ?_ ?_ ?_
  · intro v
    have added := append_readers C A B v v
    rw [Finset.union_self, Finset.union_self, readers_ncard C v] at added
    exact added.trans (Nat.add_le_add_right (degree v) 1)
  · intro u v hu hv miss
    have added := append_readers C A B u v
    rw [pair_readers_ncard C u v] at added
    exact added.trans (Nat.add_le_add_right (pair u v hu hv miss) 1)
  · refine ⟨Fin.last C.size, Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;>
      simp [D, appendUnused, A, B]

end PnpResearch.L17311Padding

#print axioms PnpResearch.L17311Padding.L17311_implies_L5060
