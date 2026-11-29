namespace PlaneMixedReadBounds

open PEqualNP.AndCount PlaneCoverReadSets

private theorem neighborMissedByOpposite {p q : Fin 42} (opposite : planeColor p ≠ planeColor q) :
    ∃ w, planeGraph.Adj p w ∧ ¬ planeGraph.Adj q w := by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [planeDegree]; decide :
    0 < (neighbors planeGraph.Adj p).card)
  have near := (Finset.mem_filter.mp hw).2
  have colors := planeBipartite p w near
  have same : planeColor q = planeColor w := by
    cases hp : planeColor p <;> cases hq : planeColor q <;> cases hw : planeColor w <;> simp_all
  exact ⟨w, near, fun e => planeBipartite q w e same⟩

def side (C : AndCountCircuit 42) : Fin C.size × Bool → Finset (Fin 42) :=
  operand C.leftVars C.rightVars

theorem twiceOnMixedSide (C : AndCountCircuit 42) (computes : C.Computes planeGraph)
    (empty : C.outVars = ∅) (separate : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (j : Fin C.size × Bool) {p q : Fin 42} (opposite : planeColor p ≠ planeColor q)
    (hp : p ∈ side C j) (hq : q ∈ side C j) :
    2 ≤ {i : Fin C.size | p ∈ C.leftVars i ∨ p ∈ C.rightVars i}.ncard := by
  obtain ⟨w, edge, miss⟩ := neighborMissedByOpposite opposite
  apply AndCountCover.readsOfSharedSide C planeGraph computes empty separate edge miss j.1
  obtain ⟨i, b⟩ := j
  cases b
  · exact Or.inr ⟨by simpa [side, operand] using hp, by simpa [side, operand] using hq⟩
  · exact Or.inl ⟨by simpa [side, operand] using hp, by simpa [side, operand] using hq⟩

set_option maxHeartbeats 1000000 in
theorem secondSideAtTwoReads (C : AndCountCircuit 42) (computes : C.Computes planeGraph)
    (empty : C.outVars = ∅) (separate : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (j : Fin C.size × Bool) {p q : Fin 42} (opposite : planeColor p ≠ planeColor q)
    (pair : side C j = {p, q})
    (count : {i : Fin C.size | p ∈ C.leftVars i ∨ p ∈ C.rightVars i}.ncard = 2) :
    ∃ k ≠ j, p ∈ side C k ∧ side C k ⊆ insert p (neighbors planeGraph.Adj q) := by
  let adjacent := planeGraph.Adj
  have symmetric : Std.Symm adjacent := ⟨fun _ _ e => e.symm⟩
  have repr : RealizesCovers adjacent (side C) :=
    operandsRealize C.leftVars C.rightVars
      (fun T min => PEqualNP.Outside.L_meta_8097 42 C planeGraph computes empty T min.1 min.2)
  obtain ⟨k, hasP, pure⟩ := pureSide adjacent planeColor symmetric planeBipartite (by decide)
    planeDegree planeThin (side C) repr p
  have hasQ : q ∈ side C j := by simp [pair]
  have qOut : q ∉ colorClass planeColor (planeColor p) := by
    simpa [colorClass] using opposite.symm
  have different : k ≠ j := fun eq => qOut (pure (eq.symm ▸ hasQ))
  let read := Reads (side C) p
  have card : read.card = 2 := (operandReads separate p).trans count
  have setEq : ({k, j} : Finset (Fin C.size × Bool)) = read := by
    apply Finset.eq_of_subset_of_card_le
    · intro i mem
      rcases Finset.mem_insert.mp mem with rfl | eq
      · simp [read, Reads, hasP]
      · rw [Finset.mem_singleton.mp eq]
        simp [read, Reads, pair]
    · rw [Finset.card_pair different, card]
  have contains (w : Fin 42) (near : adjacent p w) :
      side C k ⊆ sideCover adjacent planeColor (planeColor q) {q, w} := by
    have cw : planeColor w = planeColor q := by
      have hw := planeBipartite p w near
      cases hp : planeColor p <;> cases hq : planeColor q <;> cases hc : planeColor w <;> simp_all
    have colors : ({q, w} : Finset (Fin 42)) ⊆ colorClass planeColor (planeColor q) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | singleton
      · simp [colorClass]
      · rw [Finset.mem_singleton.mp singleton]
        simp [colorClass, cw]
    have small : ({q, w} : Finset (Fin 42)).card < 5 := Finset.card_le_two.trans_lt (by decide)
    have min := smallSideCover adjacent planeColor symmetric planeBipartite planeDegree planeThin
      (planeColor q) {q, w} colors small
    have hp : p ∈ sideCover adjacent planeColor (planeColor q) {q, w} :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, by simp,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, near.symm⟩⟩)
    have hq : q ∉ sideCover adjacent planeColor (planeColor q) {q, w} := by
      intro mem
      rcases Finset.mem_union.mp mem with same | differentColor
      · exact (Finset.mem_sdiff.mp same).2 (by simp)
      · obtain ⟨v, hv, hit⟩ := Finset.mem_biUnion.mp differentColor
        exact planeBipartite v q (Finset.mem_filter.mp hit).2 (Finset.mem_filter.mp (colors hv)).2
    obtain ⟨i, hi, subset⟩ := repr _ min p hp
    have used : i ∈ read := by simp [read, Reads, hi]
    rw [← setEq] at used
    rcases Finset.mem_insert.mp used with rfl | eq
    · exact subset
    · exact (hq (subset ((Finset.mem_singleton.mp eq).symm ▸ hasQ))).elim
  refine ⟨k, different, hasP, ?_⟩
  intro x hx
  by_cases eq : x = p
  · exact Finset.mem_insert.mpr (Or.inl eq)
  apply Finset.mem_insert.mpr
  right
  by_contra out
  have always (w : Fin 42) (hw : w ∈ neighbors adjacent p) : w ∈ neighbors adjacent x := by
    have near := (Finset.mem_filter.mp hw).2
    rcases Finset.mem_union.mp (contains w near hx) with same | halo
    · exact (opposite ((Finset.mem_filter.mp (pure hx)).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp same).1).2)).elim
    · obtain ⟨v, hv, incident⟩ := Finset.mem_biUnion.mp halo
      rcases Finset.mem_insert.mp hv with rfl | hmem
      · exact (out incident).elim
      · have vw := Finset.mem_singleton.mp hmem
        subst v
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp incident).2.symm⟩
  have includes : neighbors adjacent p ⊆ neighbors adjacent p ∩ neighbors adjacent x :=
    fun w hw => Finset.mem_inter.mpr ⟨hw, always w hw⟩
  have le := (Finset.card_le_card includes).trans (planeThin p x (Ne.symm eq))
  rw [planeDegree] at le
  omega

set_option maxHeartbeats 4000000 in
theorem fourMixedSides (C : AndCountCircuit 42) (computes : C.Computes planeGraph)
    (empty : C.outVars = ∅) (separate : ∀ i, Disjoint (C.leftVars i) (C.rightVars i))
    (size : C.size = 20)
    (readBound : ∀ v, {i : Fin C.size | v ∈ C.leftVars i ∨ v ∈ C.rightVars i}.ncard ≤ 4) :
    ∃ shared : Finset (Fin C.size × Bool),
      (shared : Set (Fin C.size × Bool)).PairwiseDisjoint (side C) ∧ 4 ≤ shared.card ∧
      ∀ j ∈ shared, (∃ p q, planeColor p ≠ planeColor q ∧ side C j = {p, q}) ∧
        ∀ v ∈ side C j, 2 ≤ {i : Fin C.size | v ∈ C.leftVars i ∨ v ∈ C.rightVars i}.ncard := by
  classical
  have chooseSides (k : ℕ) (A B : Fin k → Finset (Fin 42)) (count : k = 20)
      (sep : ∀ i, Disjoint (A i) (B i))
      (cap : ∀ v, {i : Fin k | v ∈ A i ∨ v ∈ B i}.ncard ≤ 4)
      (repr : ∀ T, MinimalCover planeGraph.Adj T → ∃ L R : Finset (Fin k),
        Disjoint L R ∧ L.biUnion A ∪ R.biUnion B = T) :
      ∃ shared : Finset (Fin k × Bool),
        shared ⊆ pairSides planeColor (fun j => if j.2 then A j.1 else B j.1) ∧
        (shared : Set (Fin k × Bool)).PairwiseDisjoint (fun j => if j.2 then A j.1 else B j.1) ∧
        4 ≤ shared.card := by
    subst k
    exact planeFourPairSides A B sep cap repr
  obtain ⟨shared, pair, disjoint, enough⟩ := chooseSides C.size C.leftVars C.rightVars size
    separate readBound (fun T min => PEqualNP.Outside.L_meta_8097 42 C planeGraph computes empty T min.1 min.2)
  change shared ⊆ pairSides planeColor (side C) at pair
  refine ⟨shared, disjoint, enough, fun j hj => ?_⟩
  have extent : ∃ p q, planeColor p ≠ planeColor q ∧ side C j = {p, q} := by
    simpa only [pairSides, Finset.mem_filter, Finset.mem_univ, true_and] using pair hj
  obtain ⟨p, q, opposite, eq⟩ := extent
  refine ⟨⟨p, q, opposite, eq⟩, ?_⟩
  have hp : p ∈ side C j := by simp [eq]
  have hq : q ∈ side C j := by simp [eq]
  intro v mem
  rw [eq] at mem
  rcases Finset.mem_insert.mp mem with rfl | h
  · exact twiceOnMixedSide C computes empty separate j opposite hp hq
  · rw [Finset.mem_singleton.mp h]
    exact twiceOnMixedSide C computes empty separate j opposite.symm hq hp

end PlaneMixedReadBounds

#print axioms PlaneMixedReadBounds.twiceOnMixedSide
#print axioms PlaneMixedReadBounds.secondSideAtTwoReads
#print axioms PlaneMixedReadBounds.fourMixedSides
