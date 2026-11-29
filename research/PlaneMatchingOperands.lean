namespace PlaneMatchingOperands

open PlaneCoverReadSets PlaneMatchingExtension
open scoped BigOperators

private def cover (mate : V → V) (v : V) : Finset V :=
  sideCover planeGraph.Adj planeColor (planeColor (mate v)) {mate v}

private theorem includesVertex {mate : V → V} {v : V} (near : planeGraph.Adj v (mate v)) :
    v ∈ cover mate v := by
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨mate v, by simp,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, near.symm⟩⟩)

private theorem excludesMate (mate : V → V) (v : V) : mate v ∉ cover mate v := by
  intro hit
  rcases Finset.mem_union.mp hit with h | h
  · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self _)
  · obtain ⟨w, hw, near⟩ := Finset.mem_biUnion.mp h
    have equal := Finset.mem_singleton.mp hw
    exact planeGraph.loopless.irrefl _ (equal ▸ (Finset.mem_filter.mp near).2)

private theorem oppositeCoverMembers {mate : V → V} {v w : V}
    (other : planeColor w ≠ planeColor (mate v)) (mem : w ∈ cover mate v) :
    w ∈ neighbors planeGraph.Adj (mate v) := by
  rcases Finset.mem_union.mp mem with h | h
  · exact (other (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2).elim
  · simpa only [Finset.singleton_biUnion] using h

noncomputable def mixedOperands {J : Type} [Fintype J] [DecidableEq J] (sides : J → Finset V) : Finset J := by
  classical
  exact Finset.univ.filter fun s => ∃ p ∈ sides s, ∃ l ∈ sides s, planeColor p ≠ planeColor l

set_option maxHeartbeats 2000000 in
theorem tenMixedOperands {J : Type} [Fintype J] [DecidableEq J] (sides : J → Finset V)
    (slots : Fintype.card J = 40) (represents : RealizesCovers planeGraph.Adj sides)
    (mate : V → V) (inv : Function.Involutive mate) (edges : ∀ v, planeGraph.Adj v (mate v))
    (reserved : Finset J) (four : reserved.card = 4)
    (reserves : ∀ s ∈ reserved, ∃ p, sides s = {p, mate p}) :
    10 ≤ (mixedOperands sides).card := by
  classical
  have symm : Std.Symm planeGraph.Adj := ⟨fun _ _ h => h.symm⟩
  have choice (v : V) : ∃ s, v ∈ sides s ∧ sides s ⊆ cover mate v := by
    have m := smallSideCover planeGraph.Adj planeColor symm planeBipartite planeDegree planeThin
      (planeColor (mate v)) {mate v} (by simp [colorClass]) (by simp)
    exact represents _ m v (includesVertex (edges v))
  choose pick facts using choice
  let available := (Finset.univ : Finset J) \ reserved
  have availablePick (v : V) : pick v ∈ available := by
    apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro used
    obtain ⟨p, eq⟩ := reserves (pick v) used
    have atSide := eq ▸ (facts v).1
    have includes : mate v ∈ sides (pick v) := by
      rw [eq]
      rcases Finset.mem_insert.mp atSide with rfl | h
      · simp
      · rw [Finset.mem_singleton.mp h, inv p]
        simp
    exact excludesMate mate v ((facts v).2 includes)
  have injectionOnColor {v w : V} (sameSide : pick v = pick w) (sameColor : planeColor v = planeColor w) :
      v = w := by
    by_contra distinct
    have mv := planeBipartite v (mate v) (edges v)
    have mw := planeBipartite w (mate w) (edges w)
    have crossV : planeColor v ≠ planeColor (mate w) := fun h => mw (sameColor.symm.trans h)
    have crossW : planeColor w ≠ planeColor (mate v) := fun h => mv (sameColor.trans h)
    have nv : v ∈ neighbors planeGraph.Adj (mate v) ∩ neighbors planeGraph.Adj (mate w) := by
      refine Finset.mem_inter.mpr ⟨oppositeCoverMembers mv (includesVertex (edges v)), ?_⟩
      exact oppositeCoverMembers crossV ((facts w).2 (sameSide ▸ (facts v).1))
    have nw : w ∈ neighbors planeGraph.Adj (mate v) ∩ neighbors planeGraph.Adj (mate w) := by
      refine Finset.mem_inter.mpr ⟨?_, oppositeCoverMembers mw (includesVertex (edges w))⟩
      exact oppositeCoverMembers crossW ((facts v).2 (sameSide.symm ▸ (facts w).1))
    exact distinct (Finset.card_le_one.mp (planeThin _ _ (fun eq => distinct (inv.injective eq))) v nv w nw)
  let fiber (s : J) := Finset.univ.filter fun v => pick v = s
  have fiberCap (s : J) : (fiber s).card ≤ 2 := by
    have colorInj : Set.InjOn planeColor ↑(fiber s) := by
      intro v hv w hw eq
      exact injectionOnColor ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm) eq
    rw [← Finset.card_image_of_injOn colorInj]
    simpa using Finset.card_le_univ ((fiber s).image planeColor)
  let shared := available.filter fun s => 1 < (fiber s).card
  have all := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset V) available pick
  simp only [availablePick, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at all
  have cap : 42 ≤ available.card + shared.card := calc
    _ = ∑ s ∈ available, (fiber s).card := all.symm
    _ ≤ ∑ s ∈ available, (1 + if 1 < (fiber s).card then 1 else 0) := by
      apply Finset.sum_le_sum
      intro s _
      split_ifs with h
      · exact fiberCap s
      · omega
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [shared]
  have remaining : available.card + reserved.card = 40 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ reserved)
    simpa [available, slots] using h
  have mixedReserved : reserved ⊆ mixedOperands sides := by
    intro s hs
    obtain ⟨p, eq⟩ := reserves s hs
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, p, by simp [eq], mate p, by simp [eq], planeBipartite _ _ (edges p)⟩
  have mixedShared : shared ⊆ mixedOperands sides := by
    intro s hs
    obtain ⟨v, w, hv, hw, ne⟩ := Finset.one_lt_card_iff.mp (Finset.mem_filter.mp hs).2
    have vAt := (Finset.mem_filter.mp hv).2
    have wAt := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, vAt ▸ (facts v).1, w, wAt ▸ (facts w).1, ?_⟩
    exact fun eq => ne (injectionOnColor (vAt.trans wAt.symm) eq)
  have sep : Disjoint shared reserved := Finset.disjoint_left.mpr fun s hs =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs).1).2
  have n := Finset.card_le_card (Finset.union_subset mixedShared mixedReserved)
  rw [Finset.card_union_of_disjoint sep] at n
  omega

set_option maxHeartbeats 2000000 in
theorem tenFromFourDisjoint {J : Type} [Fintype J] [DecidableEq J] (sides : J → Finset V)
    (slots : Fintype.card J = 40) (represents : RealizesCovers planeGraph.Adj sides)
    (reserved : Finset J) (four : reserved.card = 4)
    (pairs : ∀ s ∈ reserved, ∃ v w, planeGraph.Adj v w ∧ sides s = {v, w})
    (sep : (reserved : Set J).PairwiseDisjoint sides) :
    10 ≤ (mixedOperands sides).card := by
  classical
  have orient (s : {j // j ∈ reserved}) : ∃ p ∈ points, ∃ l ∈ lines,
      planeGraph.Adj p l ∧ sides s.val = {p, l} := by
    obtain ⟨v,w,edge,eq⟩ := pairs s.val s.property
    by_cases hp : v ∈ points
    · exact ⟨v,hp,w,edgeFromPoint hp edge,edge,eq⟩
    · have iv : v ∈ lines := by
        by_contra hn
        exact hp ((pointOrLine v).mpr hn)
      have wp : w ∈ points := by
        by_contra hw
        have wl : w ∈ lines := by
          by_contra hn
          exact hw ((pointOrLine w).mpr hn)
        exact planeBipartite v w edge ((Finset.mem_filter.mp iv).2.trans (Finset.mem_filter.mp wl).2.symm)
      exact ⟨w,wp,v,iv,edge.symm,by simpa [Finset.pair_comm] using eq⟩
  choose p op l ol edge listed using orient
  have alone (f : {j // j ∈ reserved} → V) (mem : ∀ s, f s ∈ sides s.val) : Function.Injective f := by
    intro s t eq
    apply Subtype.ext
    by_contra different
    exact Finset.disjoint_left.mp (sep s.property t.property different) (mem s) (eq.symm ▸ mem t)
  let embeds (f : {j // j ∈ reserved} → V) (inj : Function.Injective f) :
      {j // j ∈ reserved} ≃ {v // v ∈ Finset.univ.image f} :=
    Equiv.ofBijective (fun s => ⟨f s, Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩⟩)
      ⟨fun _ _ e => inj (congrArg Subtype.val e), fun v => by
        obtain ⟨s,_,eq⟩ := Finset.mem_image.mp v.property
        exact ⟨s,Subtype.ext eq⟩⟩
  let P := Finset.univ.image p
  let L := Finset.univ.image l
  have pinj := alone p (fun s => by simp [listed s])
  have linj := alone l (fun s => by simp [listed s])
  have pt : P ⊆ points := by
    intro v hv
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hv
    exact op s
  have line : L ⊆ lines := by
    intro v hv
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hv
    exact ol s
  have pc : P.card = 4 := by
    simp [P, Finset.card_image_of_injective _ pinj, four]
  have lc : L.card = 4 := by
    simp [L, Finset.card_image_of_injective _ linj, four]
  let pe := embeds p pinj
  let le := embeds l linj
  let given := pe.symm.trans le
  have vals (s : {j // j ∈ reserved}) : (pe s).val = p s := rfl
  have valueL (s : {j // j ∈ reserved}) : (le s).val = l s := rfl
  have assigns : ∀ v : {v // v ∈ P}, planeGraph.Adj v.val (given v).val := by
    intro v
    have eq : p (pe.symm v) = v.val := (vals (pe.symm v)).symm.trans (congrArg Subtype.val (pe.apply_symm_apply v))
    rw [← eq]
    exact edge (pe.symm v)
  obtain ⟨mate,inv,edges,takes⟩ := extendMatching P L pt line pc lc given assigns
  apply tenMixedOperands sides slots represents mate inv edges reserved four
  intro s hs
  let x : {j // j ∈ reserved} := ⟨s,hs⟩
  refine ⟨p x, ?_⟩
  have hit := takes (pe x)
  change mate (p x) = (le (pe.symm (pe x))).val at hit
  rw [Equiv.symm_apply_apply, valueL] at hit
  rw [hit]
  exact listed x

open PEqualNP.AndCount

theorem tenForCircuit (C : AndCountCircuit 42) (computes : C.Computes planeGraph)
    (empty : C.outVars = ∅) (size : C.size = 20)
    (reserved : Finset (Fin C.size × Bool)) (four : 4 ≤ reserved.card)
    (pairs : ∀ s ∈ reserved, ∃ v w, planeGraph.Adj v w ∧ operand C.leftVars C.rightVars s = {v, w})
    (sep : (reserved : Set (Fin C.size × Bool)).PairwiseDisjoint (operand C.leftVars C.rightVars)) :
    10 ≤ (mixedOperands (operand C.leftVars C.rightVars)).card := by
  have realizes := operandsRealize C.leftVars C.rightVars
    (fun T min => PEqualNP.Outside.L_meta_8097 42 C planeGraph computes empty T min.1 min.2)
  obtain ⟨S, sub, count⟩ := Finset.exists_subset_card_eq four
  exact tenFromFourDisjoint (operand C.leftVars C.rightVars) (by simp [size]) realizes S count
    (fun s hs => pairs s (sub hs)) (fun _ ha _ hb different => sep (sub ha) (sub hb) different)

end PlaneMatchingOperands

#print axioms PlaneMatchingOperands.tenMixedOperands
#print axioms PlaneMatchingOperands.tenFromFourDisjoint
#print axioms PlaneMatchingOperands.tenForCircuit
