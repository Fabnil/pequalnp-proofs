namespace PlaneMatchingExtension

open PlaneCoverReadSets
open scoped BigOperators

abbrev V := Fin 42

def halo (S : Finset V) : Finset V := S.biUnion (neighbors planeGraph.Adj)

private def entry (p l : V) : ℕ := if planeGraph.Adj p l then 1 else 0

private theorem firstMoment (S : Finset V) :
    (∑ l ∈ halo S, ∑ p ∈ S, entry p l) = 5 * S.card := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ _p ∈ S, 5 := by
      apply Finset.sum_congr rfl
      intro p hp
      have eq : (halo S).filter (planeGraph.Adj p) = neighbors planeGraph.Adj p := by
        ext l
        simp only [Finset.mem_filter, neighbors, Finset.mem_univ, true_and]
        exact ⟨And.right, fun near => ⟨Finset.mem_biUnion.mpr
          ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, near⟩⟩, near⟩⟩
      simp only [entry, Finset.sum_boole, Nat.cast_id, eq, planeDegree]
    _ = _ := by simp [Nat.mul_comm]

private theorem secondMoment (S : Finset V) :
    (∑ l ∈ halo S, (∑ p ∈ S, entry p l) ^ 2) ≤ S.card * (S.card + 4) := by
  have swap (p : V) : (∑ l ∈ halo S, ∑ q ∈ S, entry p l * entry q l) =
      ∑ q ∈ S, ∑ l ∈ halo S, entry p l * entry q l := Finset.sum_comm
  have count (p q : V) :
      (∑ l ∈ halo S, entry p l * entry q l) ≤ if p = q then 5 else 1 := by
    have terms (l : V) : entry p l * entry q l = if planeGraph.Adj p l ∧ planeGraph.Adj q l then 1 else 0 := by
      by_cases h₁ : planeGraph.Adj p l <;> by_cases h₂ : planeGraph.Adj q l <;> simp [entry, h₁, h₂]
    simp_rw [terms]
    rw [Finset.sum_boole]
    have incl : ((halo S).filter fun l => planeGraph.Adj p l ∧ planeGraph.Adj q l) ⊆
        neighbors planeGraph.Adj p ∩ neighbors planeGraph.Adj q := by
      intro l hl
      have h := (Finset.mem_filter.mp hl).2
      simpa [neighbors] using h
    apply (Finset.card_le_card incl).trans
    by_cases equal : p = q
    · subst q
      simp [planeDegree]
    · simpa [equal] using planeThin p q equal
  calc
    _ = ∑ l ∈ halo S, ∑ p ∈ S, ∑ q ∈ S, entry p l * entry q l := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      exact Nat.mul_comm _ _
    _ = ∑ p ∈ S, ∑ q ∈ S, ∑ l ∈ halo S, entry p l * entry q l := by
      rw [Finset.sum_comm]
      simp only [swap]
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, if p = q then 5 else 1 :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => count p q
    _ = _ := by
      have inner (p : V) (hp : p ∈ S) : (∑ q ∈ S, if p = q then 5 else 1) = S.card + 4 := by
        simp_rw [show ∀ q : V, (if p = q then 5 else 1 : ℕ) = 1 + if q = p then 4 else 0 by
          intro q
          by_cases h : p = q <;> simp [h, eq_comm]]
        simp [Finset.sum_add_distrib, hp]
      rw [Finset.sum_congr rfl inner]
      simp

private theorem finiteGap : ∀ k : Fin 18, 0 < k.val →
    (k.val + 3) * (k.val * (k.val + 4)) < (5*k.val)^2 := by
  decide +kernel

theorem smallSetExpansion (S : Finset V) (positive : S.Nonempty) (small : S.card ≤ 17) :
    S.card + 4 ≤ (halo S).card := by
  have cauchy : (∑ l ∈ halo S, ∑ p ∈ S, entry p l) ^ 2 ≤
      (halo S).card * ∑ l ∈ halo S, (∑ p ∈ S, entry p l) ^ 2 := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq (halo S) (fun _ => (1 : ℕ))
      (fun l => ∑ p ∈ S, entry p l))
  rw [firstMoment S] at cauchy
  have bound := cauchy.trans (Nat.mul_le_mul_left _ (secondMoment S))
  by_contra! bad
  have le : (halo S).card ≤ S.card + 3 := by omega
  have below := Nat.mul_le_mul_right (S.card*(S.card+4)) le
  have above := finiteGap ⟨S.card, by omega⟩ (Finset.card_pos.mpr positive)
  exact (not_le_of_gt above) (bound.trans below)

def points : Finset V := colorClass planeColor true
def lines : Finset V := colorClass planeColor false

private theorem pointsCard : points.card = 21 := by decide +kernel
private theorem linesCard : lines.card = 21 := by decide +kernel

private theorem pointOrLine (p : V) : p ∈ points ↔ p ∉ lines := by
  cases h : planeColor p <;> simp [points, lines, colorClass, h]

private theorem edgeFromPoint {p l : V} (pos : p ∈ points) (inc : planeGraph.Adj p l) : l ∈ lines := by
  have h := (Finset.mem_filter.mp pos).2
  have other := planeBipartite p l inc
  rw [h] at other
  simpa [lines, colorClass] using Ne.symm other

set_option maxHeartbeats 1000000 in
theorem matchAfterFour (P L : Finset V) (pts : P ⊆ points) (lns : L ⊆ lines)
    (pc : P.card = 4) (lc : L.card = 4) :
    ∃ m : {p // p ∈ points \ P} ≃ {l // l ∈ lines \ L},
      ∀ p, planeGraph.Adj p.val (m p).val := by
  let Q := points \ P
  let R := lines \ L
  have qCard : Q.card = 17 := by simp [Q, Finset.card_sdiff_of_subset pts, pointsCard, pc]
  have rCard : R.card = 17 := by simp [R, Finset.card_sdiff_of_subset lns, linesCard, lc]
  let possible (p : {v // v ∈ Q}) := neighbors planeGraph.Adj p.val \ L
  have hall (A : Finset {p // p ∈ Q}) : A.card ≤ (A.biUnion possible).card := by
    by_cases empty : A = ∅
    · simp [empty]
    let S := A.image Subtype.val
    have sCard : S.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
    have age : A.card ≤ 17 := by
      simpa only [Fintype.card_coe, qCard] using Finset.card_le_univ A
    have ns : S.Nonempty := (Finset.nonempty_iff_ne_empty.mpr empty).image _
    have many := smallSetExpansion S ns (sCard.symm ▸ age)
    have le := Finset.card_le_card_sdiff_add_card (s := halo S) (t := L)
    have eq : A.biUnion possible = halo S \ L := by
      ext l
      simp only [Finset.mem_biUnion, possible, Finset.mem_sdiff, halo, S, Finset.mem_image]
      constructor
      · rintro ⟨p, pA, near, fresh⟩
        exact ⟨⟨p.val, ⟨p, pA, rfl⟩, near⟩, fresh⟩
      · rintro ⟨⟨p, ⟨u, uA, rfl⟩, near⟩, fresh⟩
        exact ⟨u, uA, near, fresh⟩
    rw [eq]
    omega
  obtain ⟨f, inj, ok⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' possible).mp hall
  have near (p : {v // v ∈ Q}) : planeGraph.Adj p.val (f p) :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (ok p)).1).2
  let g (p : {v // v ∈ Q}) : {v // v ∈ R} := ⟨f p,
    Finset.mem_sdiff.mpr ⟨edgeFromPoint (Finset.mem_sdiff.mp p.property).1 (near p),
      (Finset.mem_sdiff.mp (ok p)).2⟩⟩
  have bij : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card g).mpr
    exact ⟨fun _ _ h => inj (congrArg Subtype.val h), by simp [qCard, rCard]⟩
  exact ⟨Equiv.ofBijective g bij, near⟩

set_option maxHeartbeats 1000000 in
theorem extendMatching (P L : Finset V) (pts : P ⊆ points) (lns : L ⊆ lines)
    (pc : P.card = 4) (lc : L.card = 4) (given : {p // p ∈ P} ≃ {l // l ∈ L})
    (edges : ∀ p, planeGraph.Adj p.val (given p).val) :
    ∃ mate : V → V, Function.Involutive mate ∧ (∀ v, planeGraph.Adj v (mate v)) ∧
      ∀ p : {v // v ∈ P}, mate p.val = (given p).val := by
  obtain ⟨free, freeEdges⟩ := matchAfterFour P L pts lns pc lc
  let all (p : {v // v ∈ points}) : {v // v ∈ lines} :=
    if h : p.val ∈ P then ⟨(given ⟨p.val,h⟩).val, lns (given ⟨p.val,h⟩).property⟩
    else ⟨(free ⟨p.val, Finset.mem_sdiff.mpr ⟨p.property,h⟩⟩).val,
      (Finset.mem_sdiff.mp (free ⟨p.val, Finset.mem_sdiff.mpr ⟨p.property,h⟩⟩).property).1⟩
  have agreement (p : {v // v ∈ points}) : (all p).val ∈ L ↔ p.val ∈ P := by
    by_cases hp : p.val ∈ P
    · simpa [all, hp] using (given ⟨p.val,hp⟩).property
    · simpa [all, hp] using (Finset.mem_sdiff.mp (free ⟨p.val,
        Finset.mem_sdiff.mpr ⟨p.property,hp⟩⟩).property).2
  have inj : Function.Injective all := by
    intro p q eq
    have same : p.val ∈ P ↔ q.val ∈ P := (agreement p).symm.trans (eq ▸ agreement q)
    have vals := congrArg Subtype.val eq
    apply Subtype.ext
    by_cases hp : p.val ∈ P
    · have hq := same.mp hp
      have hit : given ⟨p.val,hp⟩ = given ⟨q.val,hq⟩ := Subtype.ext (by simpa [all,hp,hq] using vals)
      exact congrArg (fun v : {x // x ∈ P} => v.val) (given.injective hit)
    · have hq : q.val ∉ P := fun e => hp (same.mpr e)
      have hit : free ⟨p.val, Finset.mem_sdiff.mpr ⟨p.property,hp⟩⟩ =
          free ⟨q.val, Finset.mem_sdiff.mpr ⟨q.property,hq⟩⟩ :=
        Subtype.ext (by simpa only [all, dite_eq_right hp, dite_eq_right hq] using vals)
      exact congrArg (fun v : {x // x ∈ points \ P} => v.val) (free.injective hit)
  have bij : Function.Bijective all := (Fintype.bijective_iff_injective_and_card all).mpr
    ⟨inj, by simp [pointsCard, linesCard]⟩
  let full := Equiv.ofBijective all bij
  have adj (p : {v // v ∈ points}) : planeGraph.Adj p.val (full p).val := by
    change planeGraph.Adj p.val (all p).val
    dsimp only [all]
    split
    · rename_i h
      exact edges ⟨p.val,h⟩
    · rename_i h
      exact freeEdges ⟨p.val,Finset.mem_sdiff.mpr ⟨p.property,h⟩⟩
  have inLines {v : V} (h : v ∉ points) : v ∈ lines := by
    by_contra bad
    exact h ((pointOrLine v).mpr bad)
  let mate (v : V) : V := if h : v ∈ points then (full ⟨v,h⟩).val else
    (full.symm ⟨v,inLines h⟩).val
  have matePoint (p : {v // v ∈ points}) : mate p.val = (full p).val := by
    simp [mate, p.property]
  have mateLine (l : {v // v ∈ lines}) : mate l.val = (full.symm l).val := by
    have absent : l.val ∉ points := fun h => (pointOrLine _).mp h l.property
    simp [mate, absent]
  refine ⟨mate, ?_, ?_, ?_⟩
  · intro v
    by_cases h : v ∈ points
    · rw [matePoint ⟨v,h⟩, mateLine (full ⟨v,h⟩), Equiv.symm_apply_apply]
    · rw [mateLine ⟨v,inLines h⟩, matePoint (full.symm ⟨v,inLines h⟩), Equiv.apply_symm_apply]
  · intro v
    by_cases h : v ∈ points
    · rw [matePoint ⟨v,h⟩]
      exact adj ⟨v,h⟩
    · let l : {v // v ∈ lines} := ⟨v,inLines h⟩
      have edge := (adj (full.symm l)).symm
      rw [Equiv.apply_symm_apply] at edge
      rw [mateLine l]
      exact edge
  · intro p
    rw [matePoint ⟨p.val, pts p.property⟩]
    change (all ⟨p.val, pts p.property⟩).val = (given p).val
    simp [all, p.property]

end PlaneMatchingExtension

#print axioms PlaneMatchingExtension.smallSetExpansion
#print axioms PlaneMatchingExtension.matchAfterFour
#print axioms PlaneMatchingExtension.extendMatching
