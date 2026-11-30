import HighGirthResolutionTripleCover

/-!
Vertex Moore bound for cubic graphs.

This self-contained proof is extracted from the checked vertex bound in
`research/GirthSeparatedCovers.lean` under the project's Apache-2.0 license.
-/
namespace PEqualNP.GirthDistance

open SimpleGraph
open scoped BigOperators ENat

variable {V : Type*} {G : SimpleGraph V} {r : Nat}

private theorem short_paths_eq (girth : ((2*r : Nat) : ℕ∞) < G.egirth)
    {x y : V} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (length : p.length + q.length ≤ 2*r) : p = q := by
  classical
  by_contra different
  obtain ⟨_,_,_,c,hc,clen⟩ := hp.exists_isCycle_length_le_add_of_ne hq different
  have bound : (c.length : ℕ∞) ≤ ((2*r : Nat) : ℕ∞) :=
    ENat.natCast_le_natCast.mpr (clen.trans length)
  exact (not_le_of_gt girth) (hc.egirth_le_length.trans bound)

private theorem short_path_edist (girth : ((2*r : Nat) : ℕ∞) < G.egirth)
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) (length : p.length ≤ r) :
    G.edist x y = p.length := by
  have conn := p.reachable
  obtain ⟨q,hq,qlen⟩ := conn.exists_path_of_dist
  have least := G.dist_le p
  have same := short_paths_eq girth hp hq (by omega)
  rw [same, qlen]
  exact conn.coe_dist_eq_edist.symm

private theorem outside_path (girth : ((2*r : Nat) : ℕ∞) < G.egirth)
    {x u y : V} {p : G.Walk x u} (hp : p.IsPath) (length : p.length+1 ≤ r)
    (edge : G.Adj x y) (notParent : y ≠ p.snd) : y ∉ p.support := by
  classical
  intro member
  have prefixBound := p.length_takeUntil_le_length member
  have stepLength : edge.toWalk.length = 1 := rfl
  have same := short_paths_eq girth (hp.takeUntil member) edge.isPath_toWalk (by omega)
  have next := congrArg (fun q : G.Walk x y => q.snd) same
  rw [Walk.snd_takeUntil edge.ne.symm p member] at next
  exact notParent next.symm

noncomputable def layer [Fintype V] (G : SimpleGraph V) (u : V) (d : Nat) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => G.edist x u = (d : ℕ∞))

theorem mem_layer [Fintype V] {u x : V} {d : Nat} :
    x ∈ layer G u d ↔ G.edist x u = (d : ℕ∞) := by
  classical
  simp [layer]

private theorem layer_path [Fintype V] {u x : V} {d : Nat} (hit : x ∈ layer G u d) :
    ∃ p : G.Walk x u, p.IsPath ∧ p.length = d := by
  have atDist := mem_layer.mp hit
  obtain ⟨p,plen⟩ := exists_walk_of_edist_eq_coe atDist
  have dist : G.dist x u = d := by simp [SimpleGraph.dist, atDist]
  exact ⟨p,p.isPath_of_length_eq_dist (plen.trans dist.symm),plen⟩

private noncomputable def neighbors [Fintype V] (G : SimpleGraph V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.Adj u)

private theorem mem_neighbors [Fintype V] {u x : V} :
    x ∈ neighbors G u ↔ G.Adj u x := by
  classical
  simp [neighbors]

private theorem card_neighbors [Fintype V] (G : SimpleGraph V) (u : V) :
    (neighbors G u).card = (G.neighborSet u).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  exact mem_neighbors

private theorem layer_step [Fintype V] (G : SimpleGraph V)
    (cubic : ∀ x, (G.neighborSet x).ncard = 3) (u : V)
    (girth : ((2*r : Nat) : ℕ∞) < G.egirth) (d : Nat) (within : d+2 ≤ r) :
    2 * (layer G u (d+1)).card ≤ (layer G u (d+2)).card := by
  classical
  let S := layer G u (d+1)
  let p (x : ↥S) := Classical.choose (layer_path x.property)
  have hp (x : ↥S) : (p x).IsPath ∧ (p x).length = d+1 :=
    Classical.choose_spec (layer_path x.property)
  let children (x : ↥S) := (neighbors G x.val).erase (p x).snd
  have two (x : ↥S) : (children x).card = 2 := by
    have parent : G.Adj x.val (p x).snd :=
      (p x).adj_snd (Walk.not_nil_iff_lt_length.mpr (by rw [(hp x).2]; omega))
    change ((neighbors G x.val).erase (p x).snd).card = 2
    rw [Finset.card_erase_of_mem (mem_neighbors.mpr parent), card_neighbors, cubic]
  have extend (x : ↥S) {y : V} (hy : y ∈ children x) :
      ∃ q : G.Walk y u, q.IsPath ∧ q.length = d+2 ∧ q.snd = x.val := by
    obtain ⟨notParent,near⟩ := Finset.mem_erase.mp hy
    have edge := mem_neighbors.mp near
    have fresh := outside_path girth (hp x).1 (by rw [(hp x).2]; omega) edge notParent
    let q := (p x).cons edge.symm
    exact ⟨q,(hp x).1.cons fresh,by simp [q,(hp x).2],(p x).snd_cons edge.symm⟩
  have disjoint : ((Finset.univ : Finset ↥S) : Set ↥S).PairwiseDisjoint children := by
    intro x _ z _ distinct
    apply Finset.disjoint_left.mpr
    intro y hy hz
    obtain ⟨q,hq,qlen,qparent⟩ := extend x hy
    obtain ⟨t,ht,tlen,tparent⟩ := extend z hz
    have same := short_paths_eq girth hq ht (by omega)
    exact distinct (Subtype.ext (qparent.symm.trans (same ▸ tparent)))
  have subset : ((Finset.univ : Finset ↥S).biUnion children) ⊆ layer G u (d+2) := by
    intro y hy
    obtain ⟨x,_,child⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨q,hq,qlen,_⟩ := extend x child
    exact mem_layer.mpr ((short_path_edist girth hq (by omega)).trans (congrArg Nat.cast qlen))
  calc
    2 * S.card = ∑ x : ↥S, (children x).card := by simp [two,Nat.mul_comm]
    _ = ((Finset.univ : Finset ↥S).biUnion children).card := (Finset.card_biUnion disjoint).symm
    _ ≤ (layer G u (d+2)).card := Finset.card_le_card subset

private theorem layer_one [Fintype V] (G : SimpleGraph V) (u : V) :
    (layer G u 1).card = (G.neighborSet u).ncard := by
  rw [← card_neighbors]
  congr 1
  ext x
  rw [mem_layer, mem_neighbors, Nat.cast_one, edist_eq_one_iff_adj]
  exact ⟨Adj.symm,Adj.symm⟩

theorem layer_lower [Fintype V] (G : SimpleGraph V)
    (cubic : ∀ x, (G.neighborSet x).ncard = 3) (u : V)
    (girth : ((2*r : Nat) : ℕ∞) < G.egirth) (d : Nat) (within : d+1 ≤ r) :
    3 * 2^d ≤ (layer G u (d+1)).card := by
  induction d with
  | zero => simp [layer_one, cubic]
  | succ d ih =>
    have previous := ih (by omega)
    have next := layer_step G cubic u girth d within
    change 3 * 2^(d+1) ≤ (layer G u (d+2)).card
    rw [pow_succ]
    omega

private noncomputable def nodes [Fintype V] (G : SimpleGraph V) (u : V) (d : Nat) : Finset V := by
  classical
  exact (Finset.range (d+1)).biUnion (layer G u)

private theorem nodes_step [Fintype V] (G : SimpleGraph V) (u : V) (d : Nat) :
    (nodes G u (d+1)).card = (nodes G u d).card + (layer G u (d+1)).card := by
  classical
  have disjoint : Disjoint (layer G u (d+1)) (nodes G u d) := by
    apply Finset.disjoint_left.mpr
    intro x outer inner
    obtain ⟨j,earlier,hit⟩ := Finset.mem_biUnion.mp inner
    have lt := Finset.mem_range.mp earlier
    have same := ENat.natCast_inj.mp ((mem_layer.mp outer).symm.trans (mem_layer.mp hit))
    omega
  change ((Finset.range (d+1+1)).biUnion (layer G u)).card = _
  rw [Finset.range_add_one, Finset.biUnion_insert]
  change (layer G u (d+1) ∪ nodes G u d).card = _
  rw [Finset.card_union_of_disjoint disjoint, Nat.add_comm]

/-- The vertex Moore bound for a cubic graph with no cycle of length at most `2*r`. -/
theorem moore_bound [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (cubic : ∀ x, (G.neighborSet x).ncard = 3) (r : Nat)
    (girth : ((2*r : Nat) : ℕ∞) < G.egirth) : 3 * 2^r ≤ Fintype.card V + 2 := by
  classical
  let u : V := Classical.choice ‹Nonempty V›
  have ball : ∀ d ≤ r, 3 * 2^d ≤ (nodes G u d).card + 2 := by
    intro d within
    induction d with
    | zero =>
      have solo : nodes G u 0 = {u} := by
        ext x
        simp [nodes, mem_layer, SimpleGraph.edist_eq_zero_iff]
      simp [solo]
    | succ d ih =>
      have previous := ih (by omega)
      have next := layer_lower G cubic u girth d within
      rw [nodes_step, pow_succ]
      omega
  exact (ball r le_rfl).trans (Nat.add_le_add_right (Finset.card_le_univ (nodes G u r)) 2)

end PEqualNP.GirthDistance
