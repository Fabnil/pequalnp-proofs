import Mathlib
import PEqualNP.Defs

/-!
Pinned cover circuits for partial selectors.

The occurrence-sized encoding adapts L-meta-61134 and L-meta-61135
(PRs 66369 and 66397). The high-girth combinatorial lift uses L-meta-61145
(PR 66528). These adaptations are under the project's Apache-2.0 license.
The added statements restrict correctness to a specified domain, handle
an optional guard that clears all flags off the domain, and apply the
construction to the accepting inputs of a Boolean circuit.
-/
namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Ball

private theorem predecessor {V : Type*} (G : SimpleGraph V) {u x : V} (d : Nat)
    (atDist : G.edist x u = ((d + 1 : Nat) : ℕ∞)) :
    ∃ y, G.Adj x y ∧ G.edist y u = (d : ℕ∞) := by
  have hne : x ≠ u := by
    intro eq
    subst x
    rw [SimpleGraph.edist_self] at atDist
    have lengthZero : 0 = d+1 := ENat.natCast_inj.mp atDist
    omega
  obtain ⟨walk, length⟩ := SimpleGraph.exists_walk_of_edist_eq_coe atDist
  obtain ⟨y, adj, tail, rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne walk
  have tailLength : tail.length = d := by
    rw [SimpleGraph.Walk.length_cons] at length
    omega
  have upper := G.edist_le tail
  rw [tailLength] at upper
  have tri := SimpleGraph.edist_triangle (G := G) (u := x) (v := y) (w := u)
  rw [atDist, SimpleGraph.edist_eq_one_iff_adj.mpr adj] at tri
  have addBound : 1 + (d : ℕ∞) ≤ 1 + G.edist y u := by
    simpa [Nat.cast_add, add_comm] using tri
  exact ⟨y, adj, le_antisymm upper ((ENat.add_le_add_iff_left ENat.one_ne_top).mp addBound)⟩

private noncomputable def layer {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u : V) (d : Nat) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => G.edist x u = (d : ℕ∞))

private theorem mem_layer {V : Type*} [Fintype V] {G : SimpleGraph V} {u x : V} {d : Nat} :
    x ∈ layer G u d ↔ G.edist x u = (d : ℕ∞) := by
  classical
  simp [layer]

private theorem card_union_parts_le {V : Type*} (S : Finset V) (parts : V → Finset V)
    [DecidableEq V] (size : ∀ x ∈ S, (parts x).card ≤ 2) :
    (S.biUnion parts).card ≤ 2 * S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S fresh ih =>
      have left := size a (Finset.mem_insert_self a S)
      have rest := ih (fun x hx => size x (Finset.mem_insert_of_mem hx))
      have bound := Finset.card_union_le (parts a) (S.biUnion parts)
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem fresh]
      omega

private theorem layer_step {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ 3) (u : V) (d : Nat) :
    (layer G u (d+2)).card ≤ 2 * (layer G u (d+1)).card := by
  classical
  let children (x : V) := (layer G u (d+2)).filter (fun y => G.Adj x y)
  have covers : layer G u (d+2) ⊆ (layer G u (d+1)).biUnion children := by
    intro y hy
    obtain ⟨x, adj, prev⟩ := predecessor G (d+1) (mem_layer.mp hy)
    exact Finset.mem_biUnion.mpr
      ⟨x, mem_layer.mpr prev, Finset.mem_filter.mpr ⟨hy, adj.symm⟩⟩
  have child_bound (x : V) (hx : x ∈ layer G u (d+1)) : (children x).card ≤ 2 := by
    obtain ⟨p, adj, prev⟩ := predecessor G d (mem_layer.mp hx)
    have outside : p ∉ (children x : Set V) := by
      intro member
      have edge : p ∈ layer G u (d+2) := (Finset.mem_filter.mp member).1
      have clash := ENat.natCast_inj.mp (prev.symm.trans (mem_layer.mp edge))
      omega
    have sub : (children x : Set V) ⊆ G.neighborSet x := by
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    have count := (Set.ncard_le_ncard (Set.insert_subset adj sub)).trans (cap x)
    rw [Set.ncard_insert_of_notMem outside, Set.ncard_coe_finset] at count
    omega
  exact (Finset.card_le_card covers).trans (card_union_parts_le _ _ child_bound)

private theorem layer_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ 3) (u : V) (d : Nat) :
    (layer G u (d+1)).card ≤ 3 * 2^d := by
  induction d with
  | zero =>
      have eq : (layer G u 1 : Set V) = G.neighborSet u := by
        ext x
        change x ∈ layer G u 1 ↔ G.Adj u x
        rw [mem_layer, Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj]
        exact ⟨fun adj => adj.symm, fun adj => adj.symm⟩
      change (layer G u 1).card ≤ 3
      rw [← Set.ncard_coe_finset, eq]
      exact cap u
  | succ d ih =>
      calc
        _ ≤ 2 * (layer G u (d+1)).card := layer_step G cap u d
        _ ≤ 2 * (3 * 2^d) := Nat.mul_le_mul_left 2 ih
        _ = 3 * 2^(d+1) := by rw [pow_succ]; ac_rfl

private theorem ball_step {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) (d : Nat) :
    (G.ball u (((d+1 : Nat) : ℕ∞) + 1)).ncard ≤
      (G.ball u ((d : ℕ∞) + 1)).ncard + (layer G u (d+1)).card := by
  have sub : G.ball u (((d+1 : Nat) : ℕ∞) + 1) ⊆
      G.ball u ((d : ℕ∞) + 1) ∪ (layer G u (d+1) : Set V) := by
    intro x hx
    have atMost := ENat.lt_natCast_add_one_iff.mp (SimpleGraph.mem_ball.mp hx)
    by_cases earlier : x ∈ G.ball u ((d : ℕ∞) + 1)
    · exact Or.inl earlier
    · right
      have atLeast : ((d+1 : Nat) : ℕ∞) ≤ G.edist x u := by
        rw [Nat.cast_add, Nat.cast_one]
        exact le_of_not_gt earlier
      exact mem_layer.mpr (le_antisymm atMost atLeast)
  exact (Set.ncard_le_ncard sub).trans (by
    simpa only [Set.ncard_coe_finset] using
      Set.ncard_union_le (G.ball u ((d : ℕ∞) + 1)) (layer G u (d+1) : Set V))

private theorem sharp_ball_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ 3) (u : V) (g : Nat) :
    (G.ball u ((g : ℕ∞) + 1)).ncard + 2 ≤ 3 * 2^g := by
  induction g with
  | zero => simp
  | succ g ih =>
      have step := ball_step G u g
      have shell := layer_bound G cap u g
      rw [pow_succ]
      omega

theorem ncard_ball_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cap : ∀ x, (G.neighborSet x).ncard ≤ 3) (u : V) (g : Nat) :
    (G.ball u (g+1 : ℕ∞)).ncard ≤ 3 * 2^g := by
  have bound := sharp_ball_bound G cap u g
  exact (Nat.le_add_right _ 2).trans bound

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Ball

open scoped ENat
open SimpleGraph

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Rewire

variable {V : Type*}

def addEdge (G : SimpleGraph V) (a b : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet ({s(a,b)} : Set (Sym2 V))

def swap (G : SimpleGraph V) (x y a b : V) : SimpleGraph V :=
  addEdge (addEdge (G.deleteEdges ({s(x,y)} : Set (Sym2 V))) a y) x b

variable {G : SimpleGraph V} {a b x y : V} {g : ℕ}

private theorem shortWalk (h : G.edist x y < (g : ℕ∞)) :
    ∃ w : G.Walk x y, w.length < g := by
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt h)
  exact ⟨w, ENat.natCast_lt_natCast.mp (hw ▸ h)⟩

private theorem addEdge_adj {u v : V} :
    (addEdge G a b).Adj u v ↔ G.Adj u v ∨ (s(u,v) = s(a,b) ∧ u ≠ v) := by
  simp only [addEdge, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]

private theorem oldEdges {u v : V} {w : (addEdge G a b).Walk u v}
    (h : s(a,b) ∉ w.edges) : ∀ e ∈ w.edges, e ∈ G.edgeSet := by
  intro e he
  have hm := w.edges_subset_edgeSet he
  rw [addEdge, edgeSet_sup, edgeSet_fromEdgeSet] at hm
  rcases hm with hm | hm
  · exact hm
  · exact (h (Set.mem_singleton_iff.mp hm.1 ▸ he)).elim

private theorem splitEdge {u v : V} (w : G.Walk u v) (hw : s(a,b) ∈ w.edges) :
    (∃ p : G.Walk u a, ∃ h : G.Adj a b, ∃ q : G.Walk b v,
      w = p.append (.cons h q)) ∨
    (∃ p : G.Walk u b, ∃ h : G.Adj b a, ∃ q : G.Walk a v,
      w = p.append (.cons h q)) := by
  induction w with
  | nil => simp at hw
  | @cons u t v h w ih =>
    rw [Walk.edges_cons, List.mem_cons] at hw
    rcases hw with hab | hw
    · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨.nil, h, w, rfl⟩
      · exact Or.inr ⟨.nil, h, w, rfl⟩
    · rcases ih hw with ⟨p, e, q, rfl⟩ | ⟨p, e, q, rfl⟩
      · exact Or.inl ⟨.cons h p, e, q, rfl⟩
      · exact Or.inr ⟨.cons h p, e, q, rfl⟩

private theorem cycleLengthAfterAdd {z u v : V}
    (p : (addEdge G a b).Walk z u) (e : (addEdge G a b).Adj u v)
    (q : (addEdge G a b).Walk v z) (he : s(u,v) = s(a,b))
    (hc : (p.append (.cons e q)).IsCycle) (hd : (g : ℕ∞) ≤ G.edist v u) :
    g < (p.append (.cons e q)).length := by
  have hn : (p.edges ++ (s(a,b) :: q.edges)).Nodup := by
    simpa only [Walk.edges_append, Walk.edges_cons, he] using hc.isTrail.edges_nodup
  obtain ⟨_, hq, hpq⟩ := List.nodup_append.mp hn
  have hq' : s(a,b) ∉ q.edges := (List.nodup_cons.mp hq).1
  have hp' : s(a,b) ∉ p.edges := fun hi =>
    hpq _ hi _ (List.mem_cons_self ..) rfl
  have hr : s(a,b) ∉ (q.append p).edges := by
    simp only [Walk.edges_append, List.mem_append, not_or]
    exact ⟨hq', hp'⟩
  let r := (q.append p).transfer G (oldEdges hr)
  have hlen : g ≤ r.length := ENat.natCast_le_natCast.mp (hd.trans r.edist_le)
  simp only [r, Walk.length_transfer, Walk.length_append] at hlen
  simp only [Walk.length_append, Walk.length_cons]
  omega

theorem addEdge_egirth (hg : (g : ℕ∞) < G.egirth) (_hne : a ≠ b)
    (hd : (g : ℕ∞) ≤ G.edist a b) : (g : ℕ∞) < (addEdge G a b).egirth := by
  classical
  refine (ENat.add_one_le_iff (ENat.natCast_ne_top g)).mp (le_egirth.mpr ?_)
  intro z w hc
  refine (ENat.add_one_le_iff (ENat.natCast_ne_top g)).mpr ?_
  by_cases he : s(a,b) ∈ w.edges
  · rcases splitEdge w he with ⟨p, e, q, rfl⟩ | ⟨p, e, q, rfl⟩
    · have hd' : (g : ℕ∞) ≤ G.edist b a := by rwa [edist_comm]
      exact ENat.natCast_lt_natCast.mpr (cycleLengthAfterAdd p e q rfl hc hd')
    · have he' : s(b,a) = s(a,b) := Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
      exact ENat.natCast_lt_natCast.mpr (cycleLengthAfterAdd p e q he' hc hd)
  · have hc' := hc.transfer (oldEdges he)
    simpa only [Walk.length_transfer] using hg.trans_le hc'.egirth_le_length

theorem deleteEdge_edist (hg : (g : ℕ∞) < G.egirth) (hxy : G.Adj x y) :
    (g : ℕ∞) ≤ (G.deleteEdges ({s(x,y)} : Set (Sym2 V))).edist x y := by
  classical
  let H := G.deleteEdges ({s(x,y)} : Set (Sym2 V))
  have hHG : H ≤ G := G.deleteEdges_le _
  change (g : ℕ∞) ≤ H.edist x y
  by_contra! hf
  have hf' : H.edist y x < (g : ℕ∞) := by rwa [edist_comm]
  obtain ⟨w, hw⟩ := shortWalk hf'
  let p := w.bypass.mapLe hHG
  have hp : s(x,y) ∉ p.edges := by
    simp only [p, Walk.edges_mapLe_eq_edges]
    intro he
    have hm := w.bypass.edges_subset_edgeSet he
    change s(x,y) ∈ (G.deleteEdges _).edgeSet at hm
    rw [edgeSet_deleteEdges] at hm
    exact hm.2 (Set.mem_singleton _)
  have hc : (Walk.cons hxy p).IsCycle :=
    (Walk.cons_isCycle_iff p hxy).mpr ⟨w.bypass_isPath.mapLe _, hp⟩
  have hlen : g < (Walk.cons hxy p).length :=
    ENat.natCast_lt_natCast.mp (hg.trans_le hc.egirth_le_length)
  simp only [Walk.length_cons, p, Walk.length_mapLe] at hlen
  have hshort := w.length_bypass_le_length
  omega

private theorem shortWalkOfAdd (w : (addEdge G a b).Walk x y)
    (ha : (g : ℕ∞) ≤ G.edist x a) (hb : (g : ℕ∞) ≤ G.edist x b)
    (hw : w.length < g) : ∃ p : G.Walk x y, p.length = w.length := by
  refine (Walk.concatRec
    (motive := fun u v p =>
      (g : ℕ∞) ≤ G.edist u a → (g : ℕ∞) ≤ G.edist u b → p.length < g →
      ∃ q : G.Walk u v, q.length = p.length)
    ?_ ?_ w) ha hb hw
  · intro u _ _ _
    exact ⟨.nil, rfl⟩
  · intro u v z p e ih ha hb hp
    have hlen : p.length < g := by
      rw [Walk.length_concat] at hp
      omega
    obtain ⟨q, hq⟩ := ih ha hb hlen
    rcases addEdge_adj.mp e with he | ⟨he, _⟩
    · exact ⟨q.concat he, by simp only [Walk.length_concat, hq]⟩
    · have hdist : G.edist u v < (g : ℕ∞) :=
        q.edist_le.trans_lt (ENat.natCast_lt_natCast.mpr (hq ▸ hlen))
      rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (not_lt_of_ge ha hdist).elim
      · exact (not_lt_of_ge hb hdist).elim

theorem swap_egirth (hg : (g : ℕ∞) < G.egirth) (hxy : G.Adj x y) (hay : a ≠ y)
    (hxb : x ≠ b) (hxa : (g : ℕ∞) < G.edist x a)
    (hxbFar : (g : ℕ∞) < G.edist x b) : (g : ℕ∞) < (swap G x y a b).egirth := by
  let H := G.deleteEdges ({s(x,y)} : Set (Sym2 V))
  have hHG : H ≤ G := G.deleteEdges_le _
  have hH : (g : ℕ∞) < H.egirth := hg.trans_le (egirth_anti hHG)
  have ha : (g : ℕ∞) ≤ H.edist a y := by
    by_contra! hf
    obtain ⟨p, hp⟩ := shortWalk hf
    let q := (p.mapLe hHG).concat hxy.symm
    have hlen : q.length ≤ g := by
      simp only [q, Walk.length_concat, Walk.length_mapLe]
      omega
    have hdist : G.edist a x ≤ (g : ℕ∞) := q.edist_le.trans (ENat.natCast_le_natCast.mpr hlen)
    rw [edist_comm] at hdist
    exact (not_le_of_gt hxa) hdist
  let K := addEdge H a y
  have hK : (g : ℕ∞) < K.egirth := addEdge_egirth hH hay ha
  have hb : (g : ℕ∞) ≤ K.edist x b := by
    by_contra! hf
    obtain ⟨p, hp⟩ := shortWalk hf
    have hxa' : (g : ℕ∞) ≤ H.edist x a := hxa.le.trans (edist_anti hHG)
    have hxy' : (g : ℕ∞) ≤ H.edist x y := deleteEdge_edist hg hxy
    obtain ⟨q, hq⟩ := shortWalkOfAdd p hxa' hxy' hp
    have hlen : q.length < g := hq ▸ hp
    have hdist : G.edist x b ≤ (q.length : ℕ∞) := (edist_anti hHG).trans q.edist_le
    exact (not_lt_of_ge hxbFar.le) (hdist.trans_lt (ENat.natCast_lt_natCast.mpr hlen))
  exact addEdge_egirth hK hxb hb

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Rewire

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Existence

open scoped BigOperators ENat

abbrev V (n : Nat) := Fin n ⊕ Fin n

def Bip {n : Nat} (G : SimpleGraph (V n)) : Prop :=
  ∀ {u v}, G.Adj u v →
    (∃ a b, u = Sum.inl a ∧ v = Sum.inr b) ∨ (∃ a b, u = Sum.inr b ∧ v = Sum.inl a)

def Cap {n : Nat} (G : SimpleGraph (V n)) : Prop :=
  ∀ x, (G.neighborSet x).ncard ≤ 3

private def leftEmbedding (n : Nat) : Fin n ↪ V n := ⟨Sum.inl, Sum.inl_injective⟩

private def rightEmbedding (n : Nat) : Fin n ↪ V n := ⟨Sum.inr, Sum.inr_injective⟩

private theorem bipartite {n : Nat} {G : SimpleGraph (V n)} (h : Bip G) :
    G.IsBipartiteWith ↑(Finset.univ.map (leftEmbedding n))
      ↑(Finset.univ.map (rightEmbedding n)) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro u hl hr
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hl
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hr
    change Sum.inl a = u at ha
    change Sum.inr b = u at hb
    cases ha.trans hb.symm
  · intro u w huw
    rcases h huw with ⟨a,b,rfl,rfl⟩ | ⟨a,b,rfl,rfl⟩
    · exact Or.inl ⟨Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩,
        Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩
    · exact Or.inr ⟨Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩,
        Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩

private noncomputable def edgeCount {n : Nat} (G : SimpleGraph (V n)) : Nat := G.edgeSet.ncard

private theorem sum_left {n : Nat} {G : SimpleGraph (V n)} (h : Bip G) :
    (∑ a : Fin n, (G.neighborSet (Sum.inl a)).ncard) = edgeCount G := by
  classical
  simpa only [Finset.sum_map, leftEmbedding, Function.Embedding.coeFn_mk,
    SimpleGraph.ncard_neighborSet, edgeCount, SimpleGraph.edgeFinset, Set.toFinset_card,
    Set.fintypeCard_eq_ncard]
    using G.isBipartiteWith_sum_degrees_eq_card_edges (bipartite h)

private theorem sum_right {n : Nat} {G : SimpleGraph (V n)} (h : Bip G) :
    (∑ b : Fin n, (G.neighborSet (Sum.inr b)).ncard) = edgeCount G := by
  classical
  simpa only [Finset.sum_map, rightEmbedding, Function.Embedding.coeFn_mk,
    SimpleGraph.ncard_neighborSet, edgeCount, SimpleGraph.edgeFinset, Set.toFinset_card,
    Set.fintypeCard_eq_ncard]
    using G.isBipartiteWith_sum_degrees_eq_card_edges' (bipartite h)

private theorem deficient {n : Nat} {G : SimpleGraph (V n)} (hbip : Bip G) (hcap : Cap G)
    (hdef : ∃ u, (G.neighborSet u).ncard < 3) :
    ∃ a b : Fin n, (G.neighborSet (Sum.inl a)).ncard < 3 ∧
      (G.neighborSet (Sum.inr b)).ncard < 3 := by
  have fewer : edgeCount G < n * 3 := by
    obtain ⟨u, hu⟩ := hdef
    cases u with
    | inl a =>
        rw [← sum_left hbip]
        simpa using (Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun a => (G.neighborSet (Sum.inl a)).ncard)
          (g := fun _ => 3) (fun a _ => hcap (Sum.inl a))
          ⟨a,Finset.mem_univ _,hu⟩)
    | inr b =>
        rw [← sum_right hbip]
        simpa using (Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun b => (G.neighborSet (Sum.inr b)).ncard)
          (g := fun _ => 3) (fun b _ => hcap (Sum.inr b))
          ⟨b,Finset.mem_univ _,hu⟩)
  have leftExists : ∃ a : Fin n, (G.neighborSet (Sum.inl a)).ncard < 3 := by
    by_contra! none
    have equal (a : Fin n) : (G.neighborSet (Sum.inl a)).ncard = 3 :=
      Nat.le_antisymm (hcap _) (none a)
    rw [← sum_left hbip] at fewer
    simp [equal] at fewer
  have rightExists : ∃ b : Fin n, (G.neighborSet (Sum.inr b)).ncard < 3 := by
    by_contra! none
    have equal (b : Fin n) : (G.neighborSet (Sum.inr b)).ncard = 3 :=
      Nat.le_antisymm (hcap _) (none b)
    rw [← sum_right hbip] at fewer
    simp [equal] at fewer
  obtain ⟨a,ha⟩ := leftExists
  obtain ⟨b,hb⟩ := rightExists
  exact ⟨a,b,ha,hb⟩

private theorem exists_maximal (n g : Nat) :
    ∃ G : SimpleGraph (V n), Bip G ∧ Cap G ∧ (g : ℕ∞) < G.egirth ∧
      ∀ H : SimpleGraph (V n), Bip H → Cap H → (g : ℕ∞) < H.egirth →
        edgeCount H ≤ edgeCount G := by
  classical
  let admissible (G : SimpleGraph (V n)) : Prop := Bip G ∧ Cap G ∧ (g : ℕ∞) < G.egirth
  let graphs := (Finset.univ : Finset (SimpleGraph (V n))).filter admissible
  have botok : admissible ⊥ := by
    refine ⟨?_, ?_, by simp⟩
    · intro a b ha
      simp at ha
    · intro a
      simp
  obtain ⟨G,hG,maximal⟩ := Finset.exists_max_image graphs edgeCount
    ⟨⊥,Finset.mem_filter.mpr ⟨Finset.mem_univ _,botok⟩⟩
  obtain ⟨hb,hc,hg⟩ := (Finset.mem_filter.mp hG).2
  exact ⟨G,hb,hc,hg,fun H b c d =>
    maximal H (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,c,d⟩)⟩

private theorem add_adj {n : Nat} {G : SimpleGraph (V n)} {a b u w : V n}
    (hab : a ≠ b) : (Rewire.addEdge G a b).Adj u w ↔
      G.Adj u w ∨ (u = a ∧ w = b) ∨ (u = b ∧ w = a) := by
  simp only [Rewire.addEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨h,_⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl,rfl⟩,hab⟩
    · exact Or.inr ⟨Or.inr ⟨rfl,rfl⟩,hab.symm⟩

private theorem left_ne_right {n : Nat} (a b : Fin n) :
    (Sum.inl a : V n) ≠ Sum.inr b := Sum.inl_ne_inr

private theorem add_bip {n : Nat} {G : SimpleGraph (V n)} (hbip : Bip G) (a b : Fin n) :
    Bip (Rewire.addEdge G (Sum.inl a) (Sum.inr b)) := by
  intro u w h
  rcases (add_adj (left_ne_right a b)).mp h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hbip h
  · exact Or.inl ⟨a,b,rfl,rfl⟩
  · exact Or.inr ⟨a,b,rfl,rfl⟩

private theorem add_neighbor_left {n : Nat} (G : SimpleGraph (V n)) {a b : V n}
    (hne : a ≠ b) : (Rewire.addEdge G a b).neighborSet a = insert b (G.neighborSet a) := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, add_adj hne,
    eq_self, true_and, hne, false_and, or_false]
  exact or_comm

private theorem add_neighbor_right {n : Nat} (G : SimpleGraph (V n)) {a b : V n}
    (hne : a ≠ b) : (Rewire.addEdge G a b).neighborSet b = insert a (G.neighborSet b) := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, add_adj hne,
    eq_self, true_and, hne.symm, false_and, false_or]
  exact or_comm

private theorem add_neighbor_other {n : Nat} (G : SimpleGraph (V n)) {a b u : V n}
    (hne : a ≠ b) (hua : u ≠ a) (hub : u ≠ b) :
    (Rewire.addEdge G a b).neighborSet u = G.neighborSet u := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, add_adj hne, hua, hub, false_and, or_false]

private theorem add_cap {n : Nat} {G : SimpleGraph (V n)} (hcap : Cap G) {a b : V n}
    (hne : a ≠ b) (ha : (G.neighborSet a).ncard < 3) (hb : (G.neighborSet b).ncard < 3) :
    Cap (Rewire.addEdge G a b) := by
  intro u
  by_cases hua : u = a
  · subst u
    rw [add_neighbor_left G hne]
    exact (Set.ncard_insert_le _ _).trans (by omega)
  by_cases hub : u = b
  · subst u
    rw [add_neighbor_right G hne]
    exact (Set.ncard_insert_le _ _).trans (by omega)
  rw [add_neighbor_other G hne hua hub]
  exact hcap u

private theorem add_count {n : Nat} {G : SimpleGraph (V n)} {a b : V n}
    (hne : a ≠ b) (hn : ¬ G.Adj a b) :
    edgeCount (Rewire.addEdge G a b) = edgeCount G + 1 := by
  have hd : s(a,b) ∉ Sym2.diagSet := by
    simpa only [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] using hne
  have singleton : ({s(a,b)} : Set (Sym2 (V n))) \ Sym2.diagSet = {s(a,b)} := by
    ext e
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨And.left, fun he => ⟨he, he.symm ▸ hd⟩⟩
  unfold edgeCount Rewire.addEdge
  rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet, singleton, Set.union_singleton]
  exact Set.ncard_insert_of_notMem (by simpa only [SimpleGraph.mem_edgeSet] using hn)

private theorem del_neighbor_left {n : Nat} (G : SimpleGraph (V n)) {x y : V n}
    (hne : x ≠ y) :
    (G.deleteEdges ({s(x,y)} : Set (Sym2 (V n)))).neighborSet x = G.neighborSet x \ {y} := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_sdiff,
    Set.mem_singleton_iff, Sym2.eq_iff, eq_self, true_and, hne, false_and, or_false]

private theorem del_neighbor_right {n : Nat} (G : SimpleGraph (V n)) {x y : V n}
    (hne : x ≠ y) :
    (G.deleteEdges ({s(x,y)} : Set (Sym2 (V n)))).neighborSet y = G.neighborSet y \ {x} := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_sdiff,
    Set.mem_singleton_iff, Sym2.eq_iff, eq_self, true_and, hne.symm, false_and, false_or]

private theorem swap_bip {n : Nat} {G : SimpleGraph (V n)} (hbip : Bip G)
    (x y a b : Fin n) : Bip (Rewire.swap G (Sum.inl x) (Sum.inr y) (Sum.inl a) (Sum.inr b)) := by
  have deleted : Bip (G.deleteEdges ({s((Sum.inl x : V n),Sum.inr y)} : Set (Sym2 (V n)))) := by
    intro u w h
    exact hbip (SimpleGraph.deleteEdges_adj.mp h).1
  intro u w h
  exact add_bip (fun {_ _} hadj => add_bip deleted a y hadj) x b h

private theorem swap_cap {n : Nat} {G : SimpleGraph (V n)} (hcap : Cap G)
    {x y a b : Fin n} (hxa : x ≠ a) (hby : b ≠ y)
    (hxy : G.Adj (Sum.inl x) (Sum.inr y))
    (ha : (G.neighborSet (Sum.inl a)).ncard < 3)
    (hb : (G.neighborSet (Sum.inr b)).ncard < 3) :
    Cap (Rewire.swap G (Sum.inl x) (Sum.inr y) (Sum.inl a) (Sum.inr b)) := by
  let H := G.deleteEdges ({s((Sum.inl x : V n),Sum.inr y)} : Set (Sym2 (V n)))
  have hle : H ≤ G := G.deleteEdges_le _
  have hdeg (u : V n) : (H.neighborSet u).ncard ≤ (G.neighborSet u).ncard :=
    Set.ncard_le_ncard fun _ h => hle h
  have hH : Cap H := fun u => (hdeg u).trans (hcap u)
  have hne := left_ne_right x y
  have htightX : (H.neighborSet (Sum.inl x)).ncard < 3 := by
    change ((G.deleteEdges _).neighborSet (Sum.inl x)).ncard < 3
    rw [del_neighbor_left G hne]
    have hd := Set.ncard_sdiff_singleton_add_one (show Sum.inr y ∈ G.neighborSet (Sum.inl x) from hxy)
    have hOld := hcap (Sum.inl x)
    exact (by omega : (G.neighborSet (Sum.inl x) \ {Sum.inr y}).ncard < 3)
  have htightY : (H.neighborSet (Sum.inr y)).ncard < 3 := by
    change ((G.deleteEdges _).neighborSet (Sum.inr y)).ncard < 3
    rw [del_neighbor_right G hne]
    have hd := Set.ncard_sdiff_singleton_add_one (show Sum.inl x ∈ G.neighborSet (Sum.inr y) from hxy.symm)
    have hOld := hcap (Sum.inr y)
    exact (by omega : (G.neighborSet (Sum.inr y) \ {Sum.inl x}).ncard < 3)
  let K := Rewire.addEdge H (Sum.inl a) (Sum.inr y)
  have hK : Cap K := add_cap hH (left_ne_right a y) ((hdeg _).trans_lt ha) htightY
  have hxK : (K.neighborSet (Sum.inl x)).ncard < 3 := by
    change ((Rewire.addEdge H _ _).neighborSet (Sum.inl x)).ncard < 3
    rw [add_neighbor_other H (left_ne_right a y)
      (fun eq => hxa (Sum.inl.inj eq)) (left_ne_right x y)]
    exact htightX
  have hbK : (K.neighborSet (Sum.inr b)).ncard < 3 := by
    change ((Rewire.addEdge H _ _).neighborSet (Sum.inr b)).ncard < 3
    rw [add_neighbor_other H (left_ne_right a y) (left_ne_right a b).symm
      (fun eq => hby (Sum.inr.inj eq))]
    exact (hdeg _).trans_lt hb
  exact add_cap hK (left_ne_right x b) hxK hbK

private theorem swap_count {n : Nat} {G : SimpleGraph (V n)} {x y a b : Fin n}
    (hxa : x ≠ a) (hxy : G.Adj (Sum.inl x) (Sum.inr y))
    (hay : ¬ G.Adj (Sum.inl a) (Sum.inr y)) (hxb : ¬ G.Adj (Sum.inl x) (Sum.inr b)) :
    edgeCount (Rewire.swap G (Sum.inl x) (Sum.inr y) (Sum.inl a) (Sum.inr b)) = edgeCount G + 1 := by
  let H := G.deleteEdges ({s((Sum.inl x : V n),Sum.inr y)} : Set (Sym2 (V n)))
  let K := Rewire.addEdge H (Sum.inl a) (Sum.inr y)
  have hle : H ≤ G := G.deleteEdges_le _
  have hdel : edgeCount H + 1 = edgeCount G := by
    change (G.deleteEdges _).edgeSet.ncard + 1 = G.edgeSet.ncard
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_add_one (show s((Sum.inl x : V n),Sum.inr y) ∈ G.edgeSet from hxy)
  have hfirst : edgeCount K = edgeCount H + 1 := add_count (left_ne_right a y) (fun h => hay (hle h))
  have hnon : ¬ K.Adj (Sum.inl x) (Sum.inr b) := by
    intro h
    rcases (add_adj (left_ne_right a y)).mp h with h | ⟨he,_⟩ | ⟨he,_⟩
    · exact hxb (hle h)
    · exact hxa (Sum.inl.inj he)
    · exact left_ne_right x y he
  change edgeCount (Rewire.addEdge K (Sum.inl x) (Sum.inr b)) = edgeCount G + 1
  rw [add_count (left_ne_right x b) hnon, hfirst, hdel]

private theorem far_left (g : Nat) {G : SimpleGraph (V (8*2^g))} (hcap : Cap G)
    (a b : V (8*2^g)) : ∃ x : Fin (8*2^g),
      (g : ℕ∞) < G.edist (Sum.inl x) a ∧ (g : ℕ∞) < G.edist (Sum.inl x) b := by
  have far {u c : V (8*2^g)} (h : u ∉ G.ball c (g+1 : ℕ∞)) :
      (g : ℕ∞) < G.edist u c := by
    apply (ENat.add_one_le_iff (ENat.natCast_ne_top g)).mp
    exact le_of_not_gt (fun ht => h (SimpleGraph.mem_ball.mpr ht))
  by_contra hn
  have included : Set.range (Sum.inl : Fin (8*2^g) → V (8*2^g)) ⊆
      G.ball a (g+1 : ℕ∞) ∪ G.ball b (g+1 : ℕ∞) := by
    rintro _ ⟨x,rfl⟩
    by_cases ha : (Sum.inl x : V (8*2^g)) ∈ G.ball a (g+1 : ℕ∞)
    · exact Or.inl ha
    by_cases hb : (Sum.inl x : V (8*2^g)) ∈ G.ball b (g+1 : ℕ∞)
    · exact Or.inr hb
    exact (hn ⟨x, far ha, far hb⟩).elim
  have cards := (Set.ncard_le_ncard included).trans (Set.ncard_union_le _ _)
  have leftCard : (Set.range (Sum.inl : Fin (8*2^g) → V (8*2^g))).ncard = 8*2^g := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  rw [leftCard] at cards
  have nearA := Ball.ncard_ball_le G hcap a g
  have nearB := Ball.ncard_ball_le G hcap b g
  have powPos : 0 < 2^g := by positivity
  omega

private theorem nonadj_of_far {n g : Nat} (hg : 2 ≤ g) {G : SimpleGraph (V n)}
    {a b : V n} (far : (g : ℕ∞) ≤ G.edist a b) : ¬ G.Adj a b := by
  intro h
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr h] at far
  have short : g ≤ 1 := ENat.natCast_le_natCast.mp far
  omega

theorem cubic (g : Nat) (hg : 2 ≤ g) : ∃ G : SimpleGraph (V (8*2^g)), Bip G ∧
    (∀ x, (G.neighborSet x).ncard = 3) ∧ (g : ℕ∞) < G.egirth := by
  obtain ⟨G,hbip,hcap,hgirth,maximal⟩ := exists_maximal (8*2^g) g
  refine ⟨G,hbip,?_,hgirth⟩
  have noFarDeficiency {a b : Fin (8*2^g)}
      (ha : (G.neighborSet (Sum.inl a)).ncard < 3)
      (hb : (G.neighborSet (Sum.inr b)).ncard < 3)
      (far : (g : ℕ∞) ≤ G.edist (Sum.inl a) (Sum.inr b)) : False := by
    have hne := left_ne_right a b
    have hcount := maximal _ (add_bip hbip a b) (add_cap hcap hne ha hb)
      (Rewire.addEdge_egirth hgirth hne far)
    rw [add_count hne (nonadj_of_far hg far)] at hcount
    omega
  intro u
  by_contra hbad
  have small : (G.neighborSet u).ncard < 3 := lt_of_le_of_ne (hcap u) hbad
  obtain ⟨a,b,ha,hb⟩ := deficient hbip hcap ⟨u,small⟩
  obtain ⟨x,hxa,hxb⟩ := far_left g hcap (Sum.inl a) (Sum.inr b)
  have degX : (G.neighborSet (Sum.inl x)).ncard = 3 := by
    apply Nat.le_antisymm (hcap _)
    by_contra! hsmall
    exact noFarDeficiency hsmall hb hxb.le
  have existsNeighbor : ∃ y : Fin (8*2^g), G.Adj (Sum.inl x) (Sum.inr y) := by
    have positive : 0 < (G.neighborSet (Sum.inl x)).ncard := by
      rw [degX]
      decide
    obtain ⟨w, hw⟩ := (Set.ncard_pos (s := G.neighborSet (Sum.inl x))).mp positive
    have hw' : G.Adj (Sum.inl x) w := hw
    rcases hbip hw' with ⟨_,y,_,rfl⟩ | ⟨_,_,he,_⟩
    · exact ⟨y,hw'⟩
    · cases he
  obtain ⟨y,hxy⟩ := existsNeighbor
  have hxne : x ≠ a := by
    intro he
    subst x
    simp at hxa
  have hxbNot := nonadj_of_far hg hxb.le
  have hyne : b ≠ y := by
    intro he
    subst b
    exact hxbNot hxy
  have hayNot : ¬ G.Adj (Sum.inl a) (Sum.inr y) := by
    intro hay
    have triangle := SimpleGraph.edist_triangle (G := G)
      (u := Sum.inl x) (v := Sum.inr y) (w := Sum.inl a)
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxy, SimpleGraph.edist_eq_one_iff_adj.mpr hay.symm]
      at triangle
    have htwo : (2 : ℕ∞) ≤ (g : ℕ∞) := ENat.natCast_le_natCast.mpr hg
    exact (not_le_of_gt hxa) (triangle.trans htwo)
  have hcount := maximal _ (swap_bip hbip x y a b) (swap_cap hcap hxne hyne hxy ha hb)
    (Rewire.swap_egirth hgirth hxy (left_ne_right a y) (left_ne_right x b) hxa hxb)
  rw [swap_count hxne hxy hayNot hxbNot] at hcount
  omega

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Existence

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Colors

open Finset
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def nb (r : A → B → Prop) (a : A) : Finset B := by
  classical
  exact Finset.univ.filter (r a)

omit [Fintype A] in
theorem mem_nb (r : A → B → Prop) (a : A) (b : B) : b ∈ nb r a ↔ r a b := by
  classical
  simp [nb]

private theorem matching {r : A → B → Prop} {k : Nat} (hk : 0 < k)
    (rows : ∀ a, (nb r a).card = k)
    (cols : ∀ b, (nb (fun b a => r a b) b).card ≤ k) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, r a (f a) := by
  classical
  have hall (S : Finset A) : S.card ≤ (S.biUnion (nb r)).card := by
    let T := S.biUnion (nb r)
    have hrow (a : A) (ha : a ∈ S) : (T.filter (r a)).card = k := by
      have eq : T.filter (r a) = nb r a := by
        ext b
        rw [Finset.mem_filter, mem_nb]
        refine ⟨And.right, fun h => ⟨?_,h⟩⟩
        exact Finset.mem_biUnion.mpr ⟨a,ha,(mem_nb r a b).mpr h⟩
      rw [eq,rows a]
    have hcol (b : B) : (S.filter (fun a => r a b)).card ≤ k := by
      apply (Finset.card_le_card (t := nb (fun b a => r a b) b) ?_).trans (cols b)
      intro a ha
      exact (mem_nb (fun b a => r a b) b a).2 (Finset.mem_filter.mp ha).2
    have count : (∑ a ∈ S, (T.filter (r a)).card) =
        ∑ b ∈ T, (S.filter (fun a => r a b)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have bound : S.card*k ≤ T.card*k := by
      calc
        S.card*k = ∑ a ∈ S, (T.filter (r a)).card := (Finset.sum_const_nat hrow).symm
        _ = ∑ b ∈ T, (S.filter (fun a => r a b)).card := count
        _ ≤ ∑ _b ∈ T, k := Finset.sum_le_sum (fun b _ => hcol b)
        _ = T.card*k := by simp
    exact Nat.le_of_mul_le_mul_right bound hk
  obtain ⟨f,finj,good⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (nb r)).1 hall
  exact ⟨f,finj,fun a => (mem_nb r a (f a)).mp (good a)⟩

theorem regularMatch {r : A → B → Prop} {k : Nat} (hk : 0 < k)
    (rows : ∀ a, (nb r a).card = k) (cols : ∀ b, (nb (fun b a => r a b) b).card = k) :
    ∃ e : A ≃ B, ∀ a, r a (e a) := by
  obtain ⟨f,fi,hf⟩ := matching hk rows (fun b => (cols b).le)
  obtain ⟨g,gi,hg⟩ := matching (r := fun b a => r a b) hk cols (fun a => (rows a).le)
  obtain ⟨h,hbij,hh⟩ := Function.Embedding.schroeder_bernstein_of_rel
    (f:=f) (g:=g) fi gi r hf hg
  exact ⟨Equiv.ofBijective h hbij,hh⟩

def drop (r : A → B → Prop) (e : A ≃ B) (a : A) (b : B) : Prop :=
  r a b ∧ e a ≠ b

theorem drop_rows (r : A → B → Prop) (e : A ≃ B) (he : ∀ a, r a (e a))
    (a : A) : (nb (drop r e) a).card = (nb r a).card - 1 := by
  classical
  have eq : nb (drop r e) a = (nb r a).erase (e a) := by
    ext b
    simp only [mem_nb, Finset.mem_erase, drop]
    exact ⟨fun h => ⟨Ne.symm h.2,h.1⟩, fun h => ⟨h.2,Ne.symm h.1⟩⟩
  rw [eq,Finset.card_erase_of_mem ((mem_nb r a (e a)).mpr (he a))]

theorem drop_cols (r : A → B → Prop) (e : A ≃ B) (he : ∀ a, r a (e a))
    (b : B) : (nb (fun b a => drop r e a b) b).card = (nb (fun b a => r a b) b).card - 1 := by
  classical
  have eq : nb (fun b a => drop r e a b) b = (nb (fun b a => r a b) b).erase (e.symm b) := by
    ext a
    simp only [mem_nb, Finset.mem_erase, drop]
    have eq' : e a = b ↔ a = e.symm b := (e.eq_symm_apply).symm
    exact ⟨fun h => ⟨fun k => h.2 (eq'.mpr k),h.1⟩, fun h => ⟨h.2,fun k => h.1 (eq'.mp k)⟩⟩
  rw [eq,Finset.card_erase_of_mem]
  exact (mem_nb (fun b a => r a b) b (e.symm b)).mpr (by simpa using he (e.symm b))

theorem coloring {r : A → B → Prop}
    (rows : ∀ a, (nb r a).card = 3) (cols : ∀ b, (nb (fun b a => r a b) b).card = 3) :
    ∃ e : Fin 3 → A ≃ B, (∀ i a, r a (e i a)) ∧
      (∀ a, Function.Injective (fun i => e i a)) ∧
      ∀ a b, r a b → ∃ i, e i a = b := by
  classical
  obtain ⟨e0,h0⟩ := regularMatch (by decide : 0 < 3) rows cols
  let r1 := drop r e0
  have row1 (a : A) : (nb r1 a).card = 2 := by rw [drop_rows r e0 h0,rows a]
  have col1 (b : B) : (nb (fun b a => r1 a b) b).card = 2 := by rw [drop_cols r e0 h0,cols b]
  obtain ⟨e1,h1⟩ := regularMatch (by decide : 0 < 2) row1 col1
  let r2 := drop r1 e1
  have row2 (a : A) : (nb r2 a).card = 1 := by rw [drop_rows r1 e1 h1,row1 a]
  have col2 (b : B) : (nb (fun b a => r2 a b) b).card = 1 := by rw [drop_cols r1 e1 h1,col1 b]
  obtain ⟨e2,h2⟩ := regularMatch (by decide : 0 < 1) row2 col2
  let e : Fin 3 → (A ≃ B) := ![e0,e1,e2]
  have good (i : Fin 3) (a : A) : r a (e i a) := by
    fin_cases i
    · exact h0 a
    · exact (h1 a).1
    · exact (h2 a).1.1
  have distinct (a : A) : Function.Injective (fun i => e i a) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact False.elim ((h1 a).2 hij)
      | exact False.elim ((h1 a).2 hij.symm)
      | exact False.elim ((h2 a).1.2 hij)
      | exact False.elim ((h2 a).1.2 hij.symm)
      | exact False.elim ((h2 a).2 hij)
      | exact False.elim ((h2 a).2 hij.symm)
  refine ⟨e,good,distinct,?_⟩
  intro a b hb
  have eq : Finset.univ.image (fun i => e i a) = nb r a := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
      exact (mem_nb r a _).mpr (good i a)
    · rw [Finset.card_image_of_injective _ (distinct a), rows a, Finset.card_univ, Fintype.card_fin]
  have bm : b ∈ Finset.univ.image (fun i => e i a) := eq ▸ (mem_nb r a b).mpr hb
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp bm
  exact ⟨i,hi⟩

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Colors

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Component

open SimpleGraph Existence

variable {n : Nat} {G : SimpleGraph (V n)}

private abbrev Left (C : G.ConnectedComponent) := {i : Fin n // Sum.inl i ∈ C.supp}
private abbrev Right (C : G.ConnectedComponent) := {i : Fin n // Sum.inr i ∈ C.supp}

private def sides (C : G.ConnectedComponent) : Left C ⊕ Right C ≃ C where
  toFun := Sum.elim (fun a => ⟨Sum.inl a.val,a.property⟩) (fun b => ⟨Sum.inr b.val,b.property⟩)
  invFun := fun x => match x with
    | ⟨Sum.inl a,ha⟩ => Sum.inl ⟨a,ha⟩
    | ⟨Sum.inr b,hb⟩ => Sum.inr ⟨b,hb⟩
  left_inv := by rintro (⟨a,ha⟩ | ⟨b,hb⟩) <;> rfl
  right_inv := by rintro ⟨(a | b),h⟩ <;> rfl

private def relat (C : G.ConnectedComponent) (a : Left C) (b : Right C) :=
  G.Adj (Sum.inl a.val) (Sum.inr b.val)

private theorem row_ncard (C : G.ConnectedComponent) (hb : Bip G) (a : Left C) :
    {b : Right C | relat C a b}.ncard = (G.neighborSet (Sum.inl a.val)).ncard := by
  apply Set.BijOn.ncard_eq (f := fun b : Right C => Sum.inr b.val)
  refine ⟨fun _ hb => hb, ?_, ?_⟩
  · intro b _ c _ h
    exact Subtype.ext (Sum.inr.inj h)
  · intro x hx
    rcases hb hx with ⟨_,b,_,rfl⟩ | ⟨_,_,hf,_⟩
    · let b' : Right C := ⟨b,C.mem_supp_of_adj_mem_supp a.property hx⟩
      exact ⟨b',hx,rfl⟩
    · cases hf

private theorem col_ncard (C : G.ConnectedComponent) (hb : Bip G) (b : Right C) :
    {a : Left C | relat C a b}.ncard = (G.neighborSet (Sum.inr b.val)).ncard := by
  apply Set.BijOn.ncard_eq (f := fun a : Left C => Sum.inl a.val)
  refine ⟨fun _ h => SimpleGraph.Adj.symm h, ?_, ?_⟩
  · intro a _ c _ h
    exact Subtype.ext (Sum.inl.inj h)
  · intro x hx
    rcases hb hx with ⟨_,_,hf,_⟩ | ⟨a,_,_,rfl⟩
    · cases hf
    · let a' : Left C := ⟨a,C.mem_supp_of_adj_mem_supp b.property hx⟩
      exact ⟨a',SimpleGraph.Adj.symm hx,rfl⟩

def Colored {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) (u v : V s) : Prop :=
  ∃ x : Fin s, ∃ i : Fin 3,
    (u = Sum.inl x ∧ v = Sum.inr (e i x)) ∨ (v = Sum.inl x ∧ u = Sum.inr (e i x))

theorem model (hb : Bip G) (degree : ∀ x, (G.neighborSet x).ncard = 3) (root : Fin n) :
    ∃ s : Nat, 0 < s ∧ s ≤ n ∧
      ∃ (emb : V s ↪ V n) (e : Fin 3 → Equiv.Perm (Fin s)),
        (G.comap emb).Preconnected ∧ (∀ u v, (G.comap emb).Adj u v ↔ Colored e u v) ∧
        (∀ x, Function.Injective (fun i => e i x)) := by
  classical
  let C := G.connectedComponentMk (Sum.inl root)
  letI : Fintype (Left C) := Fintype.ofFinite _
  letI : Fintype (Right C) := Fintype.ofFinite _
  have rows (a : Left C) : (Colors.nb (relat C) a).card = 3 := by
    have eq : (Colors.nb (relat C) a : Set (Right C)) = {b | relat C a b} := by
      ext b
      exact Colors.mem_nb _ _ _
    rw [← Set.ncard_coe_finset, eq,row_ncard C hb a,degree]
  have cols (b : Right C) : (Colors.nb (fun b a => relat C a b) b).card = 3 := by
    have eq : (Colors.nb (fun b a => relat C a b) b : Set (Left C)) = {a | relat C a b} := by
      ext a
      exact Colors.mem_nb _ _ _
    rw [← Set.ncard_coe_finset,eq,col_ncard C hb b,degree]
  obtain ⟨f,good,distinct,allEdges⟩ := Colors.coloring rows cols
  let s := Fintype.card (Left C)
  let lo : Left C ≃ Fin s := Fintype.equivFin _
  let ro : Right C ≃ Fin s := (f 0).symm.trans lo
  let turn : V s ≃ C := (Equiv.sumCongr lo.symm ro.symm).trans (sides C)
  let emb : V s ↪ V n := turn.toEmbedding.trans (Function.Embedding.subtype (· ∈ C.supp))
  let e (i : Fin 3) : Equiv.Perm (Fin s) := lo.symm.trans ((f i).trans ro)
  have hs : 0 < s := by
    let lroot : Left C := ⟨root,rfl⟩
    exact (lo lroot).isLt |> Nat.zero_lt_of_lt
  have hsize : s ≤ n := by
    change Fintype.card (Left C) ≤ n
    exact (Fintype.card_le_of_injective (Subtype.val : Left C → Fin n)
      Subtype.val_injective).trans_eq (Fintype.card_fin n)
  have hconn : (G.comap emb).Preconnected :=
    (SimpleGraph.Iso.comap turn C.toSimpleGraph).preconnected_iff.mpr C.connected_toSimpleGraph.preconnected
  refine ⟨s,hs,hsize,emb,e,hconn,?_,?_⟩
  · intro u v
    have lr (a b : Fin s) : (G.comap emb).Adj (Sum.inl a) (Sum.inr b) ↔ ∃ i, e i a = b := by
      change relat C (lo.symm a) (ro.symm b) ↔ _
      constructor
      · intro h
        obtain ⟨i,hi⟩ := allEdges _ _ h
        exact ⟨i, (congrArg ro hi).trans (ro.apply_symm_apply b)⟩
      · rintro ⟨i,hi⟩
        have hr : f i (lo.symm a) = ro.symm b := (ro.eq_symm_apply).mpr hi
        exact hr ▸ good i (lo.symm a)
    cases u with
    | inl a =>
        cases v with
        | inl b =>
            have no : ¬ (G.comap emb).Adj (Sum.inl a) (Sum.inl b) := by
              intro h
              rcases hb h with ⟨_,_,_,hc⟩ | ⟨_,_,hc,_⟩ <;> cases hc
            simpa [Colored] using no
        | inr b =>
            simpa [Colored,eq_comm] using lr a b
    | inr a =>
        cases v with
        | inl b =>
            rw [SimpleGraph.adj_comm]
            simpa [Colored,eq_comm] using lr b a
        | inr b =>
            have no : ¬ (G.comap emb).Adj (Sum.inr a) (Sum.inr b) := by
              intro h
              rcases hb h with ⟨_,_,hc,_⟩ | ⟨_,_,_,hc⟩ <;> cases hc
            simpa [Colored] using no
  · intro x i j he
    exact distinct (lo.symm x) (ro.injective he)

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Component

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Labels

def port (i : Fin 3) (j : Nat) : Prop := i = 0 ∧ j < 2
def inside (s : Nat) (i : Fin 3) (j : Nat) : Prop :=
  if i = 0 then j < s+1 else j < s

def label (right : Bool) (i : Fin 3) (k : Nat) : Nat :=
  if i = 0 then if k = 0 then right.toNat else k+1 else k

theorem label_injective (right : Bool) (i : Fin 3) :
    Function.Injective (label right i) := by
  intro k l h
  by_cases hi : i = 0
  · have hb : right.toNat ≤ 1 := by cases right <;> decide
    by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [label,hi,hk,hl] at h ⊢ <;> omega
  · simpa [label,hi] using h

theorem label_inside {s : Nat} (right : Bool) (i : Fin 3) (k : Fin s) :
    inside s i (label right i k.val) := by
  by_cases hi : i = 0
  · have hb : right.toNat ≤ 1 := by cases right <;> decide
    have hk := k.isLt
    by_cases hz : k.val = 0 <;> simp [label, inside, hi,hz] <;> omega
  · simpa [label, inside, hi] using k.isLt

theorem cross {s : Nat} (i : Fin 3) (a b : Fin s) :
    label false i a.val = label true i b.val ↔ a = b ∧ (i ≠ 0 ∨ a.val ≠ 0) := by
  by_cases hi : i = 0
  · by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    all_goals simp [label,hi,ha,hb,Fin.ext_iff] <;> omega
  · simp [label,hi,Fin.ext_iff]

theorem label_exists {s : Nat} (hs : 0 < s) (right : Bool) (i : Fin 3) (j : Nat)
    (hj : inside s i j) :
    (∃ k : Fin s, label right i k.val = j) ↔ ¬port i j ∨ j = right.toNat := by
  by_cases hi : i = 0
  · simp [inside,hi] at hj
    constructor
    · rintro ⟨k,rfl⟩
      by_cases hz : k.val = 0
      · exact Or.inr (by simp [label,hi,hz])
      · exact Or.inl (by
          simp [label,port,hi,hz])
    · rintro (h | rfl)
      · have h₂ : 2 ≤ j := by
          simp [port,hi] at h
          omega
        refine ⟨⟨j-1,by omega⟩,?_⟩
        simp [label,hi,show j-1 ≠ 0 by omega]
        omega
      · exact ⟨⟨0,hs⟩,by simp [label,hi]⟩
  · have hj' : j < s := by simpa [inside,hi] using hj
    simp [port,hi]
    exact ⟨⟨j,hj'⟩,by simp [label,hi]⟩

abbrev Triple := Fin 3 → Nat

def left {s : Nat} (x : Fin s) : Triple := fun i => label false i x.val

def right {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) (y : Fin s) : Triple :=
  fun i => label true i ((e i).symm y).val

def encode {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) : Fin s ⊕ Fin s → Triple :=
  Sum.elim left (right e)

theorem encode_injective {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) :
    Function.Injective (encode e) := by
  intro x y he
  cases x with
  | inl x =>
      cases y with
      | inl y =>
          have h : label false 1 x.val = label false 1 y.val := congrFun he 1
          exact congrArg Sum.inl (Fin.ext (label_injective false 1 h))
      | inr y =>
          have at1 : e 1 x = y := by
            have h : label false 1 x.val = label true 1 ((e 1).symm y).val := congrFun he 1
            have hh := (cross 1 x ((e 1).symm y)).mp h
            exact (congrArg (e 1) hh.1).trans ((e 1).apply_symm_apply y)
          have at2 : e 2 x = y := by
            have h : label false 2 x.val = label true 2 ((e 2).symm y).val := congrFun he 2
            have hh := (cross 2 x ((e 2).symm y)).mp h
            exact (congrArg (e 2) hh.1).trans ((e 2).apply_symm_apply y)
          have ec : (1 : Fin 3) = 2 := ed x (at1.trans at2.symm)
          exact False.elim ((by decide : (1 : Fin 3) ≠ 2) ec)
  | inr x =>
      cases y with
      | inl y =>
          have flip : encode e (Sum.inl y) = encode e (Sum.inr x) := he.symm
          have h1 := (cross 1 y ((e 1).symm x)).mp (congrFun flip 1)
          have h2 := (cross 2 y ((e 2).symm x)).mp (congrFun flip 2)
          have p1 := (congrArg (e 1) h1.1).trans ((e 1).apply_symm_apply x)
          have p2 := (congrArg (e 2) h2.1).trans ((e 2).apply_symm_apply x)
          have ec : (1 : Fin 3) = 2 := ed y (p1.trans p2.symm)
          exact False.elim ((by decide : (1 : Fin 3) ≠ 2) ec)
      | inr y =>
          have h : label true 1 ((e 1).symm x).val = label true 1 ((e 1).symm y).val :=
            congrFun he 1
          exact congrArg Sum.inr ((e 1).symm.injective (Fin.ext (label_injective true 1 h)))

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Labels

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Board

open Labels
open Classical

noncomputable section

def P {s : Nat} : Finset Triple :=
  Finset.univ.image (left (s := s))

def Q {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) : Finset Triple :=
  Finset.univ.image (right e)

def B {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) : Finset Triple :=
  P (s := s) ∪ Q e

theorem overall {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) :
    (B e).card = 2 * s ∧ (P (s := s)).card = s ∧ (Q e).card = s ∧
      Disjoint (P (s := s)) (Q e) ∧ P (s := s) ∪ Q e = B e := by
  have hinj := encode_injective e ed
  have hp : (P (s := s)).card = s := by
    have hinjP : Function.Injective (left (s := s)) := by
      intro x y h
      exact Sum.inl.inj (hinj (show encode e (.inl x) = encode e (.inl y) from h))
    simp only [P, Finset.card_image_of_injective _ hinjP, Finset.card_univ, Fintype.card_fin]
  have hq : (Q e).card = s := by
    have hinjQ : Function.Injective (right e) := by
      intro x y h
      exact Sum.inr.inj (hinj (show encode e (.inr x) = encode e (.inr y) from h))
    simp only [Q, Finset.card_image_of_injective _ hinjQ, Finset.card_univ, Fintype.card_fin]
  have hd : Disjoint (P (s := s)) (Q e) := by
    rw [Finset.disjoint_left]
    intro t hP hQ
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hQ
    have he : encode e (.inl x) = encode e (.inr y) := hy.symm
    cases hinj he
  refine ⟨?_, hp, hq, hd, rfl⟩
  rw [B, Finset.card_union_of_disjoint hd, hp, hq]
  omega

theorem range {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s))
    (t : Triple) (ht : t ∈ B e) (i : Fin 3) : inside s i (t i) := by
  rcases Finset.mem_union.mp ht with hP | hQ
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
    exact label_inside false i x
  · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hQ
    exact label_inside true i ((e i).symm y)

private theorem countImage {s : Nat} (f : Fin s → Triple) (i : Fin 3) (j : Nat)
    (hi : Function.Injective (fun x => f x i)) :
    ((Finset.univ.image f).filter (fun t => t i = j)).card =
      (if ∃ x : Fin s, f x i = j then 1 else 0) := by
  by_cases h : ∃ x : Fin s, f x i = j
  · obtain ⟨x, hx⟩ := h
    have he : ((Finset.univ.image f).filter (fun t => t i = j)) = {f x} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨y, rfl⟩, hy⟩
        exact congrArg f (hi (hy.trans hx.symm))
      · rintro rfl
        exact ⟨⟨x, rfl⟩, hx⟩
    rw [he, Finset.card_singleton, ite_eq_left ⟨x, hx⟩]
  · have he : ((Finset.univ.image f).filter (fun t => t i = j)) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨x, rfl⟩, hx⟩
      exact h ⟨x, hx⟩
    rw [he, Finset.card_empty, ite_eq_right h]

theorem left_degree {s : Nat} (hs : 0 < s) (i : Fin 3) (j : Nat) (hj : inside s i j) :
    ((P (s := s)).filter (fun t => t i = j)).card = (if ¬port i j ∨ j = 0 then 1 else 0) := by
  have hinj : Function.Injective (fun x : Fin s => left x i) := by
    intro x y h
    exact Fin.ext (label_injective false i h)
  simpa only [P, left, label_exists hs false i j hj, Bool.toNat_false]
    using countImage (left (s := s)) i j hinj

theorem right_degree {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (i : Fin 3) (j : Nat) (hj : inside s i j) :
    ((Q e).filter (fun t => t i = j)).card = (if ¬port i j ∨ j = 1 then 1 else 0) := by
  have hinj : Function.Injective (fun y : Fin s => right e y i) := by
    intro y z h
    exact (e i).symm.injective (Fin.ext (label_injective true i h))
  have hpre : (∃ y : Fin s, right e y i = j) ↔ ∃ x : Fin s, label true i x.val = j := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(e i).symm y, hy⟩
    · rintro ⟨x, hx⟩
      exact ⟨e i x, by simpa only [right, Equiv.symm_apply_apply] using hx⟩
  simpa only [Q, hpre, label_exists hs true i j hj, Bool.toNat_true]
    using countImage (right e) i j hinj

theorem degree {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x))
    (i : Fin 3) (j : Nat) (hj : inside s i j) :
    ((B e).filter (fun t => t i = j)).card = (if port i j then 1 else 2) := by
  have hd := (overall e ed).2.2.2.1.mono
    (Finset.filter_subset (fun (t : Triple) => t i = j) (P (s := s)))
    (Finset.filter_subset (fun (t : Triple) => t i = j) (Q e))
  rw [B, Finset.filter_union, Finset.card_union_of_disjoint hd,
    left_degree hs i j hj, right_degree hs e i j hj]
  by_cases h : port i j
  · have hsmall : j < 2 := h.2
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl <;> simp [h]
  · simp [h]

theorem port_counts {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (j : Fin 2) :
    ((P (s := s)).filter (fun t => t 0 = j.val)).card = (if j.val = 0 then 1 else 0) ∧
      ((Q e).filter (fun t => t 0 = j.val)).card = (if j.val = 1 then 1 else 0) := by
  have hp : port 0 j.val := ⟨rfl, j.isLt⟩
  have hj : inside s 0 j.val := by
    have hsmall := j.isLt
    change j.val < s + 1
    omega
  constructor
  · simpa [hp] using left_degree hs 0 j.val hj
  · simpa [hp] using right_degree hs e 0 j.val hj

theorem exact_counts {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let port := fun (i : Fin 3) (j : Nat) => i = 0 ∧ j < 2
    let inside := fun (i : Fin 3) (j : Nat) => if i = 0 then j < s+1 else j < s
    (B e).card = 2 * s ∧ (P (s := s)).card = s ∧ (Q e).card = s ∧
    Disjoint (P (s := s)) (Q e) ∧ P (s := s) ∪ Q e = B e ∧
    (∀ t ∈ B e, ∀ i, inside i (t i)) ∧
    (∀ i j, inside i j → ((B e).filter (fun t => t i = j)).card = if port i j then 1 else 2) ∧
    (∀ j : Fin 2, ((P (s:=s)).filter (fun t => t 0 = j.val)).card = (if j.val = 0 then 1 else 0) ∧
      ((Q e).filter (fun t => t 0 = j.val)).card = (if j.val = 1 then 1 else 0)) := by
  dsimp only
  obtain ⟨hb, hP, hQ, hd, _⟩ := overall e ed
  refine ⟨hb, hP, hQ, hd, ?_, ?_, ?_, ?_⟩
  · ext t
    simp [B]
  · intro t ht i
    have h := range e t ht i
    by_cases hi : i = 0 <;> simpa [Labels.inside, hi] using h
  · intro i j hj
    have hj' : Labels.inside s i j := by
      by_cases hi : i = 0 <;> simpa [Labels.inside, hi] using hj
    convert degree hs e ed i j hj' using 1 <;> (try simp only [Labels.port]) <;> congr
  · intro j
    obtain ⟨hp, hq⟩ := port_counts hs e j
    constructor
    · convert hp using 1 <;> congr
    · convert hq using 1 <;> congr

end

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Board

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Tape

theorem cycle_of_fin {V : Type*} {G : SimpleGraph V} {k : Nat} [NeZero k]
    (hk : 3 ≤ k) (e : Fin k → V) (inj : Function.Injective e)
    (adj : ∀ i, G.Adj (e i) (e (i+1))) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = k := by
  cases k with
  | zero => omega
  | succ n =>
      let vertices := List.ofFn e
      have nonempty : vertices ≠ [] := by
        simp [vertices]
      have chain : vertices.IsChain G.Adj := by
        simp only [vertices, List.isChain_iff_getElem, List.getElem_ofFn, List.length_ofFn]
        intro i hi
        let j : Fin (n+1) := ⟨i, by omega⟩
        have notLast : j ≠ Fin.last n := by
          intro same
          have value : i = n := congrArg Fin.val same
          omega
        have next : j+1 = (⟨i+1, hi⟩ : Fin (n+1)) := by
          apply Fin.ext
          rw [Fin.val_add_one, ite_eq_right notLast]
        change G.Adj (e j) (e ⟨i+1, hi⟩)
        rw [← next]
        exact adj j
      have first : vertices.head nonempty = e 0 := List.head_ofFn nonempty
      have last : vertices.getLast nonempty = e (Fin.last n) := List.getLast_ofFn_succ e
      have closing : G.Adj (vertices.getLast nonempty) (vertices.head nonempty) := by
        rw [last, first]
        simpa only [Fin.last_add_one] using adj (Fin.last n)
      let walk := SimpleGraph.Walk.ofSupport vertices nonempty chain
      let closed := walk.concat closing
      have length : closed.length = n+1 := by
        simp [closed, walk, vertices, SimpleGraph.Walk.length_concat]
      refine ⟨vertices.head nonempty, closed, ?_, length⟩
      apply SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
      refine ⟨?_, by rwa [length]⟩
      change (walk.concat closing).dropLast.IsPath
      rw [SimpleGraph.Walk.dropLast_concat, SimpleGraph.Walk.isPath_copy,
        SimpleGraph.Walk.isPath_def]
      change (SimpleGraph.Walk.ofSupport vertices nonempty chain).support.Nodup
      rw [SimpleGraph.Walk.support_ofSupport]
      exact List.nodup_ofFn.mpr inj

theorem dist_of_fin {V : Type*} {G : SimpleGraph V} {l : Nat} (e : Fin (l+1) → V)
    (h : ∀ j : Fin l, e j.castSucc = e j.succ ∨ G.Adj (e j.castSucc) (e j.succ)) :
    G.edist (e 0) (e (Fin.last l)) ≤ (l : ℕ∞) := by
  have partial_bound : ∀ (i : Nat) (hi : i < l+1), G.edist (e 0) (e ⟨i, hi⟩) ≤ (i : ℕ∞) := by
    intro i
    induction i with
    | zero =>
        intro hi
        change G.edist (e 0) (e 0) ≤ 0
        rw [SimpleGraph.edist_self]
    | succ i ih =>
        intro hi
        let j : Fin l := ⟨i, by omega⟩
        have first : G.edist (e 0) (e j.castSucc) ≤ (i : ℕ∞) := ih (by omega)
        have step : G.edist (e j.castSucc) (e j.succ) ≤ 1 := by
          rcases h j with same | adj
          · simp [same]
          · exact (SimpleGraph.edist_eq_one_iff_adj.mpr adj).le
        change G.edist (e 0) (e j.succ) ≤ ((i+1 : Nat) : ℕ∞)
        rw [Nat.cast_add, Nat.cast_one]
        exact SimpleGraph.edist_triangle.trans (add_le_add first step)
  exact partial_bound l (Nat.lt_succ_self _)

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Tape

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Spectrum

open Labels Board

def Exact {s : Nat} (W : Finset Triple) : Prop :=
  ∀ i j, inside s i j → ¬ port i j → (W.filter (fun t => t i = j)).card = 1

private theorem nonport {s : Nat} (i : Fin 3) (x : Fin s)
    (good : i ≠ 0 ∨ x.val ≠ 0) : ¬ port i (left x i) := by
  rintro ⟨hi, small⟩
  have hx := good.resolve_left (fun different => different hi)
  simp [left, label, hi, hx] at small

private theorem different {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) (x y : Fin s) : left x ≠ right e y := by
  intro he
  have eq : encode e (Sum.inl x) = encode e (Sum.inr y) := he
  cases encode_injective e ed eq

private theorem fiber {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) (i : Fin 3) (x : Fin s)
    (good : i ≠ 0 ∨ x.val ≠ 0) :
    ((B e).filter (fun t => t i = left x i)) = {left x, right e (e i x)} := by
  have right_eq : right e (e i x) i = left x i := by
    have same := (cross i x x).mpr ⟨rfl, good⟩
    simpa only [left, right, Equiv.symm_apply_apply] using same.symm
  have left_mem : left x ∈ B e := Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have right_mem : right e (e i x) ∈ B e := Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ (e i x)))
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hr
    · exact Finset.mem_filter.mpr ⟨left_mem, rfl⟩
    · rw [Finset.mem_singleton.mp hr]
      exact Finset.mem_filter.mpr ⟨right_mem, right_eq⟩
  · rw [degree hs e ed i (left x i) (label_inside false i x), ite_eq_right (nonport i x good)]
    simp [different e ed x (e i x)]

private theorem rule_of_exact {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) {W : Finset Triple} (sub : W ⊆ B e)
    (exactW : Exact (s := s) W) (i : Fin 3) (x : Fin s) (good : i ≠ 0 ∨ x.val ≠ 0) :
    left x ∈ W ↔ right e (e i x) ∉ W := by
  have right_eq : right e (e i x) i = left x i := by
    have same := (cross i x x).mpr ⟨rfl, good⟩
    simpa only [left, right, Equiv.symm_apply_apply] using same.symm
  have one := exactW i (left x i) (label_inside false i x) (nonport i x good)
  obtain ⟨w0, only⟩ := Finset.card_eq_one.mp one
  constructor
  · intro left_in right_in
    have hleft : left x ∈ W.filter (fun t => t i = left x i) :=
      Finset.mem_filter.mpr ⟨left_in, rfl⟩
    have hright : right e (e i x) ∈ W.filter (fun t => t i = left x i) :=
      Finset.mem_filter.mpr ⟨right_in, right_eq⟩
    rw [only] at hleft hright
    exact different e ed x (e i x)
      ((Finset.mem_singleton.mp hleft).trans (Finset.mem_singleton.mp hright).symm)
  · intro right_out
    have mem : w0 ∈ W.filter (fun t => t i = left x i) := by simp [only]
    have w_in := (Finset.mem_filter.mp mem).1
    have b_in : w0 ∈ (B e).filter (fun t => t i = left x i) :=
      Finset.mem_filter.mpr ⟨sub w_in, (Finset.mem_filter.mp mem).2⟩
    rw [fiber hs e ed i x good] at b_in
    rcases Finset.mem_insert.mp b_in with hleft | hright
    · simpa only [hleft] using w_in
    · have same : w0 = right e (e i x) := Finset.mem_singleton.mp hright
      exact (right_out (same ▸ w_in)).elim

private theorem eq_of_card_and_off_point {A : Type*} [DecidableEq A] (S T : Finset A)
    (x : A) (card : S.card = T.card) (off : ∀ y ≠ x, y ∈ S ↔ y ∈ T) : S = T := by
  by_cases hx : x ∈ S
  · symm
    refine Finset.eq_of_subset_of_card_le ?_ card.le
    intro y hy
    by_cases same : y = x
    · simpa only [same] using hx
    · exact (off y same).mpr hy
  · refine Finset.eq_of_subset_of_card_le ?_ card.symm.le
    intro y hy
    have different : y ≠ x := fun same => hx (same ▸ hy)
    exact (off y different).mp hy

private theorem all_rules {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) {W : Finset Triple} (sub : W ⊆ B e)
    (exactW : Exact (s := s) W) : ∀ (i : Fin 3) (x : Fin s),
    left x ∈ W ↔ right e (e i x) ∉ W := by
  classical
  let L : Finset (Fin s) := Finset.univ.filter (fun x => left x ∈ W)
  let R : Finset (Fin s) := Finset.univ.filter (fun y => right e y ∉ W)
  let moved (i : Fin 3) : Finset (Fin s) := Finset.univ.filter (fun x => right e (e i x) ∉ W)
  have count (i : Fin 3) : (moved i).card = R.card := by
    have map_eq : (moved i).map (e i).toEmbedding = R := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        simpa [moved, R] using hx
      · intro hy
        refine Finset.mem_map.mpr ⟨(e i).symm y, ?_, (e i).apply_symm_apply y⟩
        simpa [moved, R] using hy
    rw [← map_eq, Finset.card_map]
  have eq_one : L = moved 1 := by
    ext x
    simpa [L, moved] using rule_of_exact hs e ed sub exactW 1 x (Or.inl (by decide))
  let z : Fin s := ⟨0, hs⟩
  have eq_zero : L = moved 0 := by
    apply eq_of_card_and_off_point _ _ z
    · rw [eq_one, count, count]
    · intro x hx
      have nz : x.val ≠ 0 := fun hh => hx (Fin.ext hh)
      simpa [L, moved] using rule_of_exact hs e ed sub exactW 0 x (Or.inr nz)
  intro i x
  by_cases i0 : i = 0
  · subst i
    have membership : x ∈ L ↔ x ∈ moved 0 := by rw [eq_zero]
    simpa [L, moved] using membership
  · exact rule_of_exact hs e ed sub exactW i x (Or.inl i0)

theorem exact_iff {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) {G : SimpleGraph (Fin s ⊕ Fin s)}
    (conn : G.Preconnected) (adj : ∀ u v, G.Adj u v ↔ Component.Colored e u v)
    (W : Finset Triple) (sub : W ⊆ B e) :
    Exact (s := s) W ↔ W = P (s := s) ∨ W = Q e := by
  constructor
  · intro exactW
    have rules := all_rules hs e ed sub exactW
    let on (u : Fin s ⊕ Fin s) : Prop :=
      Sum.elim (fun x => left x ∈ W) (fun y => right e y ∉ W) u
    have agree_edge (u v : Fin s ⊕ Fin s) (h : G.Adj u v) : on u ↔ on v := by
      rcases (adj u v).mp h with ⟨x, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact rules i x
      · exact (rules i x).symm
    have agree (u v : Fin s ⊕ Fin s) : on u ↔ on v := by
      obtain ⟨path⟩ := conn u v
      induction path with
      | nil => exact Iff.rfl
      | cons h _ ih => exact (agree_edge _ _ h).trans ih
    let z : Fin s := ⟨0, hs⟩
    by_cases take_left : left z ∈ W
    · have left_all (x : Fin s) : left x ∈ W := (agree (.inl z) (.inl x)).mp take_left
      have right_none (y : Fin s) : right e y ∉ W := (agree (.inl z) (.inr y)).mp take_left
      refine Or.inl (Finset.Subset.antisymm ?_ ?_)
      · intro t ht
        rcases Finset.mem_union.mp (sub ht) with hp | hq
        · exact hp
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
          exact (right_none y ht).elim
      · intro t ht
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
        exact left_all x
    · have left_none (x : Fin s) : left x ∉ W := fun hx =>
        take_left ((agree (.inl z) (.inl x)).mpr hx)
      have right_all (y : Fin s) : right e y ∈ W := by
        by_contra none
        exact take_left ((agree (.inl z) (.inr y)).mpr none)
      refine Or.inr (Finset.Subset.antisymm ?_ ?_)
      · intro t ht
        rcases Finset.mem_union.mp (sub ht) with hp | hq
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
          exact (left_none x ht).elim
        · exact hq
      · intro t ht
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
        exact right_all y
  · rintro (rfl | rfl) i j inside_j nonport_j
    · simpa [nonport_j] using left_degree hs i j inside_j
    · simpa [nonport_j] using right_degree hs e i j inside_j

theorem exact_iff_raw {s : Nat} (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) {G : SimpleGraph (Fin s ⊕ Fin s)}
    (conn : G.Preconnected) (adj : ∀ u v, G.Adj u v ↔ Component.Colored e u v)
    (W : Finset Triple) (sub : W ⊆ B e) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (∀ (i : Fin 3) (j : Nat), (if i = 0 then j < s+1 else j < s) → ¬ (i = 0 ∧ j < 2) →
      (W.filter (fun t => t i = j)).card = 1) ↔ W = P (s := s) ∨ W = Q e := by
  rw [← exact_iff hs e ed conn adj W sub]
  constructor
  · intro raw i j inside_j nonport_j
    have hInside : @ite Prop (i = 0) (Classical.propDecidable _) (j < s+1) (j < s) := by
      by_cases hi : i = 0 <;> simpa [Labels.inside, hi] using inside_j
    convert raw i j hInside nonport_j using 1 <;> congr
  · intro wrapped i j inside_j nonport_j
    have hInside : Labels.inside s i j := by
      by_cases hi : i = 0 <;> simpa [Labels.inside, hi] using inside_j
    convert wrapped i j hInside nonport_j using 1 <;> congr

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Spectrum

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Geometry

open scoped ENat

variable {s g : Nat} {G : SimpleGraph (Fin s ⊕ Fin s)}
variable {e : Fin 3 → Equiv.Perm (Fin s)}

private def zero (hs : 0 < s) : Fin s := ⟨0,hs⟩

private def deleted (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (G : SimpleGraph (Fin s ⊕ Fin s)) : SimpleGraph (Fin s ⊕ Fin s) :=
  G.deleteEdges ({s(Sum.inl (zero hs),Sum.inr (e 0 (zero hs)))} : Set (Sym2 (Fin s ⊕ Fin s)))

private theorem represented (e : Fin 3 → Equiv.Perm (Fin s)) {t : Labels.Triple}
    (ht : t ∈ Board.B e) : ∃ u, Labels.encode e u = t := by
  rcases Finset.mem_union.mp ht with hx | hy
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨Sum.inl x,rfl⟩
  · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨Sum.inr y,rfl⟩

private theorem match_shared {u w : Fin s ⊕ Fin s} (hne : u ≠ w) (i : Fin 3)
    (same : Labels.encode e u i = Labels.encode e w i) :
    ∃ a : Fin s, ((u = Sum.inl a ∧ w = Sum.inr (e i a)) ∨
      (w = Sum.inl a ∧ u = Sum.inr (e i a))) ∧ (i ≠ 0 ∨ a.val ≠ 0) := by
  cases u with
  | inl a =>
      cases w with
      | inl b =>
          have h : Labels.label false i a.val = Labels.label false i b.val := same
          exact (hne (congrArg Sum.inl (Fin.ext (Labels.label_injective false i h)))).elim
      | inr b =>
          have h : Labels.label false i a.val = Labels.label true i ((e i).symm b).val := same
          obtain ⟨he,hport⟩ := (Labels.cross i a ((e i).symm b)).mp h
          have perm : e i a = b := (congrArg (e i) he).trans ((e i).apply_symm_apply b)
          exact ⟨a,Or.inl ⟨rfl,congrArg Sum.inr perm.symm⟩,hport⟩
  | inr a =>
      cases w with
      | inl b =>
          have h : Labels.label false i b.val = Labels.label true i ((e i).symm a).val := same.symm
          obtain ⟨he,hport⟩ := (Labels.cross i b ((e i).symm a)).mp h
          have perm : e i b = a := (congrArg (e i) he).trans ((e i).apply_symm_apply a)
          exact ⟨b,Or.inr ⟨rfl,congrArg Sum.inr perm.symm⟩,hport⟩
      | inr b =>
          have h : Labels.label true i ((e i).symm a).val =
              Labels.label true i ((e i).symm b).val := same
          have ab := (e i).symm.injective (Fin.ext (Labels.label_injective true i h))
          exact (hne (congrArg Sum.inr ab)).elim

private theorem unique_color (ed : ∀ x, Function.Injective (fun i => e i x))
    {u w : Fin s ⊕ Fin s} (hne : u ≠ w) {i j : Fin 3}
    (hi : Labels.encode e u i = Labels.encode e w i)
    (hj : Labels.encode e u j = Labels.encode e w j) : i = j := by
  obtain ⟨a,hma,_⟩ := match_shared hne i hi
  obtain ⟨b,hmb,_⟩ := match_shared hne j hj
  rcases hma with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hmb with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
    · have same : a = b := Sum.inl.inj h₁
      subst b
      exact ed a (Sum.inr.inj h₂)
    · cases h₁
  · rcases hmb with ⟨h₁,_⟩ | ⟨h₁,h₂⟩
    · cases h₁
    · have same : a = b := Sum.inl.inj h₁
      subst b
      exact ed a (Sum.inr.inj h₂)

private theorem adj_of_shared (hs : 0 < s)
    (ed : ∀ x, Function.Injective (fun i => e i x))
    (adj : ∀ u w, G.Adj u w ↔ Component.Colored e u w)
    {u w : Fin s ⊕ Fin s} (hne : u ≠ w) (i : Fin 3)
    (same : Labels.encode e u i = Labels.encode e w i) :
    (deleted hs e G).Adj u w := by
  obtain ⟨a,matchHW,hport⟩ := match_shared hne i same
  have forwards : (deleted hs e G).Adj (Sum.inl a) (Sum.inr (e i a)) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(adj _ _).mpr ⟨a,i,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    intro removed
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp removed) with ⟨he₁,he₂⟩ | ⟨he₁,_⟩
    · have az : a = zero hs := Sum.inl.inj he₁
      subst a
      have hi : i = 0 := ed _ (Sum.inr.inj he₂)
      exact hport.elim (fun hp => hp hi) (fun hp => hp rfl)
    · cases he₁
  rcases matchHW with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact forwards
  · exact forwards.symm

private theorem at_port_zero (hs : 0 < s) {u : Fin s ⊕ Fin s}
    (h : Labels.encode e u 0 = 0) : u = Sum.inl (zero hs) := by
  cases u with
  | inl a =>
      have hzero : Labels.label false (0 : Fin 3) (zero hs).val = 0 := by
        simp [Labels.label,zero]
      have he : Labels.label false 0 a.val = 0 := h
      exact congrArg Sum.inl (Fin.ext (Labels.label_injective false 0 (he.trans hzero.symm)))
  | inr b =>
      change Labels.label true 0 ((e 0).symm b).val = 0 at h
      by_cases hz : ((e 0).symm b).val = 0 <;> simp [Labels.label,hz] at h

private theorem at_port_one (hs : 0 < s) {u : Fin s ⊕ Fin s}
    (h : Labels.encode e u 0 = 1) : u = Sum.inr (e 0 (zero hs)) := by
  cases u with
  | inl a =>
      change Labels.label false 0 a.val = 1 at h
      by_cases hz : a.val = 0 <;> simp [Labels.label,hz] at h
  | inr b =>
      have hzero : Labels.label true (0 : Fin 3) (zero hs).val = 1 := by
        simp [Labels.label,zero]
      have he : Labels.label true 0 ((e 0).symm b).val = 1 := h
      have hz : (e 0).symm b = zero hs :=
        Fin.ext (Labels.label_injective true 0 (he.trans hzero.symm))
      exact congrArg Sum.inr (((e 0).apply_symm_apply b).symm.trans (congrArg (e 0) hz))

theorem long (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x))
    (adj : ∀ u w, G.Adj u w ↔ Component.Colored e u w)
    (hg : (g : ℕ∞) < G.egirth) : ∀ l : Nat, l+2 ≤ g →
      ¬∃ (t : Fin (l+2) → Labels.Triple) (a : Fin (l+2) → Fin 3 × Nat),
        Function.Injective t ∧ Function.Injective a ∧
        ∀ j, t j ∈ Board.B e ∧ t j (a j).1 = (a j).2 ∧ t (j+1) (a j).1 = (a j).2 := by
  classical
  intro l hlen
  rintro ⟨t,a,injT,injA,labels⟩
  let v (i : Fin (l+2)) := Classical.choose (represented e (labels i).1)
  have ev (i : Fin (l+2)) : Labels.encode e (v i) = t i :=
    Classical.choose_spec (represented e (labels i).1)
  have injV : Function.Injective v := by
    intro i j h
    exact injT ((ev i).symm.trans (h ▸ ev j))
  have link (i : Fin (l+2)) :
      Labels.encode e (v i) (a i).1 = Labels.encode e (v (i+1)) (a i).1 := by
    rw [ev,ev]
    exact (labels i).2.1.trans (labels i).2.2.symm
  cases l with
  | zero =>
      have diff : v 0 ≠ v 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (injV h)
      have ci : Labels.encode e (v 0) (a 0).1 = Labels.encode e (v 1) (a 0).1 := link 0
      have cj : Labels.encode e (v 0) (a 1).1 = Labels.encode e (v 1) (a 1).1 := (link 1).symm
      have cf := unique_color ed diff ci cj
      have val0 : t 0 (a 0).1 = (a 0).2 := (labels 0).2.1
      have val1 : t 0 (a 1).1 = (a 1).2 := (labels 1).2.2
      have vf : (a 0).2 = (a 1).2 := val0.symm.trans (cf.symm ▸ val1)
      exact (by decide : (0 : Fin 2) ≠ 1) (injA (Prod.ext cf vf))
  | succ l =>
      have consecutive (i : Fin (l+1+2)) : i ≠ i+1 := by
        intro he
        have eq : (0 : Fin (l+1+2)) = 1 := add_left_cancel ((add_zero i).trans he)
        have hval : 0 = 1 % (l+1+2) := congrArg Fin.val eq
        simp [Nat.mod_eq_of_lt (by omega : 1 < l+1+2)] at hval
      have edges (i : Fin (l+1+2)) : G.Adj (v i) (v (i+1)) :=
        G.deleteEdges_le _ (adj_of_shared hs ed adj (fun h => consecutive i (injV h)) _ (link i))
      obtain ⟨u,p,hp,hpl⟩ := Tape.cycle_of_fin (by omega) v injV edges
      have lengthLe : p.length ≤ g := hpl.symm ▸ hlen
      exact (not_lt_of_ge (hp.egirth_le_length.trans
        (ENat.natCast_le_natCast.mpr lengthLe))) hg

theorem far (hs : 0 < s) (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x))
    (adj : ∀ u w, G.Adj u w ↔ Component.Colored e u w)
    (hg : (g : ℕ∞) < G.egirth) : ∀ l : Nat, l+1 ≤ g →
      ¬∃ t : Fin (l+1) → Labels.Triple, (∀ j, t j ∈ Board.B e) ∧
        t 0 0 = 0 ∧ t (Fin.last l) 0 = 1 ∧
        ∀ j : Fin l, ∃ i, t j.castSucc i = t j.succ i := by
  classical
  intro l hlen
  rintro ⟨t,mem,start,finish,links⟩
  let v (j : Fin (l+1)) := Classical.choose (represented e (mem j))
  have ev (j : Fin (l+1)) : Labels.encode e (v j) = t j :=
    Classical.choose_spec (represented e (mem j))
  have vStart : v 0 = Sum.inl (zero hs) :=
    at_port_zero hs ((congrFun (ev 0) 0).trans start)
  have vFinish : v (Fin.last l) = Sum.inr (e 0 (zero hs)) :=
    at_port_one hs ((congrFun (ev (Fin.last l)) 0).trans finish)
  have step (j : Fin l) :
      v j.castSucc = v j.succ ∨ (deleted hs e G).Adj (v j.castSucc) (v j.succ) := by
    by_cases same : v j.castSucc = v j.succ
    · exact Or.inl same
    · obtain ⟨i,hi⟩ := links j
      exact Or.inr (adj_of_shared hs ed adj same i (by simpa only [ev] using hi))
  have distance := Tape.dist_of_fin v step
  rw [vStart,vFinish] at distance
  have removedAdj : G.Adj (Sum.inl (zero hs)) (Sum.inr (e 0 (zero hs))) :=
    (adj _ _).mpr ⟨_,0,Or.inl ⟨rfl,rfl⟩⟩
  have separation := Rewire.deleteEdge_edist hg removedAdj
  have le : g ≤ l := ENat.natCast_le_natCast.mp (separation.trans distance)
  omega

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Geometry

namespace PEqualNP.Outside.L_meta_61145.SwitchConstruction.Transfer

theorem comap_egirth {A B : Type*} (G : SimpleGraph B) (emb : A ↪ B) :
    G.egirth ≤ (G.comap emb).egirth := by
  refine SimpleGraph.le_egirth.mpr ?_
  intro a p hp
  let f := (SimpleGraph.Embedding.comap emb G).toHom
  have mapped : (p.map f).IsCycle := hp.map emb.injective
  simpa only [SimpleGraph.Walk.length_map] using mapped.egirth_le_length

theorem model (g : Nat) (hg : 2 ≤ g) :
    ∃ s : Nat, 0 < s ∧ s ≤ 8*2^g ∧ ∃
      (G : SimpleGraph (Fin s ⊕ Fin s)) (e : Fin 3 → Equiv.Perm (Fin s)),
        (g : ℕ∞) < G.egirth ∧ G.Preconnected ∧
        (∀ u v, G.Adj u v ↔ Component.Colored e u v) ∧
        (∀ x, Function.Injective (fun i => e i x)) := by
  obtain ⟨G,bip,regular,girth⟩ := Existence.cubic g hg
  let root : Fin (8*2^g) := ⟨0,by positivity⟩
  obtain ⟨s,hs,hsize,emb,e,conn,adj,ed⟩ := Component.model bip regular root
  exact ⟨s,hs,hsize,G.comap emb,e,girth.trans_le (comap_egirth G emb),conn,adj,ed⟩

end PEqualNP.Outside.L_meta_61145.SwitchConstruction.Transfer

namespace PEqualNP.Outside.L_meta_61145

theorem SwitchConstruction :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ g : Nat, 2 ≤ g →
    let T := Fin 3 → Nat
    let long := fun (B : Finset T) => ∀ l : Nat, l+2 ≤ g →
      ¬∃ (e : Fin (l+2) → T) (a : Fin (l+2) → Fin 3 × Nat),
        Function.Injective e ∧ Function.Injective a ∧
        ∀ j, e j ∈ B ∧ e j (a j).1 = (a j).2 ∧ e (j+1) (a j).1 = (a j).2
    ∃ s : Nat, 0 < s ∧ s ≤ 8*2^g ∧ ∃ B P Q : Finset T,
      let port := fun (i : Fin 3) (j : Nat) => i = 0 ∧ j < 2
      let inside := fun (i : Fin 3) (j : Nat) => if i = 0 then j < s+1 else j < s
      let exactPriv := fun (W : Finset T) => ∀ i j, inside i j → ¬port i j →
        (W.filter (fun t => t i = j)).card = 1
      B.card = 2*s ∧ P.card = s ∧ Q.card = s ∧ Disjoint P Q ∧ P ∪ Q = B ∧
      (∀ t ∈ B, ∀ i, inside i (t i)) ∧
      (∀ i j, inside i j → (B.filter (fun t => t i = j)).card = if port i j then 1 else 2) ∧
      (∀ W, W ⊆ B → (exactPriv W ↔ W = P ∨ W = Q)) ∧
      (∀ j : Fin 2, (P.filter (fun t => t 0 = j.val)).card = (if j.val = 0 then 1 else 0) ∧
        (Q.filter (fun t => t 0 = j.val)).card = (if j.val = 1 then 1 else 0)) ∧
      long B ∧ ∀ l : Nat, l+1 ≤ g →
        ¬∃ e : Fin (l+1) → T, (∀ j, e j ∈ B) ∧ e 0 0 = 0 ∧ e (Fin.last l) 0 = 1 ∧
          ∀ j : Fin l, ∃ i, e j.castSucc i = e j.succ i := by
  intro g hg
  dsimp only
  obtain ⟨s,hs,hsize,G,e,girth,conn,adj,ed⟩ :=
    PEqualNP.Outside.L_meta_61145.SwitchConstruction.Transfer.model g hg
  refine ⟨s,hs,hsize,PEqualNP.Outside.L_meta_61145.SwitchConstruction.Board.B e,
    PEqualNP.Outside.L_meta_61145.SwitchConstruction.Board.P (s:=s),
    PEqualNP.Outside.L_meta_61145.SwitchConstruction.Board.Q e,?_⟩
  try dsimp only
  obtain ⟨hB,hP,hQ,hdis,hUnion,hRange,hDegree,hPorts⟩ :=
    PEqualNP.Outside.L_meta_61145.SwitchConstruction.Board.exact_counts hs e ed
  refine ⟨hB,hP,hQ,hdis,hUnion,hRange,hDegree,?_,hPorts,?_,?_⟩
  · exact PEqualNP.Outside.L_meta_61145.SwitchConstruction.Spectrum.exact_iff_raw hs e ed conn adj
  · exact PEqualNP.Outside.L_meta_61145.SwitchConstruction.Geometry.long hs e ed adj girth
  · exact PEqualNP.Outside.L_meta_61145.SwitchConstruction.Geometry.far hs e ed adj girth
end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145.Chain

open Finset
open scoped BigOperators

def bit (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem bit_false : bit false = 0 := rfl

@[simp] theorem bit_true : bit true = 1 := rfl

theorem bit_injective : Function.Injective bit := by
  intro b c h
  cases b <;> cases c <;> simp_all

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> simp

theorem bit_decide {v : ℕ} (hv : v ≤ 1) : bit (decide (v=1)) = v := by
  have e : v=0 ∨ v=1 := by omega
  rcases e with rfl | rfl <;> rfl

def Tail {d : ℕ} (mark : Fin d → Bool) (a : Fin (d+1)) : ℕ :=
  ∑ r ∈ (univ : Finset (Fin d)).filter (fun r => a.val≤r.val), bit (mark r)

@[simp] theorem tail_zero {d : ℕ} (mark : Fin d → Bool) :
    Tail mark 0 = ∑ r, bit (mark r) := by simp [Tail]

@[simp] theorem tail_last {d : ℕ} (mark : Fin d → Bool) :
    Tail mark (Fin.last d) = 0 := by
  apply sum_eq_zero
  intro r hr
  have le : d ≤ r.val := (mem_filter.mp hr).2
  exact (Nat.not_le_of_lt r.isLt le).elim

theorem tail_step {d : ℕ} (mark : Fin d → Bool) (a : Fin d) :
    Tail mark a.castSucc = bit (mark a) + Tail mark a.succ := by
  unfold Tail
  have sets : ((univ : Finset (Fin d)).filter (fun r => a.castSucc.val≤r.val)) =
      insert a (univ.filter (fun r => a.succ.val≤r.val)) := by
    ext r
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.val_castSucc,Fin.val_succ,Fin.ext_iff]
    omega
  rw [sets,sum_insert]
  simp

theorem tail_le {d : ℕ} (mark : Fin d → Bool) (a : Fin (d+1)) :
    Tail mark a ≤ ∑ r, bit (mark r) :=
  sum_le_sum_of_subset (filter_subset _ _)

def Balance {d : ℕ} (mark : Fin d → Bool) (wanted : Bool) (flow : Fin (d+1) → Bool) : Prop :=
  flow 0 = wanted ∧ flow (Fin.last d) = false ∧
    ∀ a : Fin d, bit (flow a.castSucc) = bit (mark a) + bit (flow a.succ)

theorem flow_tail {d : ℕ} {mark : Fin d → Bool} {wanted : Bool} {flow : Fin (d+1) → Bool}
    (h : Balance mark wanted flow) (a : Fin (d+1)) :
    bit (flow a) = Tail mark a := by
  refine Fin.reverseInduction ?_ (fun r ih => ?_) a
  · simp [h.2.1]
  · rw [h.2.2 r,tail_step,ih]

theorem balance_iff_total {d : ℕ} (mark : Fin d → Bool) (wanted : Bool) :
    (∃! flow, Balance mark wanted flow) ↔ (∑ r, bit (mark r)) = bit wanted := by
  constructor
  · rintro ⟨flow,h,_⟩
    exact (tail_zero mark).symm.trans ((flow_tail h 0).symm.trans (congrArg bit h.1))
  · intro total
    have small (a : Fin (d+1)) : Tail mark a ≤ 1 := by
      have h := tail_le mark a
      rw [total] at h
      exact h.trans (bit_le_one wanted)
    let flow (a : Fin (d+1)) := decide (Tail mark a = 1)
    have pick (a : Fin (d+1)) : bit (flow a) = Tail mark a := bit_decide (small a)
    refine ⟨flow,⟨bit_injective ?_,bit_injective ?_,?_⟩,?_⟩
    · rw [pick,tail_zero,total]
    · rw [pick,tail_last,bit_false]
    · intro a
      rw [pick,pick,tail_step]
    · intro flow' h
      funext a
      exact bit_injective ((flow_tail h a).trans (pick a).symm)

theorem bit_balance_iff_node {b chosen child : Bool} :
    bit b = bit chosen + bit child ↔
      bit chosen + bit (!b) + bit child = 1 := by
  cases b <;> cases chosen <;> cases child <;> decide

end PEqualNP.Outside.L_meta_61145.Chain

namespace PEqualNP.Outside.L_meta_61145

open Finset
open scoped BigOperators

variable {n m : ℕ} (E : Fin m → Fin 3 → Fin n)

def occurs (i : Fin 3) (j : Fin n) : Finset (Fin m) :=
  univ.filter (fun r => E r i = j)

abbrev degree (i : Fin 3) (j : Fin n) := (occurs E i j).card

abbrev Position (i : Fin 3) := Σ j : Fin n, Fin (degree E i j)

noncomputable def rowEnum (i : Fin 3) (j : Fin n) : Fin (degree E i j) ≃ ↥(occurs E i j) :=
  (finCongr (by simp)).trans (Fintype.equivFin ↥(occurs E i j)).symm

noncomputable def rowAt (i : Fin 3) (p : Position E i) : Fin m :=
  (rowEnum E i p.1 p.2).val

theorem rowAt_label (i : Fin 3) (p : Position E i) : E (rowAt E i p) i = p.1 :=
  (mem_filter.mp (rowEnum E i p.1 p.2).property).2

theorem pos_ext (i : Fin 3) {p q : Position E i}
    (a : p.1=q.1) (b : p.2.val=q.2.val) : p=q := by
  rcases p with ⟨j,r⟩
  rcases q with ⟨k,s⟩
  dsimp at a b
  subst k
  exact congrArg (fun t => (⟨j,t⟩ : Position E i)) (Fin.ext b)

theorem rowAt_inj (i : Fin 3) : Function.Injective (rowAt E i) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ he
  have e : j=k := (rowAt_label E i ⟨j,a⟩).symm.trans
    ((congrArg (fun r => E r i) he).trans (rowAt_label E i ⟨k,b⟩))
  subst k
  exact congrArg (fun t => (⟨j,t⟩ : Position E i))
    ((rowEnum E i j).injective (Subtype.ext he))

theorem rowAt_surj (i : Fin 3) : Function.Surjective (rowAt E i) := by
  intro r
  let j := E r i
  have hr : r ∈ occurs E i j := by simp [occurs,j]
  let q := (rowEnum E i j).symm ⟨r,hr⟩
  exact ⟨⟨j,q⟩,congrArg Subtype.val ((rowEnum E i j).apply_symm_apply _)⟩

noncomputable def positions (i : Fin 3) : Position E i ≃ Fin m :=
  Equiv.ofBijective (rowAt E i) ⟨rowAt_inj E i,rowAt_surj E i⟩

def previous (i : Fin 3) (p : Position E i) : Position E i :=
  ⟨p.1,⟨p.2.val-1,by have := p.2.isLt; omega⟩⟩

noncomputable def ownPort (i : Fin 3) (p : Position E i) : ℕ :=
  n+(rowAt E i p).val

noncomputable def targetPort (i : Fin 3) (p : Position E i) : ℕ :=
  if p.2.val=0 then p.1.val else ownPort E i (previous E i p)

theorem ownPort_injective (i : Fin 3) : Function.Injective (ownPort E i) := by
  intro p q eq
  apply rowAt_inj E i
  apply Fin.ext
  unfold ownPort at eq
  omega

theorem targetPort_old (i : Fin 3) (p : Position E i) (j : Fin n) :
    targetPort E i p = j.val ↔ p.1=j ∧ p.2.val=0 := by
  unfold targetPort
  by_cases h : p.2.val=0
  · rw [ite_eq_left h]
    exact ⟨fun e => ⟨Fin.ext e,h⟩,fun e => congrArg Fin.val e.1⟩
  · rw [ite_eq_right h]
    have jlt := j.isLt
    unfold ownPort
    constructor
    · omega
    · exact fun e => (h e.2).elim

theorem targetPort_new (i : Fin 3) (p q : Position E i) :
    targetPort E i p = ownPort E i q ↔ p.1=q.1 ∧ p.2.val=q.2.val+1 := by
  unfold targetPort
  by_cases h : p.2.val=0
  · rw [ite_eq_left h]
    have hlt := p.1.isLt
    unfold ownPort
    constructor
    · omega
    · rintro ⟨_,e⟩
      omega
  · rw [ite_eq_right h]
    constructor
    · intro e
      have eq := ownPort_injective E i e
      have l := congrArg Sigma.fst eq
      have r := congrArg (fun z : Position E i => z.2.val) eq
      change p.2.val-1=q.2.val at r
      exact ⟨l,by omega⟩
    · rintro ⟨e,v⟩
      apply congrArg (ownPort E i)
      apply pos_ext E i (p := previous E i p) (q := q) e
      change p.2.val-1=q.2.val
      omega

theorem targetPort_injective (i : Fin 3) : Function.Injective (targetPort E i) := by
  intro p q eq
  by_cases h : q.2.val=0
  · have atOld : targetPort E i q=q.1.val := (targetPort_old E i q q.1).mpr ⟨rfl,h⟩
    have e := (targetPort_old E i p q.1).mp (eq.trans atOld)
    exact pos_ext E i e.1 (e.2.trans h.symm)
  · have atNew : targetPort E i q=ownPort E i (previous E i q) := by simp [targetPort,h]
    have e := (targetPort_new E i p (previous E i q)).mp (eq.trans atNew)
    have e₁ := e.1
    have e₂ := e.2
    change p.1=q.1 at e₁
    change p.2.val=(q.2.val-1)+1 at e₂
    exact pos_ext E i e₁ (by omega)

theorem target_ne_own (i : Fin 3) (p : Position E i) :
    targetPort E i p ≠ ownPort E i p := by
  intro e
  have h := ((targetPort_new E i p p).mp e).2
  omega

theorem ownPort_range (i : Fin 3) (p : Position E i) :
    n ≤ ownPort E i p ∧ ownPort E i p < n+m := by
  unfold ownPort
  have := (rowAt E i p).isLt
  omega

theorem targetPort_bound (i : Fin 3) (p : Position E i) : targetPort E i p < n+m := by
  unfold targetPort
  split
  · have := p.1.isLt
    omega
  · exact (ownPort_range E i (previous E i p)).2

noncomputable def mark (i : Fin 3) (j : Fin n) (S : Finset (Fin m))
    (a : Fin (degree E i j)) : Bool := decide (rowAt E i ⟨j,a⟩ ∈ S)

theorem mark_count (i : Fin 3) (j : Fin n) (S : Finset (Fin m)) :
    (∑ a, Chain.bit (mark E i j S a)) = (S.filter (fun r => E r i=j)).card := by
  classical
  let emb : Fin (degree E i j) ↪ Fin m :=
    ⟨fun a => rowAt E i ⟨j,a⟩,fun a b h => Fin.ext
      (congrArg (fun p : Position E i => p.2.val) (rowAt_inj E i h))⟩
  have matchSet : (univ.filter (fun a => emb a ∈ S)).map emb = S.filter (fun r => E r i=j) := by
    ext r
    constructor
    · rintro hr
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hr
      exact mem_filter.mpr ⟨(mem_filter.mp ha).2,rowAt_label E i ⟨j,a⟩⟩
    · intro hr
      obtain ⟨hr,hj⟩ := mem_filter.mp hr
      have hr' : r ∈ occurs E i j := mem_filter.mpr ⟨mem_univ _,hj⟩
      let a := (rowEnum E i j).symm ⟨r,hr'⟩
      have e : emb a = r := congrArg Subtype.val ((rowEnum E i j).apply_symm_apply _)
      exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,e.symm ▸ hr⟩,e⟩
  rw [← matchSet,card_map,card_filter]
  apply sum_congr rfl
  intro a _
  change Chain.bit (decide (emb a ∈ S)) = _
  by_cases ha : emb a ∈ S <;> simp [ha]

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

open Finset
open scoped BigOperators

variable {n m : ℕ} (E : Fin m → Fin 3 → Fin n)

abbrev Mode := (Σ i : Fin 3, Position E i) → Bool
abbrev Menu (n : ℕ) := Fin 3 → Finset (Fin n)

def Old (x : Menu n) (S : Finset (Fin m)) : Prop :=
  ∀ i j, (S.filter (fun r => E r i=j)).card = if j∈x i then 1 else 0

def flowOf (mode : Mode E) (i : Fin 3) (j : Fin n) : Fin (degree E i j+1) → Bool :=
  Fin.lastCases false (fun a => mode ⟨i,⟨j,a⟩⟩)

@[simp] theorem flow_last (mode : Mode E) (i : Fin 3) (j : Fin n) :
    flowOf E mode i j (Fin.last (degree E i j)) = false := by simp [flowOf]

@[simp] theorem flow_cast (mode : Mode E) (i : Fin 3) (j : Fin n)
    (a : Fin (degree E i j)) :
    flowOf E mode i j a.castSucc = mode ⟨i,⟨j,a⟩⟩ := by simp [flowOf]

theorem flow_at (mode : Mode E) (i : Fin 3) (j : Fin n) (a : Fin (degree E i j+1))
    (inside : a.val<degree E i j) :
    flowOf E mode i j a = mode ⟨i,⟨j,⟨a.val,inside⟩⟩⟩ := by
  have eq : a=(⟨a.val,inside⟩ : Fin (degree E i j)).castSucc := Fin.ext rfl
  exact Eq.trans (congrArg (flowOf E mode i j) eq) (flow_cast E mode i j _)

def RouteValid (x : Menu n) (S : Finset (Fin m)) (mode : Mode E) : Prop :=
  ∀ i j, Chain.Balance (mark E i j S) (decide (j∈x i)) (flowOf E mode i j)

theorem old_of_route {x : Menu n} {S : Finset (Fin m)} {mode : Mode E}
    (route : RouteValid E x S mode) : Old E x S := by
  intro i j
  have h := Chain.flow_tail (route i j) 0
  rw [Chain.tail_zero,mark_count,(route i j).1] at h
  simpa [Chain.bit] using h.symm

theorem route_existsUnique {x : Menu n} {S : Finset (Fin m)}
    (old : Old E x S) : ∃! mode, RouteValid E x S mode := by
  classical
  have every (i : Fin 3) (j : Fin n) :
      ∃! f, Chain.Balance (mark E i j S) (decide (j∈x i)) f := by
    apply (Chain.balance_iff_total _ _).mpr
    rw [mark_count,old i j]
    simp [Chain.bit]
  have ex (i : Fin 3) (j : Fin n) := (every i j).exists
  choose flow fits using ex
  let mode : Mode E := fun p => flow p.1 p.2.1 p.2.2.castSucc
  have matchingFlow (i : Fin 3) (j : Fin n) : flowOf E mode i j = flow i j := by
    funext a
    refine Fin.lastCases ?_ (fun u => ?_) a
    · rw [flow_last,(fits i j).2.1]
    · exact flow_cast E mode i j _
  refine ⟨mode,fun i j => by rw [matchingFlow]; exact fits i j,?_⟩
  intro alt hAlt
  funext p
  obtain ⟨i,⟨j,a⟩⟩ := p
  have eq : flowOf E alt i j = flow i j := (every i j).unique (hAlt i j) (fits i j)
  simpa only [flow_cast,mode] using congrFun eq a.castSucc

theorem root_ports (mode : Mode E) (i : Fin 3) (j : Fin n) :
    (∑ p : Position E i, if targetPort E i p=j.val then Chain.bit (mode ⟨i,p⟩) else 0) =
      Chain.bit (flowOf E mode i j 0) := by
  classical
  by_cases hd : 0<degree E i j
  · let a : Fin (degree E i j) := ⟨0,hd⟩
    let p₀ : Position E i := ⟨j,a⟩
    rw [Finset.sum_eq_single p₀]
    · have hhit := (targetPort_old E i p₀ j).mpr ⟨rfl,rfl⟩
      rw [ite_eq_left hhit,flow_at E mode i j 0 hd]
      rfl
    · intro p _ ne
      have miss : targetPort E i p≠j.val := by
        intro h
        apply ne
        exact pos_ext E i ((targetPort_old E i p j).mp h).1 ((targetPort_old E i p j).mp h).2
      simp [miss]
    · simp
  · have last : (0 : Fin (degree E i j+1)) = Fin.last (degree E i j) := Fin.ext (by simp; omega)
    rw [last,flow_last,Chain.bit_false]
    apply sum_eq_zero
    intro p _
    have miss : targetPort E i p≠j.val := by
      intro h
      have e := ((targetPort_old E i p j).mp h).1
      have lt := p.2.isLt.trans_le (le_of_eq (congrArg (degree E i) e))
      omega
    simp [miss]

theorem next_ports (mode : Mode E) (i : Fin 3) (q : Position E i) :
    (∑ p : Position E i, if targetPort E i p=ownPort E i q then Chain.bit (mode ⟨i,p⟩) else 0) =
      Chain.bit (flowOf E mode i q.1 q.2.succ) := by
  classical
  by_cases hd : q.2.val+1<degree E i q.1
  · let p₀ : Position E i := ⟨q.1,⟨q.2.val+1,hd⟩⟩
    rw [Finset.sum_eq_single p₀]
    · have hit := (targetPort_new E i p₀ q).mpr ⟨rfl,rfl⟩
      rw [ite_eq_left hit,flow_at E mode i q.1 q.2.succ hd]
      rfl
    · intro p _ ne
      have miss : targetPort E i p≠ownPort E i q := by
        intro h
        apply ne
        exact pos_ext E i ((targetPort_new E i p q).mp h).1 ((targetPort_new E i p q).mp h).2
      simp [miss]
    · simp
  · have last : q.2.succ = Fin.last (degree E i q.1) := Fin.ext (by
      have := q.2.isLt
      simp
      omega)
    rw [last,flow_last,Chain.bit_false]
    apply sum_eq_zero
    intro p _
    have miss : targetPort E i p≠ownPort E i q := by
      intro h
      obtain ⟨label,position⟩ := (targetPort_new E i p q).mp h
      have lt := p.2.isLt.trans_le (le_of_eq (congrArg (degree E i) label))
      omega
    simp [miss]

theorem own_ports (mode : Mode E) (i : Fin 3) (q : Position E i) :
    (∑ p : Position E i, if ownPort E i p=ownPort E i q then Chain.bit (!(mode ⟨i,p⟩)) else 0) =
      Chain.bit (!(mode ⟨i,q⟩)) := by
  classical
  simp [Function.Injective.eq_iff (ownPort_injective E i)]

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

abbrev Triple := Fin 3 → ℕ

def NoShort (g : ℕ) (B : Finset Triple) : Prop :=
  ∀ l : ℕ, l+2 ≤ g →
    ¬∃ (e : Fin (l+2) → Triple) (a : Fin (l+2) → Fin 3 × ℕ),
      Function.Injective e ∧ Function.Injective a ∧
      ∀ j, e j ∈ B ∧ e j (a j).1 = (a j).2 ∧ e (j+1) (a j).1 = (a j).2

def IsPort (i : Fin 3) (j : ℕ) : Prop := i=0 ∧ j<2

noncomputable def SlotIn (s : ℕ) (i : Fin 3) (j : ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if i=0 then j<s+1 else j<s

noncomputable def PrivateExact (s : ℕ) (W : Finset Triple) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ i j, SlotIn s i j → ¬IsPort i j → (W.filter (fun t => t i=j)).card=1

def PortsFar (g : ℕ) (B : Finset Triple) : Prop :=
  ∀ l : ℕ, l+1 ≤ g →
    ¬∃ e : Fin (l+1) → Triple, (∀ j, e j ∈ B) ∧ e 0 0 = 0 ∧ e (Fin.last l) 0 = 1 ∧
      ∀ j : Fin l, ∃ i, e j.castSucc i = e j.succ i

structure Switch (g s : ℕ) where
  board : Finset Triple
  passive : Finset Triple
  active : Finset Triple
  card_board : board.card=2*s
  card_passive : passive.card=s
  card_active : active.card=s
  partition : passive ∪ active=board
  disjoint : Disjoint passive active
  in_range : ∀ t∈board, ∀ i, SlotIn s i (t i)
  degrees : ∀ i j, SlotIn s i j →
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     (board.filter (fun t => t i=j)).card = if IsPort i j then 1 else 2)
  exact_modes : ∀ W, W ⊆ board → (PrivateExact s W ↔ W=passive ∨ W=active)
  port_counts : ∀ j : Fin 2,
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     (passive.filter (fun t => t 0=j.val)).card = (if j.val=0 then 1 else 0) ∧
       (active.filter (fun t => t 0=j.val)).card = (if j.val=1 then 1 else 0))
  long : NoShort g board
  far : PortsFar g board

theorem switch_exists (g : ℕ) (hg : 2≤g) :
    ∃ s, 0<s ∧ s≤8*2^g ∧ Nonempty (Switch g s) := by
  obtain ⟨s,hs,cap,B,P,Q,b,p,q,dis,par,range,deg,exactCov,ports,long,far⟩ :=
    PEqualNP.Outside.L_meta_61145.SwitchConstruction g hg
  have par' : P ∪ Q = B := by
    ext t
    rw [← par]
    simp
  exact ⟨s,hs,cap,⟨⟨B,P,Q,b,p,q,par',dis,range,deg,exactCov,ports,long,far⟩⟩⟩

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

variable {n m g s : ℕ} (E : Fin m → Fin 3 → Fin n)

abbrev Gadget := Σ i : Fin 3, Position E i

def relativeBank (own bank : Fin 3) : Fin 3 := bank-own

@[simp] theorem relative_own (i : Fin 3) : relativeBank i i=0 := by simp [relativeBank]

@[simp] theorem relative_zero {i a : Fin 3} : relativeBank i a=0 ↔ a=i := by
  revert i a
  decide

@[simp] theorem relative_at (i j : Fin 3) : relativeBank i (i+j)=j := by
  simp [relativeBank]

@[simp] theorem relative_inverse (a j : Fin 3) : relativeBank (a-j) a=j := by
  simp [relativeBank]

theorem relative_inj (a : Fin 3) : Function.Injective (fun i => relativeBank i a) := by
  intro i j eq
  simpa [relativeBank] using congrArg (fun b : Fin 3 => a-b) eq

def privateWidth (s : ℕ) (i : Fin 3) : ℕ := if i=0 then s-1 else s

def codeSlot {s : ℕ} (i : Fin 3) (j : ℕ) (inside : SlotIn s i j) (no : ¬ IsPort i j) :
    Fin (privateWidth s i) := by
  by_cases h : i=0
  · have lb : 2≤j := by
      have b : ¬ j < 2 := by simpa only [IsPort,h,true_and] using no
      omega
    have ub : j<s+1 := by simpa [SlotIn,h] using inside
    exact ⟨j-2,by rw [privateWidth,ite_eq_left h]; omega⟩
  · exact ⟨j,by simpa [privateWidth,SlotIn,h] using inside⟩

def slotLabel {s : ℕ} (i : Fin 3) (a : Fin (privateWidth s i)) : ℕ :=
  if i=0 then a.val+2 else a.val

theorem codeSlot_roundtrip {s : ℕ} (i : Fin 3) (j : ℕ)
    (inside : SlotIn s i j) (no : ¬ IsPort i j) :
    slotLabel i (codeSlot i j inside no) = j := by
  by_cases h : i=0
  · have lb : 2≤j := by
      have b : ¬ j < 2 := by simpa only [IsPort,h,true_and] using no
      omega
    simp [slotLabel,codeSlot,h]
    omega
  · simp [slotLabel,codeSlot,h]

theorem slotLabel_in {s : ℕ} (i : Fin 3) (a : Fin (privateWidth s i)) :
    SlotIn s i (slotLabel i a) ∧ ¬ IsPort i (slotLabel i a) := by
  have bound := a.isLt
  by_cases h : i=0
  · simp [privateWidth,h] at bound
    simp [slotLabel,SlotIn,IsPort,h]
    omega
  · simpa [slotLabel,SlotIn,IsPort,privateWidth,h] using bound

theorem slotLabel_roundtrip {s : ℕ} (i : Fin 3) (a : Fin (privateWidth s i)) :
    codeSlot i (slotLabel i a) (slotLabel_in i a).1 (slotLabel_in i a).2 = a := by
  apply Fin.ext
  by_cases h : i=0 <;> simp [codeSlot,slotLabel,h]

abbrev PrivateKey (s m : ℕ) := Σ b : Fin 3, Fin m × Fin (privateWidth s b)

private theorem card_key (s m : ℕ) (hs : 0<s) :
    Fintype.card (PrivateKey s m) = m*(3*s-1) := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod,Fintype.card_fin]
  rw [Fin.sum_univ_three]
  simp only [privateWidth,ite_true]
  have h1 : (1:Fin 3)≠0 := by decide
  have h2 : (2:Fin 3)≠0 := by decide
  rw [ite_eq_right h1,ite_eq_right h2]
  calc
    _ = m*((s-1)+s+s) := by ring
    _ = _ := by congr 1; omega

noncomputable def privateRank (s m : ℕ) (hs : 0<s) : PrivateKey s m ≃ Fin (m*(3*s-1)) :=
  (Fintype.equivFin _).trans (finCongr (card_key s m hs))

noncomputable def privateLabel (n s m : ℕ) (hs : 0<s) (key : PrivateKey s m) : ℕ :=
  n+m+(privateRank s m hs key).val

theorem private_limit (n s m : ℕ) (hs : 0<s) :
    n+m+m*(3*s-1)=n+3*s*m := by
  rw [Nat.mul_sub,Nat.mul_one]
  have hm : m ≤ m*(3*s) := by
    have one : 1≤3*s := by omega
    simpa using Nat.mul_le_mul_left m one
  rw [Nat.mul_comm (3*s) m]
  omega

theorem private_range (n s m : ℕ) (hs : 0<s) (key : PrivateKey s m) :
    n+m ≤ privateLabel n s m hs key ∧ privateLabel n s m hs key < n+3*s*m := by
  have hlt := (privateRank s m hs key).isLt
  have lim := private_limit n s m hs
  unfold privateLabel
  omega

theorem private_label_inj (n s m : ℕ) (hs : 0<s) :
    Function.Injective (privateLabel n s m hs) := by
  intro x y he
  apply (privateRank s m hs).injective
  apply Fin.ext
  unfold privateLabel at he
  omega

theorem private_label_surj (n s m : ℕ) (hs : 0<s) (j : ℕ)
    (lo : n+m≤j) (hi : j<n+3*s*m) : ∃ key, privateLabel n s m hs key=j := by
  let z : Fin (m*(3*s-1)) := ⟨j-(n+m),by have := private_limit n s m hs; omega⟩
  let key := (privateRank s m hs).symm z
  refine ⟨key,?_⟩
  unfold privateLabel
  rw [(privateRank s m hs).apply_symm_apply]
  dsimp [z]
  omega

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

open Finset
open scoped BigOperators

variable {n m g s : ℕ} {E : Fin m → Fin 3 → Fin n}

abbrev CoverTag (E : Fin m → Fin 3 → Fin n) (S : Switch g s) :=
  (Gadget E × ↥S.board) ⊕ Fin m

def chosen (S : Switch g s) (b : Bool) : Finset Triple := if b then S.active else S.passive

theorem chosen_subset (S : Switch g s) (b : Bool) : chosen S b ⊆ S.board := by
  rw [← S.partition]
  cases b
  · exact subset_union_left
  · exact subset_union_right

theorem chosen_exact (S : Switch g s) (b : Bool) : PrivateExact s (chosen S b) := by
  apply (S.exact_modes _ (chosen_subset S b)).mpr
  cases b <;> simp [chosen]

noncomputable def part (S : Switch g s) (A : Finset (CoverTag E S))
    (K : Gadget E) : Finset Triple :=
  by classical exact S.board.filter (fun t => ∃ h : t∈S.board, Sum.inl (K,⟨t,h⟩)∈A)

theorem part_subset (S : Switch g s) (A : Finset (CoverTag E S)) (K : Gadget E) :
    part S A K ⊆ S.board := by
  classical
  exact filter_subset _ _

theorem mem_part (S : Switch g s) (A : Finset (CoverTag E S)) (K : Gadget E) (t : ↥S.board) :
    t.val∈part S A K ↔ Sum.inl (K,t)∈A := by
  classical
  constructor
  · intro ht
    obtain ⟨_,h,tIn⟩ := mem_filter.mp ht
    exact tIn
  · intro ht
    exact mem_filter.mpr ⟨t.property,t.property,ht⟩

noncomputable def taggedRead (S : Switch g s) (A : Finset (CoverTag E S)) : Finset (Fin m) :=
  by classical exact univ.filter (fun r => Sum.inr r∈A)

@[simp] theorem mem_taggedRead (S : Switch g s) (A : Finset (CoverTag E S)) (r : Fin m) :
    r∈taggedRead S A ↔ Sum.inr r∈A := by simp [taggedRead]

noncomputable def taggedMix (S : Switch g s) (z : Finset (Fin m)) (mode : Mode E) :
    Finset (CoverTag E S) := by
  classical
  exact univ.filter (fun t => match t with
    | Sum.inl (K,u) => u.val∈chosen S (mode K)
    | Sum.inr r => r∈z)

@[simp] theorem mix_read (S : Switch g s) (z : Finset (Fin m)) (mode : Mode E) :
    taggedRead S (taggedMix S z mode)=z := by
  classical
  ext r
  simp [taggedMix]

@[simp] theorem mix_part (S : Switch g s) (z : Finset (Fin m)) (mode : Mode E) (K : Gadget E) :
    part S (taggedMix S z mode) K = chosen S (mode K) := by
  classical
  ext t
  constructor
  · intro ht
    have hb := part_subset S _ K ht
    have hm := (mem_part S _ K ⟨t,hb⟩).mp ht
    simpa [taggedMix] using hm
  · intro ht
    have hb := chosen_subset S (mode K) ht
    apply (mem_part S _ K ⟨t,hb⟩).mpr
    simpa [taggedMix] using ht

theorem cover_tags_ext (S : Switch g s) {A D : Finset (CoverTag E S)}
    (sameRead : taggedRead S A=taggedRead S D)
    (samePart : ∀ K, part S A K=part S D K) : A=D := by
  ext tag
  rcases tag with ⟨K,t⟩ | r
  · rw [← mem_part,← mem_part,samePart]
  · rw [← mem_taggedRead,← mem_taggedRead,sameRead]

def IsActive (q : ℕ) (x : Menu n) (i : Fin 3) (j : ℕ) : Prop :=
  (∃ a∈x i, a.val=j) ∨ (n≤j ∧ j<n+q)

noncomputable def tagCount {S : Switch g s} (emb : CoverTag E S ↪ Triple) (A : Finset (CoverTag E S))
    (i : Fin 3) (j : ℕ) : ℕ := by
  classical
  exact (A.filter (fun t => emb t i=j)).card

noncomputable def partCount (S : Switch g s) (A : Finset (CoverTag E S)) (K : Gadget E)
    (i : Fin 3) (j : ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((part S A K).filter (fun t => t i=j)).card

noncomputable def TagValid {S : Switch g s} (emb : CoverTag E S ↪ Triple) (x : Menu n)
    (A : Finset (CoverTag E S)) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ i j, tagCount emb A i j = if IsActive (3*s*m) x i j then 1 else 0

structure CoverModel (E : Fin m → Fin 3 → Fin n) (S : Switch g s) (emb : CoverTag E S ↪ Triple) where
  bounded : ∀ t i, emb t i<n+3*s*m
  old_count : ∀ A i (j : Fin n), tagCount emb A i j.val =
    ∑ p : Position E i, if targetPort E i p=j.val then partCount S A ⟨i,p⟩ 0 1 else 0
  own_count : ∀ A i (q : Position E i), tagCount emb A i (ownPort E i q) =
    Chain.bit (decide (rowAt E i q∈taggedRead S A)) +
      (∑ p : Position E i, if ownPort E i p=ownPort E i q then partCount S A ⟨i,p⟩ 0 0 else 0) +
      ∑ p : Position E i, if targetPort E i p=ownPort E i q then partCount S A ⟨i,p⟩ 0 1 else 0
  private_at : ∀ K b v, SlotIn s b v → ¬IsPort b v →
    ∃ i j, n+m≤j ∧ j<n+3*s*m ∧ ∀ A, tagCount emb A i j = partCount S A K b v
  private_every : ∀ i j, n+m≤j → j<n+3*s*m →
    ∃ K b v, SlotIn s b v ∧ ¬ IsPort b v ∧
      ∀ A, tagCount emb A i j = partCount S A K b v

variable {S : Switch g s} {emb : CoverTag E S ↪ Triple}

private theorem ports_of_parts (A : Finset (CoverTag E S)) (mode : Mode E)
    (parts : ∀ K, part S A K=chosen S (mode K)) (K : Gadget E) :
    partCount S A K 0 0 = Chain.bit (!(mode K)) ∧ partCount S A K 0 1 = Chain.bit (mode K) := by
  unfold partCount
  rw [parts K]
  cases b : mode K
  · refine ⟨?_,?_⟩
    · have h := (S.port_counts 0).1
      rw [ite_eq_left (show (0 : Fin 2).val=0 from rfl)] at h
      exact h
    · have h := (S.port_counts 1).1
      rw [ite_eq_right (show (1 : Fin 2).val≠0 by decide)] at h
      exact h
  · refine ⟨?_,?_⟩
    · have h := (S.port_counts 0).2
      rw [ite_eq_right (show (0 : Fin 2).val≠1 by decide)] at h
      exact h
    · have h := (S.port_counts 1).2
      rw [ite_eq_left (show (1 : Fin 2).val=1 from rfl)] at h
      exact h

theorem active_old (q : ℕ) (x : Menu n) (i : Fin 3) (j : Fin n) :
    IsActive q x i j.val ↔ j∈x i := by
  constructor
  · rintro (⟨a,ha,he⟩ | ⟨lo,_⟩)
    · exact (Fin.ext he) ▸ ha
    · exact (Nat.not_le_of_lt j.isLt lo).elim
  · exact fun h => Or.inl ⟨j,h,rfl⟩

private theorem old_indicator (q : ℕ) (x : Menu n) (i : Fin 3) (j : Fin n) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     (if IsActive q x i j.val then 1 else 0 : ℕ)) = Chain.bit (decide (j∈x i)) := by
  by_cases h : j∈x i <;> simp [active_old,h]

private theorem own_bound (hs : 0<s) (i : Fin 3) (q : Position E i) :
    ownPort E i q<n+3*s*m := by
  apply (ownPort_range E i q).2.trans_le
  rw [← private_limit n s m hs]
  omega

private theorem parts_of_valid (M : CoverModel E S emb) {x : Menu n}
    {A : Finset (CoverTag E S)} (valid : TagValid emb x A) :
    ∃ mode : Mode E, ∀ K, part S A K=chosen S (mode K) := by
  classical
  have privateOk (K : Gadget E) : PrivateExact s (part S A K) := by
    intro b v inside no
    obtain ⟨i,j,lo,hi,e⟩ := M.private_at K b v inside no
    have h := valid i j
    have act : IsActive (3*s*m) x i j := Or.inr ⟨by omega,hi⟩
    rw [e A,ite_eq_left act] at h
    exact h
  have existsMode (K : Gadget E) : ∃ b : Bool, part S A K = chosen S b := by
    rcases (S.exact_modes _ (part_subset S A K)).mp (privateOk K) with hp | hq
    · exact ⟨false,hp⟩
    · exact ⟨true,hq⟩
  choose mode good using existsMode
  exact ⟨mode,good⟩

private theorem route_of_valid (M : CoverModel E S emb) (hs : 0<s) {x : Menu n}
    {A : Finset (CoverTag E S)} {mode : Mode E} (valid : TagValid emb x A)
    (parts : ∀ K, part S A K=chosen S (mode K)) :
    RouteValid E x (taggedRead S A) mode := by
  intro i j
  have ports := ports_of_parts A mode parts
  have port0 (K : Gadget E) := (ports K).1
  have port1 (K : Gadget E) := (ports K).2
  refine ⟨Chain.bit_injective ?_,flow_last E mode i j,?_⟩
  · have h := valid i j.val
    rw [M.old_count,old_indicator] at h
    simp only [port1,root_ports] at h
    exact h
  · intro a
    let q : Position E i := ⟨j,a⟩
    have h := valid i (ownPort E i q)
    have act : IsActive (3*s*m) x i (ownPort E i q) :=
      Or.inr ⟨(ownPort_range E i q).1,own_bound hs i q⟩
    rw [M.own_count,ite_eq_left act] at h
    simp only [port0,port1,own_ports,next_ports] at h
    rw [flow_cast]
    exact Chain.bit_balance_iff_node.mpr h

theorem valid_of_route (M : CoverModel E S emb) (hs : 0<s) {x : Menu n}
    {A : Finset (CoverTag E S)} {mode : Mode E}
    (route : RouteValid E x (taggedRead S A) mode)
    (parts : ∀ K, part S A K=chosen S (mode K)) :
    TagValid emb x A := by
  classical
  have ports := ports_of_parts A mode parts
  have port0 (K : Gadget E) := (ports K).1
  have port1 (K : Gadget E) := (ports K).2
  intro i j
  by_cases before : j<n
  · let a : Fin n := ⟨j,before⟩
    change tagCount emb A i a.val = _
    rw [M.old_count,old_indicator (3*s*m) x i a]
    simp only [port1,root_ports,(route i a).1]
  by_cases publicSlot : j<n+m
  · let r : Fin m := ⟨j-n,by omega⟩
    let q : Position E i := (positions E i).symm r
    have eqRow : rowAt E i q=r := (positions E i).apply_symm_apply r
    have ej : ownPort E i q=j := by rw [ownPort,eqRow]; dsimp [r]; omega
    have act : IsActive (3*s*m) x i j :=
      Or.inr ⟨by omega, ej ▸ own_bound hs i q⟩
    rw [ite_eq_left act,←ej,M.own_count]
    simp only [port0,port1,own_ports,next_ports]
    have hb := (route i q.1).2.2 q.2
    rw [flow_cast] at hb
    exact Chain.bit_balance_iff_node.mp hb
  by_cases after : j<n+3*s*m
  · obtain ⟨K,b,v,inside,no,e⟩ := M.private_every i j (by omega) after
    have act : IsActive (3*s*m) x i j := Or.inr ⟨by omega,after⟩
    rw [e A,ite_eq_left act]
    unfold partCount
    rw [parts K]
    exact chosen_exact S _ b v inside no
  · have inactive : ¬ IsActive (3*s*m) x i j := by
      rintro (⟨a,_,eq⟩ | ⟨_,bad⟩)
      · exact before (eq ▸ a.isLt)
      · exact after bad
    rw [ite_eq_right inactive,tagCount]
    have empty : A.filter (fun t => emb t i=j) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro t _
      exact fun eq => after (eq ▸ M.bounded t i)
    rw [empty,card_empty]

theorem abstract_read_of_valid (M : CoverModel E S emb) (hs : 0<s) {x : Menu n}
    {A : Finset (CoverTag E S)} (valid : TagValid emb x A) :
    Old E x (taggedRead S A) := by
  obtain ⟨mode,parts⟩ := parts_of_valid M valid
  exact old_of_route E (route_of_valid M hs valid parts)

theorem abstract_unique_cover (M : CoverModel E S emb) (hs : 0<s) {x : Menu n}
    {R : Finset (Fin m)} (old : Old E x R) :
    ∃! A, TagValid emb x A ∧ taggedRead S A=R := by
  obtain ⟨mode,route,hinj⟩ := route_existsUnique E old
  let A := taggedMix S R mode
  have sameRead : taggedRead S A=R := mix_read S R mode
  have samePart (K : Gadget E) : part S A K=chosen S (mode K) := mix_part S R mode K
  refine ⟨A,⟨valid_of_route M hs (sameRead.symm ▸ route) samePart,sameRead⟩,?_⟩
  intro B hB
  obtain ⟨alt,hAlt⟩ := parts_of_valid M hB.1
  have altRoute := route_of_valid M hs hB.1 hAlt
  have eq : alt=mode := hinj alt (hB.2 ▸ altRoute)
  apply cover_tags_ext S (hB.2.trans sameRead.symm)
  intro K
  rw [hAlt K,samePart K,eq]

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

open Finset
open scoped BigOperators

variable {n m g s : ℕ} {E : Fin m → Fin 3 → Fin n}
variable {S : Switch g s} {emb : CoverTag E S ↪ Triple}

noncomputable def BoardValid (q : ℕ) (x : Menu n) (W : Finset Triple) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ i j, (W.filter (fun t => t i=j)).card = if IsActive q x i j then 1 else 0

noncomputable def readBoard (n m : ℕ) (W : Finset Triple) : Finset (Fin m) :=
  by classical exact univ.filter (fun r => (fun _ : Fin 3 => n+r.val)∈W)

noncomputable def boardOf (emb : CoverTag E S ↪ Triple) : Finset Triple := univ.map emb

theorem map_tagCount (emb : CoverTag E S ↪ Triple) (A : Finset (CoverTag E S))
    (i : Fin 3) (j : ℕ) :
    (@Finset.filter Triple (fun t => t i=j) (fun _ => Classical.propDecidable _) (A.map emb)).card =
      tagCount emb A i j := by
  classical
  unfold tagCount
  rw [← card_map (f := emb)]
  apply congrArg Finset.card
  ext t
  simp only [mem_filter,mem_map]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,hv⟩
    exact ⟨a,⟨ha,hv⟩,rfl⟩
  · rintro ⟨a,⟨ha,hv⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,hv⟩

theorem tagValid_map (emb : CoverTag E S ↪ Triple) (x : Menu n) (A : Finset (CoverTag E S)) :
    BoardValid (3*s*m) x (A.map emb) ↔ TagValid emb x A := by
  unfold BoardValid TagValid
  simp only [map_tagCount]

theorem read_map (emb : CoverTag E S ↪ Triple)
    (diag : ∀ r : Fin m, emb (.inr r)=(fun _ : Fin 3 => n+r.val))
    (A : Finset (CoverTag E S)) : readBoard n m (A.map emb)=taggedRead S A := by
  classical
  ext r
  simp only [readBoard,mem_filter,mem_univ,true_and,mem_taggedRead,← diag]
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := mem_map.mp h
    exact (emb.injective he) ▸ ha
  · exact fun h => mem_map.mpr ⟨_,h,rfl⟩

theorem board_preimage {W : Finset Triple} (sub : W ⊆ boardOf emb) :
    ∃ A : Finset (CoverTag E S), W=A.map emb := by
  classical
  refine ⟨univ.filter (fun tag => emb tag∈W),?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨a,_,rfl⟩ := mem_map.mp (sub ht)
    exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
  · rintro ht
    obtain ⟨a,ha,rfl⟩ := mem_map.mp ht
    exact (mem_filter.mp ha).2

theorem board_card (emb : CoverTag E S ↪ Triple) :
    (boardOf emb).card=(6*s+1)*m := by
  classical
  have gcard : Fintype.card (Gadget E)=3*m := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_congr (positions E _),Fintype.card_fin]
    simp
  unfold boardOf CoverTag
  rw [card_map,card_univ,Fintype.card_sum,Fintype.card_prod,gcard,Fintype.card_coe,
    Fintype.card_fin,S.card_board]
  ring

private theorem part_univ (S : Switch g s) (K : Gadget E) :
    part S (univ : Finset (CoverTag E S)) K = S.board := by
  classical
  apply subset_antisymm (part_subset S _ K)
  intro t ht
  exact (mem_part S _ K ⟨t,ht⟩).mpr (mem_univ _)

private theorem port_degree (hs : 0<s) (K : Gadget E) (j : Fin 2) :
    partCount S univ K 0 j.val = 1 := by
  unfold partCount
  rw [part_univ]
  have jlt := j.isLt
  have inside : SlotIn s 0 j.val := by simp [SlotIn]; omega
  have h := S.degrees 0 j.val inside
  rwa [ite_eq_left (show IsPort 0 j.val from ⟨rfl,jlt⟩)] at h

private theorem fiber_one {A : Type*} [Fintype A] (f : A → ℕ) (inj : Function.Injective f)
    (j : ℕ) : (∑ a, if f a=j then 1 else 0)≤1 := by
  classical
  rw [← card_filter]
  exact card_le_one.mpr (fun a ha b hb => inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))

theorem abstract_degrees (M : CoverModel E S emb) (hs : 0<s) (i : Fin 3) (j : ℕ) :
    tagCount emb univ i j ≤ (if j<n then 1 else 3) := by
  classical
  have port0 (K : Gadget E) : partCount S univ K 0 0=1 := port_degree hs K 0
  have port1 (K : Gadget E) : partCount S univ K 0 1=1 := port_degree hs K 1
  by_cases old : j<n
  · let a : Fin n := ⟨j,old⟩
    change tagCount emb univ i a.val ≤ _
    rw [M.old_count,ite_eq_left old]
    simp only [port1]
    exact fiber_one _ (targetPort_injective E i) j
  rw [ite_eq_right old]
  by_cases shared : j<n+m
  · let r : Fin m := ⟨j-n,by omega⟩
    let q : Position E i := (positions E i).symm r
    have en : rowAt E i q=r := (positions E i).apply_symm_apply r
    have ej : ownPort E i q=j := by rw [ownPort,en]; dsimp [r]; omega
    rw [←ej,M.own_count]
    simp only [port0,port1]
    have a := fiber_one _ (ownPort_injective E i) (ownPort E i q)
    have b := fiber_one _ (targetPort_injective E i) (ownPort E i q)
    have c := Chain.bit_le_one (decide (rowAt E i q∈taggedRead (E := E) S univ))
    omega
  by_cases bound : j<n+3*s*m
  · obtain ⟨K,b,v,inside,no,e⟩ := M.private_every i j (by omega) bound
    rw [e univ,partCount,part_univ]
    have h := S.degrees b v inside
    rw [ite_eq_right no] at h
    rw [h]
    omega
  · unfold tagCount
    have empty : (univ : Finset (CoverTag E S)).filter (fun t => emb t i=j)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro a _
      exact fun e => bound (e ▸ M.bounded a i)
    rw [empty,card_empty]
    omega

private theorem valid_card {q : ℕ} {x : Menu n} {W : Finset Triple}
    (inRange : ∀ t∈W, t 0<n+q) (valid : BoardValid q x W) :
    W.card=(x 0).card+q := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have divide := card_eq_sum_card_fiberwise (s := W) (t := range (n+q))
    (f := fun t : Triple => t 0) (fun t ht => mem_range.mpr (inRange t ht))
  rw [divide]
  simp_rw [valid 0]
  rw [← card_filter]
  let old : Finset ℕ := (x 0).map ⟨Fin.val,Fin.val_injective⟩
  let fresh := Ico n (n+q)
  have setEq : (range (n+q)).filter (IsActive q x 0) = old ∪ fresh := by
    ext j
    simp only [mem_filter,mem_range,mem_union,old,mem_map,
      fresh,mem_Ico,IsActive]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_,h⟩
      rcases h with ⟨a,_,rfl⟩ | ⟨_,hi⟩
      · exact a.isLt.trans_le (Nat.le_add_right n q)
      · exact hi
  have separate : Disjoint old fresh := by
    apply Finset.disjoint_left.mpr
    intro j h₁ h₂
    obtain ⟨a,_,rfl⟩ := mem_map.mp h₁
    exact (not_le_of_gt a.isLt) (mem_Ico.mp h₂).1
  rw [setEq,card_union_of_disjoint separate]
  simp [old,fresh,Nat.card_Ico]

private theorem old_card (E : Fin m → Fin 3 → Fin n) {x : Menu n} {R : Finset (Fin m)}
    (old : Old E x R) : R.card=(x 0).card := by
  classical
  rw [card_eq_sum_card_fiberwise (s := R) (t := (univ : Finset (Fin n)))
    (f := fun t => E t 0) (fun _ _ => mem_univ _)]
  simp_rw [old 0]
  rw [← card_filter,filter_mem_eq_inter,univ_inter]

theorem all_covers (M : CoverModel E S emb) (hs : 0<s)
    (diag : ∀ r : Fin m, emb (.inr r)=(fun _ : Fin 3 => n+r.val)) (x : Menu n) :
    (∀ R, Old E x R → ∃! W, W⊆boardOf emb ∧
      BoardValid (3*s*m) x W ∧ readBoard n m W=R) ∧
    ∀ W, W⊆boardOf emb → BoardValid (3*s*m) x W →
      Old E x (readBoard n m W) ∧ W.card=3*s*m+(readBoard n m W).card := by
  constructor
  · intro R old
    obtain ⟨A,⟨ok,e⟩,one⟩ := abstract_unique_cover M hs old
    refine ⟨A.map emb,⟨map_subset_map.mpr (subset_univ A),
      (tagValid_map emb x A).mpr ok,(read_map emb diag A).trans e⟩,?_⟩
    intro W hW
    obtain ⟨D,rfl⟩ := board_preimage hW.1
    have valid : TagValid emb x D := (tagValid_map emb x D).mp hW.2.1
    have read : taggedRead S D=R := (read_map emb diag D).symm.trans hW.2.2
    exact congrArg (fun a => a.map emb) (one D ⟨valid,read⟩)
  · intro W sub ok
    have inRange (t : Triple) (ht : t∈W) : t 0<n+3*s*m := by
      obtain ⟨tag,_,rfl⟩ := mem_map.mp (sub ht)
      exact M.bounded tag 0
    obtain ⟨A,rfl⟩ := board_preimage sub
    have hv : TagValid emb x A := (tagValid_map emb x A).mp ok
    have old : Old E x (readBoard n m (A.map emb)) := by
      rw [read_map emb diag]
      exact abstract_read_of_valid M hs hv
    have count := valid_card inRange ok
    exact ⟨old,by rw [count,old_card E old,add_comm]⟩

theorem assembled_board (M : CoverModel E S emb) (hs : 0<s)
    (diag : ∀ r : Fin m, emb (.inr r)=(fun _ : Fin 3 => n+r.val))
    (long : NoShort g (boardOf emb)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ B : Finset Triple, B.card=(6*s+1)*m ∧ NoShort g B ∧
      (∀ r : Fin m, (fun _ : Fin 3 => n+r.val)∈B) ∧
      (∀ t∈B, ∀ i, t i<n+3*s*m) ∧
      (∀ i j, (B.filter (fun t => t i=j)).card ≤ if j<n then 1 else 3) ∧
      ∀ x : Menu n, (∀ R, Old E x R → ∃! W,
        W⊆B ∧ BoardValid (3*s*m) x W ∧ readBoard n m W=R) ∧
        ∀ W, W⊆B → BoardValid (3*s*m) x W →
          Old E x (readBoard n m W) ∧ W.card=3*s*m+(readBoard n m W).card := by
  refine ⟨boardOf emb,board_card emb,long,?_,?_,?_,all_covers M hs diag⟩
  · intro r
    rw [← diag]
    exact mem_map_of_mem _ (mem_univ _)
  · intro t ht i
    obtain ⟨a,_,rfl⟩ := mem_map.mp ht
    exact M.bounded a i
  · intro i j
    unfold boardOf
    rw [map_tagCount]
    have h := abstract_degrees M hs i j
    by_cases old : j<n <;> simpa [old] using h

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

variable {n m g s : ℕ} {E : Fin m → Fin 3 → Fin n}

noncomputable def localValue (hs : 0<s) (K : Gadget E) (b : Fin 3) (v : ℕ)
    (h : SlotIn s b v) : ℕ := by
  classical
  exact if hp : IsPort b v then
    if v=0 then ownPort E K.1 K.2 else targetPort E K.1 K.2
  else privateLabel n s m hs ⟨b,rowAt E K.1 K.2,codeSlot b v h hp⟩

theorem local_private (hs : 0<s) (K : Gadget E) (b : Fin 3) (v : ℕ)
    (h : SlotIn s b v) (notp : ¬ IsPort b v) :
    localValue hs K b v h =
      privateLabel n s m hs ⟨b,rowAt E K.1 K.2,codeSlot b v h notp⟩ := by
  simp [localValue,notp]

theorem local_port (hs : 0<s) (K : Gadget E) {b : Fin 3} {v : ℕ}
    (h : SlotIn s b v) (hp : IsPort b v) :
    localValue hs K b v h = if v=0 then ownPort E K.1 K.2 else targetPort E K.1 K.2 := by
  simp [localValue,hp]

theorem local_lt_of_port (hs : 0<s) (K : Gadget E) {b : Fin 3} {v : ℕ}
    (h : SlotIn s b v) (hp : IsPort b v) : localValue hs K b v h < n+m := by
  rw [local_port hs K h hp]
  split
  · exact (ownPort_range E K.1 K.2).2
  · exact targetPort_bound E K.1 K.2

theorem local_ge_of_private (hs : 0<s) (K : Gadget E) {b : Fin 3} {v : ℕ}
    (h : SlotIn s b v) (no : ¬ IsPort b v) : n+m ≤ localValue hs K b v h := by
  rw [local_private hs K b v h no]
  exact (private_range n s m hs _).1

theorem local_lt (hs : 0<s) (K : Gadget E) (b : Fin 3) (v : ℕ)
    (h : SlotIn s b v) : localValue hs K b v h < n+3*s*m := by
  by_cases hp : IsPort b v
  · have t := local_lt_of_port hs K h hp
    have upper : n+m ≤ n+3*s*m := by rw [← private_limit n s m hs]; omega
    exact t.trans_le upper
  · rw [local_private hs K b v h hp]
    exact (private_range n s m hs _).2

theorem local_inj (hs : 0<s) (K : Gadget E) (b : Fin 3) {x y : ℕ}
    (hx : SlotIn s b x) (hy : SlotIn s b y)
    (e : localValue hs K b x hx = localValue hs K b y hy) : x = y := by
  by_cases p : IsPort b x <;> by_cases q : IsPort b y
  · have xb := p.2
    have yb := q.2
    rw [local_port hs K hx p,local_port hs K hy q] at e
    by_cases xz : x=0 <;> by_cases yz : y=0
    · omega
    · exact False.elim ((target_ne_own E K.1 K.2) (by simpa [xz,yz] using e.symm))
    · exact False.elim ((target_ne_own E K.1 K.2) (by simpa [xz,yz] using e))
    · omega
  · have l := local_lt_of_port hs K hx p
    have r := local_ge_of_private hs K hy q
    omega
  · have l := local_ge_of_private hs K hx p
    have r := local_lt_of_port hs K hy q
    omega
  · rw [local_private hs K b x hx p,local_private hs K b y hy q] at e
    have z := eq_of_heq (Sigma.mk.inj ((private_label_inj n s m hs) e)).2
    have v := congrArg (fun t : Fin m × Fin (privateWidth s b) => slotLabel b t.2) z
    simpa only [codeSlot_roundtrip] using v

abbrev LocalTriple (S : Switch g s) := ↥S.board
abbrev EncTag (E : Fin m → Fin 3 → Fin n) (S : Switch g s) :=
  (Gadget E × LocalTriple S) ⊕ Fin m

noncomputable def piece (hs : 0<s) (S : Switch g s)
    (K : Gadget E) (t : LocalTriple S) : Triple :=
  fun a => localValue hs K (relativeBank K.1 a) (t.val (relativeBank K.1 a))
    (S.in_range t.val t.property (relativeBank K.1 a))

theorem piece_bound (hs : 0<s) (S : Switch g s) (K : Gadget E)
    (t : LocalTriple S) (a : Fin 3) : piece hs S K t a < n+3*s*m :=
  local_lt hs K _ _ _

theorem piece_off (hs : 0<s) (S : Switch g s) (K : Gadget E)
    (t : LocalTriple S) {a : Fin 3} (off : a≠K.1) : n+m ≤ piece hs S K t a :=
  local_ge_of_private hs K _ (fun h => off (relative_zero.mp h.1))

theorem same_piece (hs : 0<s) (S : Switch g s) (K : Gadget E)
    (t w : LocalTriple S) (a : Fin 3) :
    piece hs S K t a = piece hs S K w a ↔
      t.val (relativeBank K.1 a) = w.val (relativeBank K.1 a) := by
  constructor
  · exact local_inj hs K _ _ _
  · intro e
    unfold piece
    congr

theorem piece_owner (hs : 0<s) (S : Switch g s) (K L : Gadget E)
    (t w : LocalTriple S) (a : Fin 3) (large : n+m ≤ piece hs S K t a)
    (same : piece hs S K t a = piece hs S L w a) : K=L := by
  have pk : ¬ IsPort (relativeBank K.1 a) (t.val (relativeBank K.1 a)) := by
    intro h
    exact (Nat.not_le_of_gt (local_lt_of_port hs K _ h)) large
  have pl : ¬ IsPort (relativeBank L.1 a) (w.val (relativeBank L.1 a)) := by
    intro h
    have k := local_lt_of_port hs L (S.in_range w.val w.property _) h
    change piece hs S L w a < n+m at k
    omega
  unfold piece at same
  rw [local_private hs K _ _ _ pk,local_private hs L _ _ _ pl] at same
  have h := (private_label_inj n s m hs) same
  have bankEq := relative_inj a (congrArg Sigma.fst h)
  rcases K with ⟨i,p⟩
  rcases L with ⟨j,q⟩
  change i=j at bankEq
  subst j
  have ns := eq_of_heq (Sigma.mk.inj h).2
  have samePos : p=q := rowAt_inj E i (congrArg Prod.fst ns)
  subst q
  rfl

theorem common_ports (hs : 0<s) (S : Switch g s) {K L : Gadget E} (ne : K≠L)
    (t w : LocalTriple S) (a : Fin 3) (same : piece hs S K t a = piece hs S L w a) :
    IsPort (relativeBank K.1 a) (t.val (relativeBank K.1 a)) ∧
    IsPort (relativeBank L.1 a) (w.val (relativeBank L.1 a)) := by
  classical
  constructor
  · by_contra h
    exact ne (piece_owner hs S K L t w a (local_ge_of_private hs K _ h) same)
  · by_contra h
    exact ne ((piece_owner hs S L K w t a (local_ge_of_private hs L _ h) same.symm).symm)

def diagonal (n : ℕ) (r : Fin m) : Triple := fun _ => n+r.val

theorem diag_value (r : Fin m) (a : Fin 3) : diagonal n r a < n+m :=
  Nat.add_lt_add_left r.isLt n

private theorem differs_two : ∀ i j : Fin 3, ∃ a : Fin 3, a≠i ∧ a≠j := by decide

noncomputable def encodeTag (hs : 0<s) (S : Switch g s) : EncTag E S → Triple
  | .inl (K,t) => piece hs S K t
  | .inr r => diagonal n r

theorem tag_injective (hs : 0<s) (S : Switch g s) :
    Function.Injective (encodeTag (E := E) hs S) := by
  rintro (⟨K,t⟩ | r) (⟨L,w⟩ | j) eq
  · obtain ⟨a,away,_⟩ := differs_two K.1 L.1
    have who := piece_owner hs S K L t w a (piece_off hs S K t away) (congrFun eq a)
    subst L
    have words : t=w := by
      apply Subtype.ext
      funext b
      have h := (same_piece hs S K t w (K.1+b)).mp (congrFun eq _)
      simpa using h
    subst w
    rfl
  · obtain ⟨a,away,_⟩ := differs_two K.1 K.1
    have lo := piece_off hs S K t away
    have hi := diag_value (n := n) j a
    have e : piece hs S K t a = diagonal n j a := congrFun eq a
    omega
  · obtain ⟨a,away,_⟩ := differs_two L.1 L.1
    have lo := piece_off hs S L w away
    have hi := diag_value (n := n) r a
    have e : diagonal n r a = piece hs S L w a := congrFun eq a
    omega
  · have e : n+r.val=n+j.val := congrFun eq 0
    exact congrArg Sum.inr (Fin.ext (by omega))

noncomputable def encodeEmb (hs : 0<s) (S : Switch g s) : EncTag E S ↪ Triple :=
  ⟨encodeTag hs S,tag_injective hs S⟩

theorem piece_zero (hs : 0<s) (S : Switch g s) (K : Gadget E) (t : LocalTriple S)
    (h : t.val 0 = 0) : piece hs S K t K.1 = ownPort E K.1 K.2 := by
  have hp : IsPort (relativeBank K.1 K.1) (t.val (relativeBank K.1 K.1)) := by
    simp [IsPort,h]
  have value := local_port hs K (S.in_range t.val t.property _) hp
  simpa [piece,h] using value

theorem piece_one (hs : 0<s) (S : Switch g s) (K : Gadget E) (t : LocalTriple S)
    (h : t.val 0 = 1) : piece hs S K t K.1 = targetPort E K.1 K.2 := by
  have hp : IsPort (relativeBank K.1 K.1) (t.val (relativeBank K.1 K.1)) := by
    simp [IsPort,h]
  have value := local_port hs K (S.in_range t.val t.property _) hp
  simpa [piece,h] using value

theorem piece_low (hs : 0<s) (S : Switch g s) (K : Gadget E) (t : LocalTriple S)
    (a : Fin 3) (h : piece hs S K t a < n+m) :
    a=K.1 ∧ ((t.val 0=0 ∧ piece hs S K t a=ownPort E K.1 K.2) ∨
                (t.val 0=1 ∧ piece hs S K t a=targetPort E K.1 K.2)) := by
  have e : a=K.1 := by
    by_contra ne
    exact (Nat.not_le_of_gt h) (piece_off hs S K t ne)
  subst a
  refine ⟨rfl,?_⟩
  have valid : t.val 0 < 2 := by
    by_contra! big
    have no : ¬ IsPort (relativeBank K.1 K.1) (t.val (relativeBank K.1 K.1)) := by
      simpa only [IsPort,relative_own,true_and] using (Nat.not_lt_of_ge big)
    exact (Nat.not_le_of_gt h) (local_ge_of_private hs K _ no)
  have p : t.val 0=0 ∨ t.val 0=1 := by omega
  rcases p with f | f
  · exact Or.inl ⟨f,piece_zero hs S K t f⟩
  · exact Or.inr ⟨f,piece_one hs S K t f⟩

theorem piece_at_passive (hs : 0<s) (S : Switch g s) (K : Gadget E) (t : LocalTriple S) :
    piece hs S K t K.1 = ownPort E K.1 K.2 ↔ t.val 0=0 := by
  refine ⟨fun e => ?_,piece_zero hs S K t⟩
  have h := piece_low hs S K t K.1 (e.symm ▸ (ownPort_range E K.1 K.2).2)
  rcases h.2 with ⟨f,_⟩ | ⟨_,z⟩
  · exact f
  · exact False.elim (target_ne_own E K.1 K.2 (z.symm.trans e))

theorem piece_at_active (hs : 0<s) (S : Switch g s) (K : Gadget E) (t : LocalTriple S) :
    piece hs S K t K.1 = targetPort E K.1 K.2 ↔ t.val 0=1 := by
  refine ⟨fun e => ?_,piece_one hs S K t⟩
  have h := piece_low hs S K t K.1 (e.symm ▸ targetPort_bound E K.1 K.2)
  rcases h.2 with ⟨_,z⟩ | ⟨f,_⟩
  · exact False.elim (target_ne_own E K.1 K.2 (e.symm.trans z))
  · exact f

theorem diag_inj (n : ℕ) : Function.Injective (diagonal n : Fin m → Triple) := by
  intro a b e
  have e' : n+a.val=n+b.val := congrFun e 0
  exact Fin.ext (by omega)

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145.CycleRun

variable {L : ℕ} [NeZero L]

def rotate (start : Fin L) (d : ℕ) : Fin L := start + Fin.ofNat L d

theorem rotate_val (start : Fin L) (d : ℕ) : (rotate start d).val = (start.val+d)%L := by
  simp [rotate,Fin.val_add,Nat.add_mod_mod]

private theorem rotate_succ (start : Fin L) (d : ℕ) :
    rotate start (d+1) = rotate start d+1 := by
  unfold rotate
  rw [add_assoc]
  congr 1
  apply Fin.ext
  change (d+1)%L = (d%L+1%L)%L
  exact Nat.add_mod d 1 L

private theorem rotate_inj (start : Fin L) {a b : ℕ} (ha : a < L) (hb : b < L)
    (eq : rotate start a = rotate start b) : a=b := by
  have hh := congrArg Fin.val (add_left_cancel (show start+Fin.ofNat L a =
    start+Fin.ofNat L b from eq))
  simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using hh

theorem extract (f : Fin L → Prop) (has : ∃ i, f i) (miss : ∃ i, ¬ f i) :
    ∃ (l : ℕ) (run : Fin (l+1) → Fin L) (left right : Fin L),
      l+1 < L ∧ Function.Injective run ∧ left+1=run 0 ∧ run (Fin.last l)+1=right ∧
      (∀ j : Fin l, run j.castSucc+1=run j.succ) ∧
      (∀ j, f (run j)) ∧ ¬ f left ∧ ¬ f right ∧ left ≠ run (Fin.last l) := by
  classical
  obtain ⟨origin,hoff⟩ := miss
  obtain ⟨target,hon⟩ := has
  let k := (target-origin).val
  have hit : f (rotate origin k) := by
    have e : rotate origin k = target := by
      simp [rotate,k]
    rw [e]
    exact hon
  have first : ∃ j, f (rotate origin j) := ⟨k,hit⟩
  let start := Nat.find first
  have found : f (rotate origin start) := Nat.find_spec first
  have pos : 0 < start := by
    by_contra h
    have h' : start=0 := by omega
    exact hoff (by simpa [h',rotate] using found)
  have startLt : start < L := Nat.lt_of_le_of_lt (Nat.find_min' first hit) (target-origin).isLt
  have wrap : rotate origin (start+(L-start)) = origin := by
    rw [Nat.add_sub_of_le (Nat.le_of_lt startLt)]
    simp [rotate]
  have stops : ∃ j, ¬ f (rotate origin (start+j)) := ⟨L-start,by rw [wrap]; exact hoff⟩
  let span := Nat.find stops
  have spanPos : 0 < span := by
    by_contra h
    have e : span=0 := by omega
    have no : ¬ f (rotate origin (start+span)) := Nat.find_spec stops
    rw [e,Nat.add_zero] at no
    exact no found
  have spanBound : span ≤ L-start := Nat.find_min' stops (by rw [wrap]; exact hoff)
  let l := span-1
  have spanEq : l+1=span := by dsimp [l]; omega
  let run (j : Fin (l+1)) := rotate origin (start+j.val)
  let left := rotate origin (start-1)
  let right := rotate origin (start+span)
  have before : ¬ f left := Nat.find_min first (show start-1 < start by omega)
  have after : ¬ f right := Nat.find_spec stops
  have during (j : Fin (l+1)) : f (run j) := by
    by_contra no
    have hj := j.isLt
    exact Nat.find_min stops (show j.val < span by omega) no
  refine ⟨l,run,left,right,by omega,?_,?_,?_,?_,during,before,after,?_⟩
  · intro i j he
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have e := rotate_inj origin (show start+i.val < L by omega)
      (show start+j.val < L by omega) he
    omega
  · change rotate origin (start-1)+1=rotate origin (start+0)
    rw [← rotate_succ]
    congr 1
    omega
  · change rotate origin (start+l)+1=rotate origin (start+span)
    rw [← rotate_succ]
    congr 1
    omega
  · intro j
    change rotate origin (start+j.val)+1=rotate origin (start+(j.val+1))
    rw [← rotate_succ,Nat.add_assoc]
  · exact fun h => before (h.symm ▸ during (Fin.last l))

end PEqualNP.Outside.L_meta_61145.CycleRun

namespace PEqualNP.Outside.L_meta_61145

variable {n m g s : ℕ} {E : Fin m → Fin 3 → Fin n}

private def InPiece {S : Switch g s} (K : Gadget E) (z : EncTag E S) : Prop :=
  ∃ t : LocalTriple S, z = .inl (K,t)

private theorem common_gadget (hs : 0<s) (S : Switch g s) {x y : EncTag E S}
    (ne : x ≠ y) (b : Fin 3) (eq : encodeTag hs S x b = encodeTag hs S y b) :
    (∃ K, InPiece K x) ∨ ∃ K, InPiece K y := by
  rcases x with ⟨K,t⟩ | r
  · exact Or.inl ⟨K,t,rfl⟩
  · rcases y with ⟨K,t⟩ | j
    · exact Or.inr ⟨K,t,rfl⟩
    · change n+r.val = n+j.val at eq
      exact (ne (congrArg Sum.inr (Fin.ext (by omega)))).elim

private theorem crosses_port (hs : 0<s) (S : Switch g s) (K : Gadget E)
    (t : LocalTriple S) (outside : EncTag E S) (away : ¬ InPiece K outside)
    (a : Fin 3) (shared : piece hs S K t a = encodeTag hs S outside a) :
    a=K.1 ∧ t.val 0 < 2 := by
  have hp : IsPort (relativeBank K.1 a) (t.val (relativeBank K.1 a)) := by
    rcases outside with ⟨J,w⟩ | j
    · have ne : K≠J := by
        rintro rfl
        exact away ⟨w,rfl⟩
      exact (common_ports hs S ne t w a shared).1
    · by_contra h
      have lo : n+m ≤ piece hs S K t a := local_ge_of_private hs K _ h
      have hi := diag_value (n := n) j a
      change piece hs S K t a = diagonal n j a at shared
      omega
  have bank : a=K.1 := relative_zero.mp hp.1
  exact ⟨bank,by simpa only [bank,relative_own] using hp.2⟩

private def Incidence {L : ℕ} [NeZero L] (hs : 0<s) (S : Switch g s)
    (tag : Fin L → EncTag E S) (a : Fin L → Fin 3 × ℕ) : Prop :=
  ∀ j, encodeTag hs S (tag j) (a j).1 = (a j).2 ∧
    encodeTag hs S (tag (j+1)) (a j).1 = (a j).2

private theorem inside_cycle (hs : 0<s) (S : Switch g s) {l : ℕ} (size : l+2≤g)
    (tag : Fin (l+2) → EncTag E S) (a : Fin (l+2) → Fin 3 × ℕ)
    (tags : Function.Injective tag) (slots : Function.Injective a)
    (atSlot : Incidence hs S tag a) (K : Gadget E) (all : ∀ j, InPiece K (tag j)) : False := by
  let w (j : Fin (l+2)) : LocalTriple S := Classical.choose (all j)
  have word (j : Fin (l+2)) : tag j = .inl (K,w j) := Classical.choose_spec (all j)
  let label (j : Fin (l+2)) : Fin 3 × ℕ :=
    (relativeBank K.1 (a j).1,(w j).val (relativeBank K.1 (a j).1))
  apply S.long l size
  refine ⟨fun j => (w j).val,label,?_,?_,?_⟩
  · intro i j he
    apply tags
    rw [word i,word j]
    exact congrArg (fun t : LocalTriple S => Sum.inl (K,t)) (Subtype.ext he)
  · intro i j he
    apply slots
    have hb : relativeBank K.1 (a i).1 = relativeBank K.1 (a j).1 := congrArg Prod.fst he
    have banks : (a i).1 = (a j).1 := by
      simpa [relativeBank] using congrArg (fun z : Fin 3 => z+K.1) hb
    have hl : (w i).val (relativeBank K.1 (a i).1) =
        (w j).val (relativeBank K.1 (a j).1) := congrArg Prod.snd he
    rw [← banks] at hl
    have same := (same_piece hs S K (w i) (w j) (a i).1).2 hl
    apply Prod.ext banks
    have hi := (atSlot i).1
    have hj := (atSlot j).1
    rw [word i] at hi
    rw [word j,← banks] at hj
    exact hi.symm.trans (same.trans hj)
  · intro j
    have eq := (atSlot j).1.trans (atSlot j).2.symm
    rw [word j,word (j+1)] at eq
    exact ⟨(w j).property,rfl,((same_piece hs S K (w j) (w (j+1)) (a j).1).1 eq).symm⟩

private theorem ports_no_trace (S : Switch g s) {l : ℕ} (size : l+1≤g)
    (w : Fin (l+1) → LocalTriple S)
    (start : (w 0).val 0 < 2) (finish : (w (Fin.last l)).val 0 < 2)
    (diff : (w 0).val 0 ≠ (w (Fin.last l)).val 0)
    (chain : ∀ j : Fin l, ∃ i, (w j.castSucc).val i = (w j.succ).val i) : False := by
  have order : ((w 0).val 0 = 0 ∧ (w (Fin.last l)).val 0 = 1) ∨
      ((w 0).val 0 = 1 ∧ (w (Fin.last l)).val 0 = 0) := by omega
  rcases order with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩
  · exact S.far l size ⟨fun j => (w j).val,fun j => (w j).property,h₀,h₁,chain⟩
  · apply S.far l size
    refine ⟨fun j => (w j.rev).val,fun j => (w j.rev).property,by simpa using h₀,
      by simpa using h₁,?_⟩
    intro j
    obtain ⟨i,h⟩ := chain j.rev
    exact ⟨i,by simpa only [Fin.rev_castSucc,Fin.rev_succ] using h.symm⟩

private theorem crossing_cycle (hs : 0<s) (S : Switch g s) {l : ℕ} (size : l+2≤g)
    (tag : Fin (l+2) → EncTag E S) (a : Fin (l+2) → Fin 3 × ℕ)
    (slots : Function.Injective a) (atSlot : Incidence hs S tag a) (K : Gadget E)
    (has : ∃ j, InPiece K (tag j)) (miss : ∃ j, ¬ InPiece K (tag j)) : False := by
  obtain ⟨p,run,left,right,short,_,start,finish,step,all,offL,offR,separate⟩ :=
    CycleRun.extract (fun j => InPiece K (tag j)) has miss
  let w (j : Fin (p+1)) : LocalTriple S := Classical.choose (all j)
  have word (j : Fin (p+1)) : tag (run j) = .inl (K,w j) := Classical.choose_spec (all j)
  have entry : piece hs S K (w 0) (a left).1 = (a left).2 := by
    have e := (atSlot left).2
    rw [start,word 0] at e
    exact e
  have exit : piece hs S K (w (Fin.last p)) (a (run (Fin.last p))).1 =
      (a (run (Fin.last p))).2 := by
    have e := (atSlot (run (Fin.last p))).1
    rw [word (Fin.last p)] at e
    exact e
  have portL := crosses_port hs S K (w 0) (tag left) offL (a left).1
    (entry.trans (atSlot left).1.symm)
  have outsideRight := (atSlot (run (Fin.last p))).2
  rw [finish] at outsideRight
  have portR := crosses_port hs S K (w (Fin.last p)) (tag right) offR (a (run (Fin.last p))).1
    (exit.trans outsideRight.symm)
  have different : (w 0).val 0 ≠ (w (Fin.last p)).val 0 := by
    intro e
    apply separate
    apply slots
    apply Prod.ext (portL.1.trans portR.1.symm)
    rw [portL.1] at entry
    rw [portR.1] at exit
    have same := (same_piece hs S K (w 0) (w (Fin.last p)) K.1).2 (by simpa using e)
    exact entry.symm.trans (same.trans exit)
  apply ports_no_trace S (by omega) w portL.2 portR.2 different
  intro j
  let t := run j.castSucc
  have insideL := (atSlot t).1
  have insideR := (atSlot t).2
  have next : t+1=run j.succ := step j
  rw [show t = run j.castSucc from rfl,word j.castSucc] at insideL
  rw [next,word j.succ] at insideR
  exact ⟨relativeBank K.1 (a t).1,
    (same_piece hs S K (w j.castSucc) (w j.succ) (a t).1).1 (insideL.trans insideR.symm)⟩

theorem encoded_noShort (hs : 0<s) (S : Switch g s) :
    NoShort g ((Finset.univ : Finset (EncTag E S)).map (encodeEmb hs S)) := by
  classical
  intro l size
  rintro ⟨e,a,he,slots,cycle⟩
  have present (j : Fin (l+2)) : ∃ z : EncTag E S, encodeTag hs S z = e j := by
    obtain ⟨z,_,eq⟩ := Finset.mem_map.mp (cycle j).1
    exact ⟨z,eq⟩
  let tag (j : Fin (l+2)) : EncTag E S := Classical.choose (present j)
  have chosen (j : Fin (l+2)) : encodeTag hs S (tag j) = e j := Classical.choose_spec (present j)
  have tags : Function.Injective tag := by
    intro i j eq
    apply he
    rw [← chosen i,← chosen j,eq]
  have atSlot : Incidence hs S tag a := by
    intro j
    rw [chosen j,chosen (j+1)]
    exact (cycle j).2
  have ne : tag 0 ≠ tag 1 := fun h => (zero_ne_one : (0:Fin (l+2)) ≠ 1) (tags h)
  have near := (atSlot 0).1.trans (atSlot 0).2.symm
  rw [zero_add] at near
  have start : ∃ K j, InPiece K (tag j) := by
    rcases common_gadget hs S ne (a 0).1 near with ⟨K,h⟩ | ⟨K,h⟩
    · exact ⟨K,0,h⟩
    · exact ⟨K,1,h⟩
  obtain ⟨K,j,hj⟩ := start
  by_cases all : ∀ j, InPiece K (tag j)
  · exact inside_cycle hs S size tag a tags slots atSlot K all
  · apply crossing_cycle hs S size tag a slots atSlot K ⟨j,hj⟩
    exact not_forall.mp all

end PEqualNP.Outside.L_meta_61145

namespace PEqualNP.Outside.L_meta_61145

open Finset

variable {n m g s : ℕ} {E : Fin m → Fin 3 → Fin n}
variable (hs : 0<s) (S : Switch g s)

private noncomputable def localHits (A : Finset (EncTag E S)) (K : Gadget E)
    (p : LocalTriple S → Prop) : Finset (LocalTriple S) :=
  by classical exact univ.filter fun t => Sum.inl (K,t) ∈ A ∧ p t

private theorem mem_localHits (A : Finset (EncTag E S)) (K : Gadget E)
    (p : LocalTriple S → Prop) (t : LocalTriple S) :
    t ∈ localHits S A K p ↔ Sum.inl (K,t) ∈ A ∧ p t := by
  classical
  simp [localHits]

private theorem hit_local_eq (A : Finset (EncTag E S)) (K : Gadget E)
    (b : Fin 3) (j : ℕ) :
    (localHits S A K (fun t => t.val b=j)).card = partCount S A K b j := by
  classical
  let emb : LocalTriple S ↪ Triple := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (localHits S A K (fun t => t.val b=j)).map emb =
      (part S A K).filter (fun t => t b=j) := by
    ext t
    simp only [mem_map,mem_filter,mem_localHits]
    constructor
    · rintro ⟨u,⟨inA,atj⟩,rfl⟩
      exact ⟨(mem_part S A K u).2 inA,atj⟩
    · rintro ⟨hp,hj⟩
      let u : LocalTriple S := ⟨t,part_subset S A K hp⟩
      exact ⟨u,⟨(mem_part S A K u).1 hp,hj⟩,rfl⟩
  have c := congrArg Finset.card eq
  rw [card_map] at c
  unfold partCount
  convert c using 1
  congr!

private def ownTag : EncTag E S → Option (Gadget E)
  | Sum.inl (K,_) => some K
  | Sum.inr _ => none

private noncomputable def partHit (A : Finset (EncTag E S)) (K : Gadget E)
    (i : Fin 3) (j : ℕ) : ℕ :=
  (localHits S A K (fun t => piece hs S K t i=j)).card

private def tagDiag {S : Switch g s} : Fin m ↪ EncTag E S :=
  ⟨Sum.inr,Sum.inr_injective⟩

private def tagLocal (K : Gadget E) : LocalTriple S ↪ EncTag E S :=
  ⟨fun t => Sum.inl (K,t),fun _ _ e => congrArg Prod.snd (Sum.inl.inj e)⟩

private theorem count_parts (A : Finset (EncTag E S)) (i : Fin 3) (j : ℕ) :
    tagCount (encodeEmb hs S) A i j =
      ((taggedRead S A).filter (fun r => n+r.val=j)).card + ∑ K,partHit hs S A K i j := by
  classical
  let drawn := A.filter (fun t => encodeTag hs S t i=j)
  change drawn.card = _
  have slices := card_eq_sum_card_fiberwise (f := ownTag S) (s := drawn) (t := univ)
    (fun _ _ => mem_univ _)
  rw [Fintype.sum_option] at slices
  have e0 : (drawn.filter (fun t => ownTag S t=none)).card =
      ((taggedRead S A).filter (fun r => n+r.val=j)).card := by
    have eq : drawn.filter (fun t => ownTag S t=none) =
        ((taggedRead S A).filter (fun r => n+r.val=j)).map tagDiag := by
      ext t
      constructor
      · intro h
        obtain ⟨hd,ho⟩ := mem_filter.mp h
        obtain ⟨ha,hj⟩ := mem_filter.mp hd
        rcases t with ⟨K,u⟩ | r
        · change some K = none at ho
          cases ho
        · exact mem_map.mpr ⟨r,mem_filter.mpr ⟨(mem_taggedRead S A r).mpr ha,hj⟩,rfl⟩
      · intro h
        obtain ⟨r,hr,rfl⟩ := mem_map.mp h
        obtain ⟨ha,hj⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_taggedRead S A r).mp ha,hj⟩,rfl⟩
    rw [eq,card_map]
  have eK (K : Gadget E) : (drawn.filter (fun t => ownTag S t=some K)).card =
      partHit hs S A K i j := by
    have eq : drawn.filter (fun t => ownTag S t=some K) =
        (localHits S A K (fun t => piece hs S K t i=j)).map (tagLocal S K) := by
      ext t
      constructor
      · intro h
        obtain ⟨hd,ho⟩ := mem_filter.mp h
        obtain ⟨ha,hj⟩ := mem_filter.mp hd
        rcases t with ⟨H,u⟩ | r
        · have e : H=K := Option.some.inj ho
          subst H
          exact mem_map.mpr ⟨u,(mem_localHits _ _ _ _ _).mpr ⟨ha,hj⟩,rfl⟩
        · change none = some K at ho
          cases ho
      · intro h
        obtain ⟨u,hu,rfl⟩ := mem_map.mp h
        obtain ⟨ha,hj⟩ := (mem_localHits _ _ _ _ _).mp hu
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hj⟩,rfl⟩
    rw [eq,card_map]
    rfl
  rw [e0] at slices
  simp only [eK] at slices
  exact slices

private theorem below_part (A : Finset (EncTag E S)) (i : Fin 3) (p : Position E i) (j : ℕ)
    (bound : j<n+m) :
    partHit hs S A ⟨i,p⟩ i j =
      (if ownPort E i p=j then partCount S A ⟨i,p⟩ 0 0 else 0) +
      (if targetPort E i p=j then partCount S A ⟨i,p⟩ 0 1 else 0) := by
  classical
  let K : Gadget E := ⟨i,p⟩
  have split (u : LocalTriple S) : piece hs S K u i=j ↔
      (u.val 0=0 ∧ ownPort E i p=j) ∨ (u.val 0=1 ∧ targetPort E i p=j) := by
    constructor
    · intro e
      rcases (piece_low hs S K u i (e.symm ▸ bound)).2 with ⟨h,eq⟩ | ⟨h,eq⟩
      · exact Or.inl ⟨h,eq.symm.trans e⟩
      · exact Or.inr ⟨h,eq.symm.trans e⟩
    · rintro (⟨a,b⟩ | ⟨a,b⟩)
      · exact (piece_zero hs S K u a).trans b
      · exact (piece_one hs S K u a).trans b
  have conditional (v : ℕ) (c : Prop) [Decidable c] :
      (localHits S A K (fun t => t.val 0=v ∧ c)).card =
        if c then partCount S A K 0 v else 0 := by
    by_cases h : c
    · have same : localHits S A K (fun t => t.val 0=v ∧ c) =
          localHits S A K (fun t => t.val 0=v) := by
        ext t
        simp [mem_localHits,h]
      rw [same,hit_local_eq,ite_eq_left h]
    · have same : localHits S A K (fun t => t.val 0=v ∧ c)=∅ := by
        ext t
        simp [mem_localHits,h]
      rw [same,card_empty,ite_eq_right h]
  let P := localHits S A K (fun t => t.val 0=0 ∧ ownPort E i p=j)
  let Q := localHits S A K (fun t => t.val 0=1 ∧ targetPort E i p=j)
  have union : localHits S A K (fun t => piece hs S K t i=j) = P ∪ Q := by
    ext t
    simp only [mem_localHits,mem_union,P,Q,split]
    tauto
  have separate : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun t hp hq => ?_
    have z := ((mem_localHits _ _ _ _ _).mp hp).2.1
    have o := ((mem_localHits _ _ _ _ _).mp hq).2.1
    omega
  rw [partHit,show (⟨i,p⟩ : Gadget E)=K from rfl,union,card_union_of_disjoint separate]
  exact congrArg₂ (·+·) (conditional 0 _) (conditional 1 _)

private theorem below_count (A : Finset (EncTag E S)) (i : Fin 3) (j : ℕ) (bound : j<n+m) :
    tagCount (encodeEmb hs S) A i j =
      ((taggedRead S A).filter (fun r => n+r.val=j)).card +
        (∑ p : Position E i, if ownPort E i p=j then partCount S A ⟨i,p⟩ 0 0 else 0) +
        ∑ p : Position E i, if targetPort E i p=j then partCount S A ⟨i,p⟩ 0 1 else 0 := by
  classical
  rw [count_parts,Fintype.sum_sigma]
  have oneBank :
      (∑ k : Fin 3, ∑ p : Position E k, partHit hs S A ⟨k,p⟩ i j) =
      ∑ p : Position E i, partHit hs S A ⟨i,p⟩ i j := by
    apply sum_eq_single i
    · intro k _ ne
      apply sum_eq_zero
      intro p _
      have empty : localHits S A ⟨k,p⟩ (fun t => piece hs S ⟨k,p⟩ t i=j)=∅ := by
        ext t
        simp only [mem_localHits,notMem_empty,iff_false]
        intro w
        have h := piece_off hs S ⟨k,p⟩ t ne.symm
        omega
      simp [partHit,empty]
    · simp
  rw [oneBank]
  simp_rw [below_part hs S A i _ j bound]
  rw [sum_add_distrib,Nat.add_assoc]

private theorem large_count (A : Finset (EncTag E S)) (K : Gadget E) (b : Fin 3) (v : ℕ)
    (inside : SlotIn s b v) (no : ¬ IsPort b v) :
    tagCount (encodeEmb hs S) A (K.1+b) (localValue hs K b v inside) = partCount S A K b v := by
  classical
  let i := K.1+b
  let j := localValue hs K b v inside
  change tagCount (encodeEmb hs S) A i j = _
  have lo : n+m ≤ j := local_ge_of_private hs K inside no
  have cnt : (S.board.filter (fun t => t b=v)).card = 2 := by
    have c := S.degrees b v inside
    rw [ite_eq_right no] at c
    convert c using 1
    congr!
  obtain ⟨x,xm⟩ := card_pos.mp (by rw [cnt]; decide :
    0 < (S.board.filter (fun t => t b=v)).card)
  obtain ⟨xin,eq⟩ := mem_filter.mp xm
  let z : LocalTriple S := ⟨x,xin⟩
  have zAt : piece hs S K z i=j := by
    simp [piece,i,j,z,eq]
  rw [count_parts]
  have noDiag : (taggedRead S A).filter (fun r => n+r.val=j) = ∅ := by
    ext r
    simp only [mem_filter,notMem_empty,iff_false]
    intro e
    have q := r.isLt
    omega
  rw [noDiag,card_empty,zero_add,sum_eq_single K]
  · unfold partHit
    rw [← hit_local_eq S A K b v]
    congr 1
    ext u
    simp only [mem_localHits]
    have slot : piece hs S K u i=j ↔ u.val b=v := by
      rw [← zAt,same_piece]
      simp [i,z,eq]
    simp [slot]
  · intro Y _ unequal
    have empty : localHits S A Y (fun t => piece hs S Y t i=j) = ∅ := by
      ext u
      simp only [mem_localHits,notMem_empty,iff_false]
      intro h
      exact unequal ((piece_owner hs S K Y z u i (zAt.symm ▸ lo) (zAt.trans h.2.symm)).symm)
    simp [partHit,empty]
  · simp

theorem concreteCover : CoverModel E S (encodeEmb hs S) where
  bounded := fun t i => by
    cases t with
    | inl z => exact piece_bound hs S z.1 z.2 i
    | inr r =>
      have h := private_limit n s m hs
      have p := diag_value (n:=n) r i
      change diagonal n r i < n+3*s*m
      omega
  old_count := fun A i j => by
    classical
    have tiny : j.val < n+m := by have := j.isLt; omega
    rw [below_count hs S A i _ tiny]
    have zero : (taggedRead S A).filter (fun r => n+r.val=j.val) = ∅ := by
      ext r
      simp only [mem_filter,notMem_empty,iff_false]
      intro e
      have q := j.isLt
      omega
    rw [zero,card_empty,zero_add]
    have ownZero : (∑ p : Position E i,
        if ownPort E i p = j.val then partCount S A ⟨i,p⟩ 0 0 else 0) = 0 := by
      apply sum_eq_zero
      intro p _
      have h := (ownPort_range E i p).1
      have ne : ownPort E i p ≠ j.val := by have := j.isLt; omega
      simp [ne]
    rw [ownZero,zero_add]
  own_count := fun A i p => by
    classical
    rw [below_count hs S A i _ (ownPort_range E i p).2]
    let r := rowAt E i p
    have one : (taggedRead S A).filter (fun t => n+t.val=ownPort E i p) =
        if r ∈ taggedRead S A then {r} else ∅ := by
      ext t
      have e : n+t.val=ownPort E i p ↔ t=r := by
        unfold ownPort
        constructor
        · intro e
          exact Fin.ext (by omega)
        · rintro rfl
          rfl
      by_cases hr : r∈taggedRead S A
      · rw [ite_eq_left hr]
        simp only [mem_filter,e,mem_singleton]
        exact ⟨And.right,fun h => ⟨h.symm ▸ hr,h⟩⟩
      · rw [ite_eq_right hr]
        simp only [mem_filter,e,notMem_empty,iff_false]
        exact fun h => hr (h.2 ▸ h.1)
    rw [one]
    by_cases hr : r∈taggedRead S A <;> simp [r,hr,Chain.bit]
  private_at := fun K b j inside no => by
    have bounds := private_range n s m hs ⟨b,rowAt E K.1 K.2,codeSlot b j inside no⟩
    rw [← local_private hs K b j inside no] at bounds
    exact ⟨K.1+b,localValue hs K b j inside,bounds.1,bounds.2,
      fun A => large_count hs S A K b j inside no⟩
  private_every := fun i j lo hi => by
    obtain ⟨⟨b,r,rank⟩,eq⟩ := private_label_surj n s m hs j lo hi
    let owner := i-b
    let p := (positions E owner).symm r
    let K : Gadget E := ⟨owner,p⟩
    let v := slotLabel b rank
    have inside : SlotIn s b v := (slotLabel_in b rank).1
    have no : ¬ IsPort b v := (slotLabel_in b rank).2
    have row : rowAt E owner p = r := (positions E owner).apply_symm_apply r
    have code : codeSlot b v inside no = rank := slotLabel_roundtrip b rank
    have good : localValue hs K b v inside=j := by
      rw [local_private hs K b v inside no]
      change privateLabel n s m hs ⟨b,rowAt E owner p,codeSlot b v inside no⟩=j
      rw [row,code]
      exact eq
    have bank : K.1+b=i := by simp [K,owner]
    refine ⟨K,b,v,inside,no,fun A => ?_⟩
    simpa only [bank,good] using large_count hs S A K b v inside no

end PEqualNP.Outside.L_meta_61145

open PEqualNP.Outside.L_meta_61145 in
set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_meta_61145 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ g : Nat, 2 ≤ g →
  let T := Fin 3 → Nat
  let long := fun (B : Finset T) => ∀ l : Nat, l+2 ≤ g →
    ¬∃ (e : Fin (l+2) → T) (a : Fin (l+2) → Fin 3 × Nat),
      Function.Injective e ∧ Function.Injective a ∧
      ∀ j, e j ∈ B ∧ e j (a j).1 = (a j).2 ∧ e (j+1) (a j).1 = (a j).2
  ∃ s : Nat, 0 < s ∧ s ≤ 8*2^g ∧
    ∀ (n m : Nat) (E : Fin m → Fin 3 → Fin n), Function.Injective E →
      let ext := fun (r : Fin m) (_ : Fin 3) => n+r.val
      let M := Fin 3 → Finset (Fin n)
      let old := fun (x : M) (S : Finset (Fin m)) => ∀ i j,
        (S.filter (fun r => E r i = j)).card = if j ∈ x i then 1 else 0
      let active := fun (x : M) (i : Fin 3) (j : Nat) =>
        (∃ a ∈ x i, a.val = j) ∨ (n ≤ j ∧ j < n+3*s*m)
      let valid := fun (x : M) (W : Finset T) => ∀ i j,
        (W.filter (fun t => t i = j)).card = if active x i j then 1 else 0
      let readOld := fun (W : Finset T) => Finset.univ.filter (fun r => ext r ∈ W)
      ∃ B : Finset T, B.card = (6*s+1)*m ∧ long B ∧
        (∀ r, ext r ∈ B) ∧ (∀ t ∈ B, ∀ i, t i < n+3*s*m) ∧
        (∀ i j, (B.filter (fun t => t i = j)).card ≤ if j < n then 1 else 3) ∧
        ∀ x, (∀ S, old x S → ∃! W, W ⊆ B ∧ valid x W ∧ readOld W = S) ∧
          ∀ W, W ⊆ B → valid x W → old x (readOld W) ∧ W.card = 3*s*m+(readOld W).card) := by
  classical
  dsimp only
  intro g hg
  obtain ⟨s,hs,cap,⟨K⟩⟩ := switch_exists g hg
  refine ⟨s,hs,cap,?_⟩
  intro n m E _inj
  have model := concreteCover (E := E) hs K
  have hi := assembled_board model hs (fun _ => rfl) (encoded_noShort (E := E) hs K)
  unfold NoShort Old BoardValid IsActive readBoard at hi
  convert hi using 1
  congr! 18

/-!
Occurrence-sized pinned three-dimensional matching and circuit transfer.
The construction adapts the accepted L-meta-61134 and L-meta-61135
(pull requests 66369 and 66397) and retains the Apache-2.0 license.
Changes replace variable-by-clause slots with occurrence slots, add empty
clause ports, and account separately for prefix and flag gates.
-/
-- Reused from the accepted L-meta-61134 (PR 66369), Apache-2.0.

namespace PEqualNP.Outside.L_meta_61134.Clause

def Allowed {v : Nat} (l : Fin v → Bool) (i : Fin v) (a : Nat) : Prop :=
  (a = 0 ∧ l i = true) ∨
    (i.val + 1 < v ∧ a = i.val + 1 ∧ l i = false) ∨
    (0 < i.val ∧ a = i.val)

private theorem true_of_zero {v : Nat} {l : Fin v → Bool} {i : Fin v}
    (allow : Allowed l i 0) : l i = true := by
  rcases allow with root | next | stay
  · exact root.2
  · have := next.2.1
    omega
  · have := stay.1
    have := stay.2
    omega

theorem satisfies {v : Nat} (hv : 0 < v) (l : Fin v → Bool) (f : Fin v → Fin v)
    (inj : Function.Injective f) (ok : ∀ i, Allowed l i (f i).val) :
    ∃ i, l i = true := by
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj ⟨0, hv⟩
  exact ⟨i, true_of_zero (by simpa only [hi] using ok i)⟩

/-- Before the preimage of zero, staying would collide with the preceding shift. -/
private theorem before_pivot {v : Nat} {l : Fin v → Bool} {f : Fin v → Fin v}
    (inj : Function.Injective f) (ok : ∀ i, Allowed l i (f i).val)
    {p : Fin v} (hp : (f p).val = 0) (i : Fin v) (hi : i.val < p.val) :
    (f i).val = i.val + 1 ∧ l i = false := by
  suffices ∀ k (hk : k < v), k < p.val →
      (f ⟨k, hk⟩).val = k + 1 ∧ l ⟨k, hk⟩ = false from this i.val i.isLt hi
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk hkp
      rcases ok ⟨k, hk⟩ with root | next | stay
      · have same : (⟨k, hk⟩ : Fin v) = p := inj (Fin.ext (root.1.trans hp.symm))
        have eq : k = p.val := congrArg Fin.val same
        omega
      · exact next.2
      · have positive : 0 < k := stay.1
        have hpred : k - 1 < v := by omega
        obtain ⟨shift, _⟩ := ih (k - 1) (by omega) hpred (by omega)
        have hval : (f ⟨k - 1, hpred⟩).val = (f ⟨k, hk⟩).val := by
          have current : (f ⟨k, hk⟩).val = k := stay.2
          omega
        have eq : k - 1 = k := congrArg Fin.val (inj (Fin.ext hval))
        omega

/-- After the preimage of zero, surjectivity forces every index to stay. -/
private theorem after_pivot {v : Nat} {l : Fin v → Bool} {f : Fin v → Fin v}
    (inj : Function.Injective f) (ok : ∀ i, Allowed l i (f i).val)
    {p : Fin v} (hp : (f p).val = 0) (i : Fin v) (hi : p.val < i.val) :
    (f i).val = i.val := by
  suffices ∀ k (hk : k < v), p.val < k → (f ⟨k, hk⟩).val = k from
    this i.val i.isLt hi
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk hpk
      obtain ⟨j, hj⟩ := Finite.surjective_of_injective inj ⟨k, hk⟩
      have value : (f j).val = k := congrArg Fin.val hj
      rcases ok j with root | next | stay
      · have := root.1
        omega
      · have step : j.val + 1 = k := next.2.1.symm.trans value
        by_cases atPivot : j.val = p.val
        · have same : j = p := Fin.ext atPivot
          rw [same, hp] at value
          omega
        · have fixed := ih j.val (by omega) j.isLt (by omega)
          change (f j).val = j.val at fixed
          omega
      · have same : j = ⟨k, hk⟩ := Fin.ext (stay.2.symm.trans value)
        simpa only [same] using value

private def place {v : Nat} (p i : Fin v) : Fin v :=
  if hi : i.val < p.val then ⟨i.val + 1, by omega⟩
  else if i.val = p.val then ⟨0, Nat.zero_lt_of_lt p.isLt⟩
  else i

private theorem place_val {v : Nat} (p i : Fin v) :
    (place p i).val = if i.val < p.val then i.val + 1 else if i.val = p.val then 0 else i.val := by
  unfold place
  split_ifs <;> rfl

private theorem place_injective {v : Nat} (p : Fin v) : Function.Injective (place p) := by
  intro i j same
  apply Fin.ext
  have eq : (place p i).val = (place p j).val := congrArg Fin.val same
  rw [place_val p i, place_val p j] at eq
  split_ifs at eq <;> omega

theorem exists_unique {v : Nat} (hv : 0 < v) (l : Fin v → Bool)
    (hl : ∃ i, l i = true) :
    ∃! f : Fin v → Fin v, Function.Injective f ∧ ∀ i, Allowed l i (f i).val := by
  classical
  have hasTrue : ∃ k : Nat, ∃ j : Fin v, j.val = k ∧ l j = true := by
    obtain ⟨i, hi⟩ := hl
    exact ⟨i.val, i, rfl, hi⟩
  obtain ⟨p, hpval, hptrue⟩ := Nat.find_spec hasTrue
  have earlier : ∀ i : Fin v, i.val < p.val → l i = false := by
    intro i hi
    cases hbit : l i with
    | false => rfl
    | true =>
        exact (Nat.find_min hasTrue (hpval ▸ hi) ⟨i, rfl, hbit⟩).elim
  refine ⟨place p, ⟨place_injective p, ?_⟩, ?_⟩
  · intro i
    by_cases before : i.val < p.val
    · exact Or.inr (Or.inl ⟨by omega, by simp [place, before], earlier i before⟩)
    · by_cases atPivot : i.val = p.val
      · have same : i = p := Fin.ext atPivot
        exact Or.inl ⟨by simp [place, atPivot], same ▸ hptrue⟩
      · exact Or.inr (Or.inr ⟨by omega, by simp [place, before, atPivot]⟩)
  · rintro f ⟨inj, ok⟩
    obtain ⟨q, hq⟩ := Finite.surjective_of_injective inj ⟨0, hv⟩
    have zero : (f q).val = 0 := congrArg Fin.val hq
    have qtrue : l q = true := true_of_zero (by simpa only [zero] using ok q)
    have p_le_q : p.val ≤ q.val := by
      by_contra! h
      simpa only [qtrue, Bool.true_eq_false] using earlier q h
    have q_le_p : q.val ≤ p.val := by
      by_contra! h
      simpa only [hptrue, Bool.true_eq_false] using (before_pivot inj ok zero p h).2
    have same : q = p := Fin.ext (by omega)
    subst q
    funext i
    apply Fin.ext
    by_cases before : i.val < p.val
    · simpa [place, before] using (before_pivot inj ok zero i before).1
    · by_cases atPivot : i.val = p.val
      · have same : i = p := Fin.ext atPivot
        subst i
        simpa [place] using zero
      · simpa [place, before, atPivot] using
          after_pivot inj ok zero i (by omega)

end PEqualNP.Outside.L_meta_61134.Clause

-- Clause position lemmas reused verbatim from L-meta-61135 (PR 66397), Apache-2.0.

namespace PEqualNP.Outside.L_meta_61135.Clause

def Allowed {v : Nat} (l : Fin v → Bool) (i : Fin v) (a : Nat) : Prop :=
  (a = 0 ∧ l i = true) ∨
    (i.val + 1 < v ∧ a = i.val + 1 ∧ l i = false) ∨
    (0 < i.val ∧ a = i.val)

private def place {v : Nat} (p i : Fin v) : Fin v :=
  if hi : i.val < p.val then ⟨i.val + 1, by omega⟩
  else if i.val = p.val then ⟨0, Nat.zero_lt_of_lt p.isLt⟩
  else i

private theorem place_val {v : Nat} (p i : Fin v) :
    (place p i).val = if i.val < p.val then i.val + 1 else if i.val = p.val then 0 else i.val := by
  unfold place
  split_ifs <;> rfl

private theorem place_injective {v : Nat} (p : Fin v) : Function.Injective (place p) := by
  intro i j same
  apply Fin.ext
  have eq : (place p i).val = (place p j).val := congrArg Fin.val same
  rw [place_val p i, place_val p j] at eq
  split_ifs at eq <;> omega

end PEqualNP.Outside.L_meta_61135.Clause

namespace PEqualNP.Outside.L_meta_61135.Clause

private abbrev TrueAt {v : Nat} (l : Fin v → Bool) (k : Nat) : Prop :=
  ∃ j : Fin v, j.val = k ∧ l j = true

private theorem some_true_index {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) :
    ∃ k, TrueAt l k := by
  obtain ⟨i, hi⟩ := hl
  exact ⟨i.val, i, rfl, hi⟩

private def firstTrue {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) : Fin v :=
  ⟨Nat.find (some_true_index hl), by
    obtain ⟨j, hj, _⟩ := Nat.find_spec (some_true_index hl)
    rw [← hj]
    exact j.isLt⟩

private theorem firstTrue_true {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) :
    l (firstTrue hl) = true := by
  obtain ⟨j, hj, ht⟩ := Nat.find_spec (some_true_index hl)
  have same : j = firstTrue hl := Fin.ext hj
  exact same ▸ ht

private theorem firstTrue_le {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true)
    {i : Fin v} (hi : l i = true) : (firstTrue hl).val ≤ i.val :=
  Nat.find_min' (some_true_index hl) ⟨i, rfl, hi⟩

private theorem false_before_first {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true)
    {i : Fin v} (hi : i.val < (firstTrue hl).val) : l i = false := by
  cases bit : l i with
  | false => rfl
  | true => exact ((Nat.not_lt_of_ge (firstTrue_le hl bit)) hi).elim

private theorem no_earlier_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true)
    (i : Fin v) : (∀ j : Fin v, j.val < i.val → l j = false) ↔
      i.val ≤ (firstTrue hl).val := by
  constructor
  · intro before
    by_contra! late
    have bit := before (firstTrue hl) late
    rw [firstTrue_true hl] at bit
    contradiction
  · intro bound j hj
    exact false_before_first hl (hj.trans_le bound)

private theorem earlier_true_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true)
    (i : Fin v) : (∃ j : Fin v, j.val < i.val ∧ l j = true) ↔
      (firstTrue hl).val < i.val := by
  constructor
  · rintro ⟨j, hj, bit⟩
    exact (firstTrue_le hl bit).trans_lt hj
  · intro hi
    exact ⟨firstTrue hl, hi, firstTrue_true hl⟩

def loc {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v) : Fin v :=
  place (firstTrue hl) i

theorem loc_injective {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) :
    Function.Injective (loc hl) :=
  place_injective (firstTrue hl)

theorem loc_zero_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v) :
    (loc hl i).val = 0 ↔ (∀ j : Fin v, j.val < i.val → l j = false) ∧ l i = true := by
  have isPivot : (loc hl i).val = 0 ↔ i.val = (firstTrue hl).val := by
    rw [loc, place_val]
    split_ifs <;> first | omega | (simp only [false_iff]; omega)
  rw [isPivot, no_earlier_iff hl i]
  constructor
  · intro sameVal
    have same : i = firstTrue hl := Fin.ext sameVal
    exact ⟨sameVal.le, same ▸ firstTrue_true hl⟩
  · rintro ⟨bound, bit⟩
    exact Nat.le_antisymm bound (firstTrue_le hl bit)

theorem loc_succ_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v) :
    (loc hl i).val = i.val + 1 ↔ (∀ j : Fin v, j.val < i.val → l j = false) ∧
      l i = false := by
  have isBefore : (loc hl i).val = i.val + 1 ↔ i.val < (firstTrue hl).val := by
    rw [loc, place_val]
    split_ifs <;> first | omega | (simp only [false_iff]; omega)
  rw [isBefore, no_earlier_iff hl i]
  constructor
  · intro before
    exact ⟨before.le, false_before_first hl before⟩
  · rintro ⟨bound, bit⟩
    rcases lt_or_eq_of_le bound with before | sameVal
    · exact before
    · have same : i = firstTrue hl := Fin.ext sameVal
      have atPivot : l i = true := same ▸ firstTrue_true hl
      rw [bit] at atPivot
      contradiction

theorem loc_self_iff {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v)
    (hi : 0 < i.val) :
    (loc hl i).val = i.val ↔ ∃ j : Fin v, j.val < i.val ∧ l j = true := by
  rw [loc, place_val, earlier_true_iff hl i]
  split_ifs <;> omega

theorem loc_allowed {v : Nat} {l : Fin v → Bool} (hl : ∃ j, l j = true) (i : Fin v) :
    Allowed l i (loc hl i).val := by
  by_cases before : i.val < (firstTrue hl).val
  · have bound := (firstTrue hl).isLt
    exact Or.inr (Or.inl ⟨by omega, by simp [loc, place_val, before],
      false_before_first hl before⟩)
  · by_cases sameVal : i.val = (firstTrue hl).val
    · have same : i = firstTrue hl := Fin.ext sameVal
      exact Or.inl ⟨by simp [loc, place_val, sameVal], same ▸ firstTrue_true hl⟩
    · exact Or.inr (Or.inr ⟨by omega, by simp [loc, place_val, before, sameVal]⟩)

end PEqualNP.Outside.L_meta_61135.Clause

namespace PEqualNP.SparseTriples

-- The finite-cycle argument is adapted from the accepted L-meta-61134.
private theorem cycleUniform (m : Nat) (p : Fin (m+1) → Bool)
    (h : Function.Injective (fun j : Fin (m+1) =>
      if p j then j.val else (j.val+1)%(m+1))) : ∀ j, p j = p 0 := by
  let idx (a : Nat) : Fin (m+1) := ⟨a % (m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have atVal (j : Fin (m+1)) : idx j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have atZero : idx 0 = 0 := by
    apply Fin.ext
    simp [idx]
  have atPeriod : idx (m+1) = 0 := by
    apply Fin.ext
    simp [idx]
  have step (a : Nat) (ha : p (idx a) = false) : p (idx (a+1)) = false := by
    cases hb : p (idx (a+1)) with
    | false => rfl
    | true =>
        have same : idx a = idx (a+1) := h (by simp [ha, hb, idx, Nat.mod_add_mod])
        have impossible : (false : Bool) = true :=
          ha.symm.trans ((congrArg p same).trans hb)
        cases impossible
  have forward (a b : Nat) (ha : p (idx a) = false) : p (idx (a+b)) = false := by
    induction b with
    | zero => simpa using ha
    | succ b ih => exact step (a+b) ih
  intro j
  by_cases h0 : p 0 = false
  · have hj := forward 0 j.val (atZero.symm ▸ h0)
    simpa [atVal, h0] using hj
  · cases hj : p j with
    | false =>
        have endFalse := forward j.val (m+1-j.val) (atVal j |>.symm ▸ hj)
        have endIndex : j.val + (m+1-j.val) = m+1 := by have := j.isLt; omega
        rw [endIndex, atPeriod] at endFalse
        exact (h0 endFalse).elim
    | true => cases hz : p 0 <;> simp_all

private def rotate {m : Nat} (j : Fin (m+1)) : Fin (m+1) :=
  ⟨(j.val+1)%(m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private theorem rotate_injective (m : Nat) : Function.Injective (@rotate m) := by
  intro j k equal
  have same : (j.val+1)%(m+1) = (k.val+1)%(m+1) := congrArg Fin.val equal
  have undo (i : Fin (m+1)) : (((i.val+1)%(m+1))+m)%(m+1) = i.val := by
    rw [Nat.mod_add_mod, show i.val+1+m = i.val+(m+1) by omega]
    simp [Nat.mod_eq_of_lt i.isLt]
  exact Fin.ext ((undo j).symm.trans
    ((congrArg (fun w : Nat => (w+m)%(m+1)) same).trans (undo k)))

section

variable {S : Type} [Fintype S] {v : Nat}
variable (owner : S → Fin v) (home : Fin v → S) (home_owner : ∀ i, owner (home i) = i)

private abbrev Slots (i : Fin v) := {s : S // owner s = i}

private abbrev lastIndex (i : Fin v) := Fintype.card (Slots owner i) - 1

include home home_owner in
private theorem lastIndex_size (i : Fin v) : Fintype.card (Slots owner i) =
    lastIndex owner i + 1 := by
  have positive : 0 < Fintype.card (Slots owner i) :=
    Fintype.card_pos_iff.mpr ⟨⟨home i,home_owner i⟩⟩
  change _ = Fintype.card (Slots owner i) - 1 + 1
  omega

private noncomputable def fiberOrder (i : Fin v) :
    Slots owner i ≃ Fin (lastIndex owner i + 1) :=
  (Fintype.equivFin _).trans (finCongr (lastIndex_size owner home home_owner i))

private noncomputable def stepWithin (i : Fin v) (s : Slots owner i) : Slots owner i :=
  let e := fiberOrder owner home home_owner i
  e.symm (rotate (e s))

noncomputable def fiberNext (s : S) : S :=
  (stepWithin owner home home_owner (owner s) ⟨s,rfl⟩).val

theorem fiberNext_owner (s : S) : owner (fiberNext owner home home_owner s) = owner s :=
  (stepWithin owner home home_owner (owner s) ⟨s,rfl⟩).property

private theorem fiberNext_within (i : Fin v) (s : Slots owner i) :
    fiberNext owner home home_owner s.val = (stepWithin owner home home_owner i s).val := by
  obtain ⟨s,hs⟩ := s
  subst i
  rfl

theorem uniform_choice (p : S → Bool)
    (injective : Function.Injective (fun s => if p s then s else fiberNext owner home home_owner s)) :
    ∀ s, p s = p (home (owner s)) := by
  intro s
  let i := owner s
  let e := fiberOrder owner home home_owner i
  let q (j : Fin (lastIndex owner i + 1)) : Bool := p (e.symm j).val
  have transfer (j : Fin (lastIndex owner i + 1)) :
      (e.symm (if q j then j else rotate j)).val =
        if p (e.symm j).val then (e.symm j).val else fiberNext owner home home_owner (e.symm j).val := by
    change (e.symm (if p (e.symm j).val then j else rotate j)).val = _
    cases p (e.symm j).val
    · simp only [Bool.false_eq_true, ite_false]
      rw [fiberNext_within owner home home_owner i (e.symm j)]
      change _ = (e.symm (rotate (e (e.symm j)))).val
      rw [e.apply_symm_apply]
    · simp
  have injectiveIdx : Function.Injective (fun j : Fin (lastIndex owner i + 1) =>
      if q j then j.val else (j.val+1)%(lastIndex owner i + 1)) := by
    intro j k equal
    have indexEqual : (if q j then j else rotate j) = (if q k then k else rotate k) := by
      apply Fin.ext
      simpa only [apply_ite Fin.val, rotate] using equal
    have inputEqual := injective ((transfer j).symm.trans ((congrArg
      (fun z => (e.symm z).val) indexEqual).trans (transfer k)))
    exact e.symm.injective (Subtype.ext inputEqual)
  have uniform := cycleUniform (lastIndex owner i) q injectiveIdx
  let current : Slots owner i := ⟨s,rfl⟩
  let first : Slots owner i := ⟨home i,home_owner i⟩
  have equal := (uniform (e current)).trans (uniform (e first)).symm
  simpa only [q, Equiv.symm_apply_apply] using equal

theorem uniform_choice_injective (Y : Fin v → Bool) :
    Function.Injective (fun s => if Y (owner s) then s else fiberNext owner home home_owner s) := by
  have preserves (s : S) :
      owner (if Y (owner s) then s else fiberNext owner home home_owner s) = owner s := by
    cases Y (owner s) <;> simp [fiberNext_owner]
  intro s t equal
  have sameOwner : owner s = owner t :=
    (preserves s).symm.trans ((congrArg owner equal).trans (preserves t))
  change (if Y (owner s) then s else fiberNext owner home home_owner s) =
    (if Y (owner t) then t else fiberNext owner home home_owner t) at equal
  rw [← sameOwner] at equal
  cases h : Y (owner s)
  · simp only [h, Bool.false_eq_true, ite_false] at equal
    let a : Slots owner (owner s) := ⟨s,rfl⟩
    let b : Slots owner (owner s) := ⟨t,sameOwner.symm⟩
    have stepEqual : stepWithin owner home home_owner (owner s) a =
        stepWithin owner home home_owner (owner s) b := by
      apply Subtype.ext
      rw [← fiberNext_within owner home home_owner, ← fiberNext_within owner home home_owner]
      exact equal
    let e := fiberOrder owner home home_owner (owner s)
    have rotated : rotate (e a) = rotate (e b) := e.symm.injective stepEqual
    exact congrArg Subtype.val (e.injective (rotate_injective _ rotated))
  · simpa [h] using equal

end

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

abbrev Formula (v m : Nat) (len : Fin m → Nat) :=
  (h : Fin m) → Fin (len h) → Fin v × Bool

abbrev Occurrence {m : Nat} (len : Fin m → Nat) := Σ h : Fin m, Fin (len h)
abbrev Slot (v : Nat) {m : Nat} (len : Fin m → Nat) := Fin v ⊕ Occurrence len

def occurrences {m : Nat} (len : Fin m → Nat) : Nat := ∑ h, len h
def slots (v : Nat) {m : Nat} (len : Fin m → Nat) : Nat := v + occurrences len
def budget (v : Nat) {m : Nat} (len : Fin m → Nat) : Nat := 2 * slots v len

def Satisfies {v m : Nat} {len : Fin m → Nat} (U : Finset (Fin v))
    (F : Formula v m len) (X Y : Fin v → Bool) : Prop :=
  (∀ i ∈ U, Y i = X i) ∧ ∀ h : Fin m, ∃ j : Fin (len h), Y (F h j).1 = (F h j).2

def owner {v m : Nat} {len : Fin m → Nat} (F : Formula v m len) :
    Slot v len → Fin v
  | .inl i => i
  | .inr ⟨h, j⟩ => (F h j).1

def literal {v m : Nat} {len : Fin m → Nat} (F : Formula v m len)
    (h : Fin m) (j : Fin (len h)) (y : Bool) : Bool :=
  decide (y = (F h j).2)

abbrev Left (v : Nat) {m : Nat} (len : Fin m → Nat) :=
  Slot v len ⊕ ((Fin v × Bool) ⊕ (Occurrence len ⊕ Fin m))
abbrev Middle (v : Nat) {m : Nat} (len : Fin m → Nat) :=
  Slot v len ⊕ (Fin v ⊕ Occurrence len)
abbrev Right (v : Nat) {m : Nat} (len : Fin m → Nat) := Slot v len × Bool
abbrev Triple (v : Nat) {m : Nat} (len : Fin m → Nat) :=
  Left v len × Middle v len × Right v len

def pinPort {v m : Nat} {len : Fin m → Nat} (i : Fin v) (z : Bool) : Left v len :=
  .inr (.inl (i, z))

def clausePort {v m : Nat} {len : Fin m → Nat} (o : Occurrence len) : Left v len :=
  .inr (.inr (.inl o))

def emptyPort {v m : Nat} {len : Fin m → Nat} (h : Fin m) : Left v len :=
  .inr (.inr (.inr h))

def liftPort {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool) : Middle v len → Left v len
  | .inl s => .inl s
  | .inr (.inl i) => pinPort i (X i)
  | .inr (.inr o) => clausePort o

def Required {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool) : Left v len → Prop
  | .inl _ => True
  | .inr (.inl (i, z)) => z = X i
  | .inr (.inr (.inl _)) => True
  | .inr (.inr (.inr h)) => len h = 0

theorem liftPort_required {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool)
    (b : Middle v len) : Required X (liftPort X b) := by
  rcases b with s | (i | o) <;> simp [liftPort, Required, pinPort, clausePort]

theorem liftPort_injective {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool) :
    Function.Injective (liftPort (len := len) X) := by
  intro a b h
  rcases a with s | (i | o) <;> rcases b with t | (j | p) <;>
    simp_all [liftPort, pinPort, clausePort]

theorem card_occurrences {m : Nat} (len : Fin m → Nat) :
    Fintype.card (Occurrence len) = occurrences len := by
  simp [occurrences, Occurrence, Fintype.card_sigma]

theorem card_parts {v m : Nat} {len : Fin m → Nat} :
    Fintype.card (Left v len) + Fintype.card (Middle v len) + Fintype.card (Right v len) =
      7*v + 6*occurrences len + m := by
  simp only [Left, Middle, Right, Slot, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, card_occurrences]
  omega

theorem card_middle {v m : Nat} {len : Fin m → Nat} :
    Fintype.card (Middle v len) = budget v len := by
  simp only [Middle, Slot, Fintype.card_sum, Fintype.card_fin, card_occurrences, budget, slots]
  omega

theorem card_right {v m : Nat} {len : Fin m → Nat} :
    Fintype.card (Right v len) = budget v len := by
  simp [Right, Slot, Fintype.card_prod, budget, slots, occurrences]
  omega

def Covers {v m : Nat} {len : Fin m → Nat} (X : Fin v → Bool) (W : Finset (Triple v len)) : Prop :=
  W.card ≤ budget v len ∧
  (∀ a, Required X a ↔ ∃ t ∈ W, t.1 = a) ∧
  (∀ b, ∃ t ∈ W, t.2.1 = b) ∧
  (∀ c, ∃ t ∈ W, t.2.2 = c)

private theorem card_image_lower {α β ρ : Type} [Fintype ρ] {W : Finset α}
    {coord : α → β} [DecidableEq β] (place : ρ → β) (inj : Function.Injective place)
    (covers : ∀ i, ∃ t ∈ W, coord t = place i) :
    Fintype.card ρ ≤ (W.image coord).card := by
  have sub : Finset.univ.image place ⊆ W.image coord := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, ht, he⟩ := covers i
    exact Finset.mem_image.mpr ⟨t, ht, he⟩
  simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card sub

theorem cover_card {v m : Nat} {len : Fin m → Nat} {X : Fin v → Bool} {W : Finset (Triple v len)}
    (cover : Covers X W) : W.card = budget v len := by
  have h := card_image_lower id Function.injective_id cover.2.2.1
  rw [card_middle] at h
  exact le_antisymm cover.1 (h.trans Finset.card_image_le)

theorem separate_left {v m : Nat} {len : Fin m → Nat} {X : Fin v → Bool} {W : Finset (Triple v len)}
    (cover : Covers X W) : Set.InjOn (fun t : Triple v len => t.1) W := by
  have h := card_image_lower (liftPort X) (liftPort_injective X)
    (fun i => (cover.2.1 (liftPort X i)).1 (liftPort_required X i))
  rw [card_middle] at h
  exact Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le (cover.1.trans h))

theorem separate_middle {v m : Nat} {len : Fin m → Nat} {X : Fin v → Bool} {W : Finset (Triple v len)}
    (cover : Covers X W) : Set.InjOn (fun t : Triple v len => t.2.1) W := by
  have h := card_image_lower id Function.injective_id cover.2.2.1
  rw [card_middle] at h
  exact Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le (cover.1.trans h))

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

open PEqualNP.Outside.L_meta_61134

variable {v m : Nat} {len : Fin m → Nat}

noncomputable def nextSlot (F : Formula v m len) (s : Slot v len) : Slot v len :=
  fiberNext (owner F) Sum.inl (fun _ => rfl) s

noncomputable def cycleTrip (F : Formula v m len) (s : Slot v len) (y : Bool) : Triple v len :=
  (.inl s, .inl (if y then s else nextSlot F s), (s, !y))

def pinTrip (i : Fin v) (z y : Bool) : Triple v len :=
  (pinPort i z, .inr (.inl i), (.inl i, y))

def clauseTrip (h : Fin m) (j a : Fin (len h)) (y : Bool) : Triple v len :=
  (clausePort ⟨h, a⟩, .inr (.inr ⟨h, a⟩), (.inr ⟨h, j⟩, y))

abbrev Choice (v : Nat) {m : Nat} (len : Fin m → Nat) :=
  (Slot v len × Bool) ⊕ ((Fin v × Bool × Bool) ⊕ (Occurrence len × Bool × Bool))

private def placeOption {n : Nat} (j : Fin n) (lit stay : Bool) : Option (Fin n) :=
  if stay then
    if 0 < j.val then some j else none
  else if lit then some ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  else if h : j.val + 1 < n then some ⟨j.val + 1, h⟩ else none

private theorem place_option_spec {n : Nat} (j a : Fin n) (l : Bool) :
    (∃ stay : Bool, placeOption j l stay = some a) ↔
      Clause.Allowed (fun _ => l) j a.val := by
  constructor
  · rintro ⟨stay, hs⟩
    cases stay
    · cases l
      · by_cases h : j.val + 1 < n
        · simp [placeOption, h] at hs
          exact Or.inr (Or.inl ⟨h, (congrArg Fin.val hs).symm, rfl⟩)
        · simp [placeOption, h] at hs
      · simp [placeOption] at hs
        exact Or.inl ⟨(congrArg Fin.val hs).symm, rfl⟩
    · by_cases h : 0 < j.val
      · simp [placeOption, h] at hs
        exact Or.inr (Or.inr ⟨h, (congrArg Fin.val hs).symm⟩)
      · simp [placeOption, h] at hs
  · rintro (⟨zero, h⟩ | ⟨next, hn, h⟩ | ⟨pos, he⟩)
    · change l = true at h
      refine ⟨false, ?_⟩
      simp only [placeOption, Bool.false_eq_true, ite_false, h, ite_true, Option.some.injEq]
      apply Fin.ext
      exact zero.symm
    · change l = false at h
      refine ⟨false, ?_⟩
      simp only [placeOption, h, Bool.false_eq_true, ite_false, dite_eq_left next, Option.some.injEq]
      apply Fin.ext
      exact hn.symm
    · exact ⟨true, by simp [placeOption, pos, Fin.ext he]⟩

noncomputable def candidate (U : Finset (Fin v)) (F : Formula v m len) :
    Choice v len → Option (Triple v len)
  | .inl (s, y) => some (cycleTrip F s y)
  | .inr (.inl (i, z, y)) =>
      if i ∈ U → y = z then some (pinTrip i z y) else none
  | .inr (.inr (⟨h, j⟩, y, stay)) =>
      (placeOption j (literal F h j y) stay).map (fun a => clauseTrip h j a y)

noncomputable def Board (U : Finset (Fin v)) (F : Formula v m len) : Finset (Triple v len) := by
  classical
  exact Finset.univ.biUnion fun w : Choice v len => (candidate U F w).toFinset

theorem mem_board {U : Finset (Fin v)} {F : Formula v m len} {t : Triple v len} :
    t ∈ Board U F ↔
      (∃ s y, t = cycleTrip F s y) ∨
      (∃ i z y, (i ∈ U → y = z) ∧ t = pinTrip i z y) ∨
      (∃ h j a y, Clause.Allowed (fun _ => literal F h j y) j a.val ∧
        t = clauseTrip h j a y) := by
  classical
  simp only [Board, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset]
  constructor
  · rintro ⟨⟨s, y⟩ | (⟨i, z, y⟩ | ⟨⟨h, j⟩, y, stay⟩), ht⟩
    · exact Or.inl ⟨s, y, by simpa [candidate, eq_comm] using ht⟩
    · by_cases hp : i ∈ U → y = z
      · simp only [candidate, ite_eq_left hp, Option.mem_some_iff] at ht
        exact Or.inr (Or.inl ⟨i, z, y, hp, ht.symm⟩)
      · simp [candidate, hp] at ht
    · cases q : placeOption j (literal F h j y) stay with
      | none => simp [candidate, q] at ht
      | some a =>
        simp only [candidate, q, Option.map_some, Option.mem_some_iff] at ht
        exact Or.inr (Or.inr ⟨h, j, a, y, (place_option_spec j a _).mp ⟨stay, q⟩, ht.symm⟩)
  · rintro (⟨s, y, rfl⟩ | ⟨i, z, y, hp, rfl⟩ | ⟨h, j, a, y, hok, rfl⟩)
    · exact ⟨.inl (s, y), by simp [candidate]⟩
    · exact ⟨.inr (.inl (i, z, y)), by simpa [candidate] using hp⟩
    · obtain ⟨stay, stay_ok⟩ := (place_option_spec j a _).mpr hok
      exact ⟨.inr (.inr (⟨h, j⟩, y, stay)), by simp [candidate, stay_ok]⟩

theorem board_card (U : Finset (Fin v)) (F : Formula v m len) :
    (Board U F).card ≤ 6 * slots v len := by
  classical
  unfold Board
  calc
    _ ≤ ∑ w : Choice v len, ((candidate U F w).toFinset).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _w : Choice v len, (1 : Nat) := by
      apply Finset.sum_le_sum
      intro w _
      cases candidate U F w <;> simp
    _ = 6 * slots v len := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Choice, Slot,
        Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        card_occurrences, slots]
      norm_num
      omega

def Solves (U : Finset (Fin v)) (F : Formula v m len) (X Y : Fin v → Bool)
    (W : Finset (Triple v len)) : Prop :=
  W ⊆ Board U F ∧ Covers X W ∧ ∀ i, Y i = true ↔ cycleTrip F (.inl i) true ∈ W

def Placement (F : Formula v m len) (Y : Fin v → Bool)
    (p : (h : Fin m) → Fin (len h) → Fin (len h)) : Prop :=
  (∀ h, Function.Injective (p h)) ∧
  ∀ h j, Clause.Allowed (fun k => literal F h k (Y (F h k).1)) j (p h j).val

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

open PEqualNP.Outside.L_meta_61134

variable {v m : Nat} {len : Fin m → Nat}
variable {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
variable {W : Finset (Triple v len)}

private theorem cycle_bit {s : Slot v len} {a b : Bool}
    (same : cycleTrip F s a = cycleTrip F s b) : a = b := by
  have bit : (!a) = (!b) := congrArg (fun t : Triple v len => t.2.2.2) same
  cases a <;> cases b <;> simp_all

theorem cycles_present (H : Solves U F X Y W) :
    ∀ s : Slot v len, cycleTrip F s (Y (owner F s)) ∈ W := by
  classical
  have available (s : Slot v len) : ∃ b, cycleTrip F s b ∈ W := by
    obtain ⟨t,ht,left⟩ := (H.2.1.2.1 (.inl s)).1 trivial
    rcases mem_board.mp (H.1 ht) with ⟨r,b,rfl⟩ | ⟨i,z,y,_,rfl⟩ |
        ⟨h,j,a,y,_,rfl⟩
    · have equal : r = s := Sum.inl.inj left
      exact ⟨b,equal ▸ ht⟩
    · simp [pinTrip, pinPort] at left
    · simp [clauseTrip, clausePort] at left
  choose bit present using available
  have injective : Function.Injective (fun s => if bit s then s else nextSlot F s) := by
    intro s t same
    have mid : (cycleTrip F s (bit s)).2.1 = (cycleTrip F t (bit t)).2.1 :=
      congrArg Sum.inl same
    have equal := separate_middle H.2.1 (present s) (present t) mid
    exact Sum.inl.inj (congrArg (fun t : Triple v len => t.1) equal)
  have uniform := uniform_choice (owner F) Sum.inl (fun _ => rfl) bit injective
  have pinBit (i : Fin v) : bit (.inl i) = Y i := by
    have read : Y i = true ↔ bit (.inl i) = true := by
      rw [H.2.2 i]
      constructor
      · intro positive
        exact cycle_bit (separate_left H.2.1 (present (.inl i)) positive rfl)
      · intro value
        simpa only [value] using present (.inl i)
    cases ha : bit (.inl i) <;> cases hb : Y i
    · rfl
    · exact False.elim (Bool.false_ne_true (ha.symm.trans (read.mp hb)))
    · exact False.elim (Bool.false_ne_true (hb.symm.trans (read.mpr ha)))
    · rfl
  intro s
  simpa only [uniform s, pinBit (owner F s)] using present s

private theorem no_empty (H : Solves U F X Y W) (h : Fin m) : 0 < len h := by
  by_contra hn
  have empty : len h = 0 := by omega
  obtain ⟨t,ht,left⟩ := (H.2.1.2.1 (emptyPort h)).mp empty
  rcases mem_board.mp (H.1 ht) with ⟨s,b,rfl⟩ | ⟨i,z,y,_,rfl⟩ |
      ⟨h',j,a,y,_,rfl⟩ <;>
    simp [cycleTrip, pinTrip, clauseTrip, emptyPort, pinPort, clausePort] at left

private theorem leftover_not_cycle (H : Solves U F X Y W)
    (cycles : ∀ s : Slot v len, cycleTrip F s (Y (owner F s)) ∈ W)
    {s r : Slot v len} {b : Bool}
    (on : cycleTrip F r b ∈ W)
    (right : (cycleTrip F r b).2.2 = (s,Y (owner F s))) : False := by
  have sameSlot : r = s := congrArg Prod.fst right
  subst r
  have same := separate_left H.2.1 on (cycles s) rfl
  have bit := cycle_bit same
  have neg : (!b) = Y (owner F s) := congrArg Prod.snd right
  rw [bit] at neg
  cases h : Y (owner F s) <;> simp [h] at neg

private theorem pin_present (H : Solves U F X Y W)
    (cycles : ∀ s : Slot v len, cycleTrip F s (Y (owner F s)) ∈ W) (i : Fin v) :
    (i ∈ U → Y i = X i) ∧ pinTrip (len := len) i (X i) (Y i) ∈ W := by
  obtain ⟨t,ht,right⟩ := H.2.1.2.2.2 (.inl i,Y i)
  rcases mem_board.mp (H.1 ht) with ⟨s,b,rfl⟩ | ⟨r,z,y,pins,rfl⟩ |
      ⟨h,j,a,y,_,rfl⟩
  · exact (leftover_not_cycle H cycles ht right).elim
  · have same : r = i := Sum.inl.inj (congrArg Prod.fst right)
    have bit : y = Y i := congrArg Prod.snd right
    subst r
    subst y
    have sign : z = X i := (H.2.1.2.1 (pinPort i z)).2
      ⟨_,ht,rfl⟩
    subst z
    exact ⟨pins,ht⟩
  · have conflict := congrArg Prod.fst right
    simp [clauseTrip] at conflict

private theorem clause_present (H : Solves U F X Y W)
    (cycles : ∀ s : Slot v len, cycleTrip F s (Y (owner F s)) ∈ W)
    (h : Fin m) (j : Fin (len h)) :
    ∃ a : Fin (len h), Clause.Allowed (fun k => literal F h k (Y (F h k).1)) j a.val ∧
      clauseTrip h j a (Y (F h j).1) ∈ W := by
  obtain ⟨t,ht,right⟩ := H.2.1.2.2.2 (.inr ⟨h,j⟩,Y (F h j).1)
  rcases mem_board.mp (H.1 ht) with ⟨s,b,rfl⟩ | ⟨i,z,y,_,rfl⟩ |
      ⟨h',j',a,y,allowed,rfl⟩
  · exact (leftover_not_cycle H cycles ht right).elim
  · have conflict := congrArg Prod.fst right
    simp [pinTrip] at conflict
  · have same : (⟨h',j'⟩ : Occurrence len) = ⟨h,j⟩ :=
      Sum.inr.inj (congrArg Prod.fst right)
    have sameClause : h' = h := congrArg Sigma.fst same
    subst h'
    have sameIndex : j' = j := eq_of_heq ((Sigma.mk.inj_iff.mp same).2)
    have bit : y = Y (F h j).1 := congrArg Prod.snd right
    subst j'
    subst y
    exact ⟨a,allowed,ht⟩

theorem recover_fills (H : Solves U F X Y W) :
    Satisfies U F X Y ∧
      (∀ i, pinTrip (len := len) i (X i) (Y i) ∈ W) ∧
      ∃ p, Placement F Y p ∧ ∀ h j, clauseTrip h j (p h j) (Y (F h j).1) ∈ W := by
  classical
  have cycles := cycles_present H
  have pins := pin_present H cycles
  choose p hp using clause_present H cycles
  have injective (h : Fin m) : Function.Injective (p h) := by
    intro j k same
    have mid : (clauseTrip (v := v) h j (p h j) (Y (F h j).1)).2.1 =
        (clauseTrip (v := v) h k (p h k) (Y (F h k).1)).2.1 := by
      simp only [clauseTrip,same]
    have equal := separate_middle H.2.1 (hp h j).2 (hp h k).2 mid
    have occ : (⟨h,j⟩ : Occurrence len) = ⟨h,k⟩ :=
      Sum.inr.inj (congrArg (fun t : Triple v len => t.2.2.1) equal)
    exact eq_of_heq ((Sigma.mk.inj_iff.mp occ).2)
  refine ⟨⟨fun i => (pins i).1, ?_⟩,fun i => (pins i).2,
    p,⟨injective,fun h j => (hp h j).1⟩,fun h j => (hp h j).2⟩
  intro h
  obtain ⟨j,hj⟩ := Clause.satisfies (no_empty H h)
    (fun k => literal F h k (Y (F h k).1)) (p h) (injective h) (fun j => (hp h j).1)
  exact ⟨j,of_decide_eq_true hj⟩

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

open PEqualNP.Outside.L_meta_61134

variable {v m : Nat} {len : Fin m → Nat}

abbrev Places (len : Fin m → Nat) := (h : Fin m) → Fin (len h) → Fin (len h)

noncomputable def layout (F : Formula v m len) (X Y : Fin v → Bool) (p : Places len) :
    Slot v len × Bool → Triple v len
  | (s, true) => cycleTrip F s (Y (owner F s))
  | (.inl i, false) => pinTrip i (X i) (Y i)
  | (.inr ⟨h, j⟩, false) => clauseTrip h j (p h j) (Y (F h j).1)

noncomputable def witness (F : Formula v m len) (X Y : Fin v → Bool) (p : Places len) :
    Finset (Triple v len) := by
  classical
  exact Finset.univ.image (layout F X Y p)

theorem layout_mem (F : Formula v m len) (X Y : Fin v → Bool) (p : Places len)
    (s : Slot v len) (b : Bool) : layout F X Y p (s, b) ∈ witness F X Y p := by
  classical
  exact Finset.mem_image.mpr ⟨(s, b), Finset.mem_univ _, rfl⟩

theorem mem_witness {F : Formula v m len} {X Y : Fin v → Bool} {p : Places len} {t : Triple v len} :
    t ∈ witness F X Y p ↔
      (∃ s, t = cycleTrip F s (Y (owner F s))) ∨
      (∃ i, t = pinTrip i (X i) (Y i)) ∨
      (∃ h j, t = clauseTrip h j (p h j) (Y (F h j).1)) := by
  classical
  constructor
  · intro ht
    obtain ⟨⟨s, b⟩, -, rfl⟩ := Finset.mem_image.mp ht
    cases b
    · rcases s with i | ⟨h,j⟩
      · exact Or.inr (Or.inl ⟨i,rfl⟩)
      · exact Or.inr (Or.inr ⟨h,j,rfl⟩)
    · exact Or.inl ⟨s,rfl⟩
  · rintro (⟨s,rfl⟩ | ⟨i,rfl⟩ | ⟨h,j,rfl⟩)
    · exact layout_mem F X Y p s true
    · exact layout_mem F X Y p (.inl i) false
    · exact layout_mem F X Y p (.inr ⟨h,j⟩) false

theorem card_witness_le (F : Formula v m len) (X Y : Fin v → Bool) (p : Places len) :
    (witness F X Y p).card ≤ budget v len := by
  classical
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Slot v len × Bool)))
    (f := layout F X Y p)
  simpa only [witness, Finset.card_univ, Right, card_right] using h

theorem witness_cycle_iff {F : Formula v m len} {X Y : Fin v → Bool} {p : Places len}
    (s : Slot v len) (y : Bool) :
    cycleTrip F s y ∈ witness F X Y p ↔ y = Y (owner F s) := by
  constructor
  · intro ht
    rcases mem_witness.mp ht with ⟨r, eq⟩ | ⟨i, eq⟩ | ⟨h, j, eq⟩
    · have same : s = r := Sum.inl.inj (congrArg Prod.fst eq)
      subst r
      have hbit : (!y) = (!(Y (owner F s))) := congrArg (fun t : Triple v len => t.2.2.2) eq
      cases y <;> cases h : Y (owner F s) <;> simp_all
    · have invalid := congrArg Prod.fst eq
      simp [cycleTrip, pinTrip, pinPort] at invalid
    · have invalid := congrArg Prod.fst eq
      simp [cycleTrip, clauseTrip, clausePort] at invalid
  · rintro rfl
    exact layout_mem F X Y p s true

theorem witness_pin_iff {F : Formula v m len} {X Y : Fin v → Bool} {p : Places len}
    (i : Fin v) (z y : Bool) :
    pinTrip i z y ∈ witness F X Y p ↔ z = X i ∧ y = Y i := by
  constructor
  · intro ht
    rcases mem_witness.mp ht with ⟨s, eq⟩ | ⟨i', eq⟩ | ⟨h,j,eq⟩
    · have invalid := congrArg Prod.fst eq
      simp [pinTrip, pinPort, cycleTrip] at invalid
    · have e : (i,z) = (i', X i') :=
        Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst eq))
      have same : i = i' := congrArg Prod.fst e
      subst i'
      exact ⟨congrArg Prod.snd e, congrArg (fun t : Triple v len => t.2.2.2) eq⟩
    · have invalid := congrArg Prod.fst eq
      simp [pinTrip, pinPort, clauseTrip, clausePort] at invalid
  · rintro ⟨rfl, rfl⟩
    exact layout_mem F X Y p (.inl i) false

theorem witness_clause_iff {F : Formula v m len} {X Y : Fin v → Bool} {p : Places len}
    (h : Fin m) (j a : Fin (len h)) (y : Bool) :
    clauseTrip h j a y ∈ witness F X Y p ↔ y = Y (F h j).1 ∧ a = p h j := by
  constructor
  · intro ht
    rcases mem_witness.mp ht with ⟨s,eq⟩ | ⟨i,eq⟩ | ⟨h',j',eq⟩
    · have invalid := congrArg Prod.fst eq
      simp [clauseTrip, clausePort, cycleTrip] at invalid
    · have invalid := congrArg Prod.fst eq
      simp [clauseTrip, clausePort, pinTrip, pinPort] at invalid
    · have source : (⟨h,j⟩ : Occurrence len) = ⟨h',j'⟩ :=
        Sum.inr.inj (congrArg (fun t : Triple v len => t.2.2.1) eq)
      have hh : h = h' := congrArg Sigma.fst source
      subst h'
      have same : j = j' := eq_of_heq (Sigma.mk.inj_iff.mp source).2
      subst j'
      have dest : (⟨h,a⟩ : Occurrence len) = ⟨h,p h j⟩ :=
        Sum.inr.inj (Sum.inr.inj (congrArg (fun t : Triple v len => t.2.1) eq))
      exact ⟨congrArg (fun t : Triple v len => t.2.2.2) eq,
        eq_of_heq (Sigma.mk.inj_iff.mp dest).2⟩
  · rintro ⟨rfl, rfl⟩
    exact layout_mem F X Y p (.inr ⟨h,j⟩) false

theorem witness_solves {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) {p : Places len} (hp : Placement F Y p) :
    Solves U F X Y (witness F X Y p) := by
  have cyc (s : Slot v len) : cycleTrip F s (Y (owner F s)) ∈ witness F X Y p :=
    layout_mem F X Y p s true
  have pin (i : Fin v) : pinTrip i (X i) (Y i) ∈ witness F X Y p :=
    layout_mem F X Y p (.inl i) false
  have fill (h : Fin m) (j : Fin (len h)) : clauseTrip h j (p h j) (Y (F h j).1) ∈ witness F X Y p :=
    layout_mem F X Y p (.inr ⟨h,j⟩) false
  have dest (h : Fin m) : Function.Surjective (p h) := Finite.surjective_of_injective (hp.1 h)
  refine ⟨?_, ⟨card_witness_le F X Y p, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    apply mem_board.mpr
    rcases mem_witness.mp ht with ⟨s,rfl⟩ | ⟨i,rfl⟩ | ⟨h,j,rfl⟩
    · exact Or.inl ⟨s,_,rfl⟩
    · exact Or.inr (Or.inl ⟨i,_,_,sat.1 i,rfl⟩)
    · exact Or.inr (Or.inr ⟨h,j,p h j,_,hp.2 h j,rfl⟩)
  · intro a
    constructor
    · intro ha
      rcases a with s | (⟨i,z⟩ | (⟨h,a⟩ | h))
      · exact ⟨_,cyc s,rfl⟩
      · change z = X i at ha
        exact ⟨_,pin i,by rw [ha]; rfl⟩
      · obtain ⟨j,hj⟩ := dest h a
        exact ⟨_,fill h j,by rw [show (clauseTrip h j (p h j) (Y (F h j).1)).1 =
          clausePort ⟨h,p h j⟩ from rfl, hj]; rfl⟩
      · obtain ⟨j,-⟩ := sat.2 h
        change len h = 0 at ha
        exact (by have := j.isLt; omega)
    · rintro ⟨t,ht,rfl⟩
      rcases mem_witness.mp ht with ⟨s,rfl⟩ | ⟨i,rfl⟩ | ⟨h,j,rfl⟩ <;> trivial
  · rintro (s | (i | ⟨h,a⟩))
    · have surj := Finite.surjective_of_injective
        (uniform_choice_injective (owner F) Sum.inl (fun _ => rfl) Y)
      obtain ⟨s', hs'⟩ := surj s
      exact ⟨_,cyc s',congrArg Sum.inl hs'⟩
    · exact ⟨_,pin i,rfl⟩
    · obtain ⟨j,hj⟩ := dest h a
      exact ⟨_,fill h j,by change Sum.inr (Sum.inr (⟨h,p h j⟩ : Occurrence len)) = _; rw [hj]⟩
  · rintro ⟨s,b⟩
    by_cases he : b = Y (owner F s)
    · rcases s with i | ⟨h,j⟩
      · exact ⟨_,pin i,by rw [he]; rfl⟩
      · exact ⟨_,fill h j,by rw [he]; rfl⟩
    · have other : b = !(Y (owner F s)) := by cases b <;> cases h : Y (owner F s) <;> simp_all
      exact ⟨_,cyc s,by rw [other]; rfl⟩
  · intro i
    exact eq_comm.trans (witness_cycle_iff (.inl i) true).symm

private theorem some_literal {U : Finset (Fin v)} (F : Formula v m len)
    {X Y : Fin v → Bool} (sat : Satisfies U F X Y) (h : Fin m) :
    ∃ j, literal F h j (Y (F h j).1) = true := by
  simpa [literal] using sat.2 h

noncomputable def canonical {U : Finset (Fin v)} (F : Formula v m len)
    {X Y : Fin v → Bool} (sat : Satisfies U F X Y) : Places len :=
  fun h => PEqualNP.Outside.L_meta_61135.Clause.loc (some_literal F sat h)

theorem canonical_placement {U : Finset (Fin v)} (F : Formula v m len)
    {X Y : Fin v → Bool} (sat : Satisfies U F X Y) : Placement F Y (canonical F sat) :=
  ⟨fun h => PEqualNP.Outside.L_meta_61135.Clause.loc_injective (some_literal F sat h),
    fun h j => PEqualNP.Outside.L_meta_61135.Clause.loc_allowed (some_literal F sat h) j⟩

noncomputable def selected {U : Finset (Fin v)} (F : Formula v m len)
    {X Y : Fin v → Bool} (sat : Satisfies U F X Y) : Finset (Triple v len) :=
  witness F X Y (canonical F sat)

theorem selected_solves {U : Finset (Fin v)} (F : Formula v m len)
    {X Y : Fin v → Bool} (sat : Satisfies U F X Y) : Solves U F X Y (selected F sat) :=
  witness_solves sat (canonical_placement F sat)

theorem selected_cycle_mem {U : Finset (Fin v)} (F : Formula v m len) {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) (s : Slot v len) (y : Bool) :
    cycleTrip F s y ∈ selected F sat ↔ y = Y (owner F s) :=
  witness_cycle_iff s y

theorem selected_pin_mem {U : Finset (Fin v)} (F : Formula v m len) {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) (i : Fin v) (z y : Bool) :
    pinTrip i z y ∈ selected F sat ↔ z = X i ∧ y = Y i :=
  witness_pin_iff i z y

private theorem loc_matches {d : Nat} {l : Fin d → Bool} (hl : ∃ k, l k = true)
    (j a : Fin d) (valid : Clause.Allowed l j a.val) :
    a = PEqualNP.Outside.L_meta_61135.Clause.loc hl j ↔
    if 0 < j.val ∧ a.val = j.val then ∃ k : Fin d, k.val < j.val ∧ l k = true
    else ¬ ∃ k : Fin d, k.val < j.val ∧ l k = true := by
  rcases valid with ⟨zero, hit⟩ | ⟨bound, next, miss⟩ | ⟨pos, same⟩
  · rw [ite_eq_right (by omega), Fin.ext_iff, zero, eq_comm,
      PEqualNP.Outside.L_meta_61135.Clause.loc_zero_iff, hit]
    simp
  · rw [ite_eq_right (by omega), Fin.ext_iff, next, eq_comm,
      PEqualNP.Outside.L_meta_61135.Clause.loc_succ_iff, miss]
    simp
  · rw [ite_eq_left ⟨pos, same⟩, Fin.ext_iff, same, eq_comm]
    exact PEqualNP.Outside.L_meta_61135.Clause.loc_self_iff hl j pos

theorem selected_clause_mem {U : Finset (Fin v)} (F : Formula v m len) {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) (h : Fin m) (j a : Fin (len h)) (y : Bool)
    (valid : Clause.Allowed (fun _ => literal F h j y) j a.val) :
    clauseTrip h j a y ∈ selected F sat ↔
    y = Y (F h j).1 ∧
      (if 0 < j.val ∧ a.val = j.val then
        ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (Y (F h k).1) = true
      else ¬ ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (Y (F h k).1) = true) := by
  rw [selected, witness_clause_iff]
  apply and_congr_right
  intro eq
  subst y
  exact loc_matches (some_literal F sat h) j a valid

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

open PEqualNP.Outside.L_meta_61134

variable {v m : Nat} {len : Fin m → Nat}

theorem solves_requires_sat {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    {W : Finset (Triple v len)} (ok : Solves U F X Y W) : Satisfies U F X Y :=
  (recover_fills ok).1

theorem solves_iff_selected {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) (W : Finset (Triple v len)) :
    Solves U F X Y W ↔ W = selected F sat := by
  constructor
  · intro ok
    obtain ⟨_, pins, p, places, fills⟩ := recover_fills ok
    have eq : p = canonical F sat := by
      funext h
      let l (j : Fin (len h)) := literal F h j (Y (F h j).1)
      obtain ⟨j, hit⟩ := sat.2 h
      have someTrue : ∃ j, l j = true := ⟨j, by simp only [l, literal, decide_eq_true_eq, hit]⟩
      obtain ⟨_, _, same⟩ := Clause.exists_unique (Nat.zero_lt_of_lt j.isLt) l someTrue
      exact (same _ ⟨places.1 h, places.2 h⟩).trans
        (same _ ⟨(canonical_placement F sat).1 h, (canonical_placement F sat).2 h⟩).symm
    subst p
    have sub : selected F sat ⊆ W := by
      intro t ht
      change t ∈ witness F X Y (canonical F sat) at ht
      rcases mem_witness.mp ht with ⟨s,rfl⟩ | ⟨i,rfl⟩ | ⟨h,j,rfl⟩
      · exact cycles_present ok s
      · exact pins i
      · exact fills h j
    exact (Finset.eq_of_subset_of_card_le sub (by
      rw [cover_card ok.2.1, cover_card (selected_solves F sat).2.1])).symm
  · rintro rfl
    exact selected_solves F sat

noncomputable def solutions (U : Finset (Fin v)) (F : Formula v m len) (X Y : Fin v → Bool) :
    Finset (Finset (Triple v len)) := by
  classical
  exact (Board U F).powerset.filter (Solves U F X Y)

theorem mem_solutions {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    {W : Finset (Triple v len)} : W ∈ solutions U F X Y ↔ Solves U F X Y W := by
  classical
  simp only [solutions, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1,h⟩⟩

theorem count_solutions (U : Finset (Fin v)) (F : Formula v m len) (X Y : Fin v → Bool) :
    letI : Decidable (Satisfies U F X Y) := Classical.propDecidable _
    (solutions U F X Y).card = if Satisfies U F X Y then 1 else 0 := by
  classical
  by_cases sat : Satisfies U F X Y
  · rw [ite_eq_left sat]
    have eq : solutions U F X Y = {selected F sat} := by
      ext W
      rw [mem_solutions, Finset.mem_singleton, solves_iff_selected sat]
    rw [eq, Finset.card_singleton]
  · rw [ite_eq_right sat]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro W h
    exact sat (solves_requires_sat (mem_solutions.mp h))

/-- One fixed board for every pin assignment, with occurrence-sized parts and exactly one
covering set per satisfying extension. List witnesses all have the same cardinality. -/
theorem sparse_encoding (U : Finset (Fin v)) (F : Formula v m len) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Fintype.card (Left v len) + Fintype.card (Middle v len) + Fintype.card (Right v len) =
      7*v + 6*occurrences len + m ∧
    (Board U F).card ≤ 6 * slots v len ∧
    (∀ X Y, (solutions U F X Y).card = if Satisfies U F X Y then 1 else 0) ∧
    ∀ X Y W, Solves U F X Y W → W.card = budget v len := by
  classical
  exact ⟨card_parts, board_card U F, count_solutions U F, fun _ _ _ h => cover_card h.2.1⟩

end PEqualNP.SparseTriples

-- The scheduling and gate composition proofs adapt ovolee37's L-clb-068 from pull request 38901.
-- This reusable extraction is from the accepted L-meta-61135 (PR 66397).
-- The original sources use the project's Apache-2.0 license.

namespace PEqualNP.Outside.L_meta_61135.Compiler

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

abbrev Sig (v : Nat) := (Fin v → Bool) → Bool

def input {v : Nat} (X : Fin v → Bool) : List Bool := List.ofFn X ++ [false, true]

def Scheduled (v k : Nat) (S : Set (Sig v)) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ ReadsBack (v+2) ⟨gs,0⟩ ∧ FanInTwo ⟨gs,0⟩ ∧
    ∀ f ∈ S, ∃ i : Nat, i < v+2+k ∧
      ∀ X, ((Circuit.mk gs 0).wires (input X)).getD i false = f X

private theorem wireLength (C : Circuit) (w : List Bool) :
    (C.wires w).length = w.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    w).length = w.length + gs.length
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem restrict {v k : Nat} {S T : Set (Sig v)} (h : Scheduled v k S)
    (sub : T ⊆ S) : Scheduled v k T := by
  obtain ⟨gs, hg, hr, hf, hw⟩ := h
  exact ⟨gs, hg, hr, hf, fun a ha => hw a (sub ha)⟩

private theorem realizeDeps {v k : Nat} {S : Set (Sig v)} {gs : List Gate}
    (hw : ∀ a ∈ S, ∃ i : Nat, i < v+2+k ∧
      ∀ X, ((Circuit.mk gs 0).wires (input X)).getD i false = a X)
    (deps : List (Sig v)) (hdeps : ∀ a ∈ deps, a ∈ S) :
    ∃ is : List Nat, is.length = deps.length ∧ (∀ i ∈ is, i < v+2+k) ∧
      ∀ X : Fin v → Bool,
        is.map (fun i => ((Circuit.mk gs 0).wires (input X)).getD i false) =
          deps.map (fun a => a X) := by
  induction deps with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a deps ih =>
    obtain ⟨i, hi, hval⟩ := hw a (hdeps a List.mem_cons_self)
    obtain ⟨is, hlen, hbound, hvals⟩ := ih (fun b hb => hdeps b (List.mem_cons_of_mem a hb))
    refine ⟨i :: is, by simp [hlen], ?_, fun X => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hbound j hj
    · simp only [List.map_cons, hval X, hvals X]

private theorem push {v k : Nat} {S : Set (Sig v)}
    (h : Scheduled v k S) (op : GateOp) (deps : List (Sig v)) (out : Sig v)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ S)
    (hval : ∀ X, out X = op.eval (deps.map fun a => a X)) :
    Scheduled v (k + 1) (insert out S) := by
  obtain ⟨gs, hgs, hr, hf, hw⟩ := h
  obtain ⟨is, his, hbound, hvalues⟩ := realizeDeps hw deps hdeps
  let g : Gate := ⟨op, is⟩
  have hlength (X : Fin v → Bool) :
      ((Circuit.mk gs 0).wires (input X)).length = v+2+k := by
    rw [wireLength]
    simp [input, hgs]
  have hsnoc (X : Fin v → Bool) :
      (Circuit.mk (gs ++ [g]) 0).wires (input X) =
        (Circuit.mk gs 0).wires (input X) ++ [out X] := by
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Circuit.mk gs 0).wires (input X) ++
      [op.eval (is.map fun i => ((Circuit.mk gs 0).wires (input X)).getD i false)] =
        (Circuit.mk gs 0).wires (input X) ++ [out X]
    rw [hvalues X, hval X]
  refine ⟨gs ++ [g], by simp [hgs], ?_, ?_, ?_⟩
  · intro j hj i hi
    change j < (gs ++ [g]).length at hj
    change i ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs at hi
    by_cases earlier : j < gs.length
    · rw [List.getD_append _ _ _ _ earlier] at hi
      exact hr j earlier i hi
    · have heq : j = gs.length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hi' : i ∈ is := by simpa [g] using hi
      simpa [hgs] using hbound i hi'
  · intro g' hg'
    change g' ∈ gs ++ [g] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hf g' hg'
    · have heq : g' = g := List.mem_singleton.mp hg'
      subst g'
      refine ⟨hop, ?_⟩
      change is.length ≤ 2
      simpa only [his] using hlen
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨v+2+k, by omega, fun X => ?_⟩
      rw [hsnoc X, List.getD_append_right _ _ _ _ (by simp [hlength X])]
      simp [hlength X]
    · obtain ⟨i, hi, hval'⟩ := hw a ha
      refine ⟨i, by omega, fun X => ?_⟩
      rw [hsnoc X, List.getD_append _ _ _ _ (by simpa [hlength X] using hi), hval' X]

def Build {v : Nat} (A B : Set (Sig v)) (cost : Nat) : Prop :=
  True ∧ (∀ {k S}, Scheduled v k S → A ⊆ S → ∃ c ≤ cost, Scheduled v (k+c) (S ∪ B))

theorem Build.run {v : Nat} {A B : Set (Sig v)} {b k S} (H : Build A B b)
    (HS : Scheduled v k S) (hA : A ⊆ S) : ∃ c ≤ b, Scheduled v (k+c) (S ∪ B) :=
  H.2 HS hA

theorem idle {v : Nat} {A B : Set (Sig v)} (h : B ⊆ A) : Build A B 0 := by
  refine ⟨trivial, ?_⟩
  intro k S HS hA
  refine ⟨0, Nat.le_refl _, ?_⟩
  simpa [Set.union_eq_left.mpr (h.trans hA)] using HS

theorem relax {v : Nat} {A B C D : Set (Sig v)} {b d : Nat}
    (H : Build A B b) (hA : A ⊆ C) (hB : D ⊆ B) (h : b ≤ d) : Build C D d := by
  refine ⟨trivial, ?_⟩
  intro k S HS hC
  obtain ⟨c, hc, HS'⟩ := H.run HS (hA.trans hC)
  exact ⟨c, hc.trans h, restrict HS' (Set.union_subset_union le_rfl hB)⟩

theorem seq {v : Nat} {A B C : Set (Sig v)} {b c : Nat}
    (H : Build A B b) (J : Build (A ∪ B) C c) : Build A (B ∪ C) (b+c) := by
  refine ⟨trivial, ?_⟩
  intro k S HS hA
  obtain ⟨d, hd, K⟩ := H.run HS hA
  obtain ⟨e, he, K'⟩ := J.run K (Set.union_subset_union hA le_rfl)
  exact ⟨d+e, Nat.add_le_add hd he, by simpa [Nat.add_assoc, Set.union_assoc] using K'⟩

private theorem one {v : Nat} {A : Set (Sig v)} (op : GateOp) (deps : List (Sig v))
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : deps.length ≤ 2)
    (hd : ∀ g ∈ deps, g ∈ A) (f : Sig v)
    (hv : ∀ X, f X = op.eval (deps.map fun g => g X)) : Build A {f} 1 := by
  refine ⟨trivial, ?_⟩
  intro k S HS hA
  refine ⟨1, le_rfl, ?_⟩
  have h := push HS op deps f hop hlen (fun g hg => hA (hd g hg)) hv
  rw [Set.insert_eq] at h
  exact restrict h (fun g hg => hg.elim Or.inr Or.inl)

def ban {v : Nat} (f g : Sig v) : Sig v := fun X => f X && g X

def bor {v : Nat} (f g : Sig v) : Sig v := fun X => f X || g X

def bnt {v : Nat} (f : Sig v) : Sig v := fun X => !f X

theorem andG {v : Nat} {A : Set (Sig v)} {f g : Sig v} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {ban f g} 1 :=
  one .and [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (ban f g)
    (by simp [GateOp.eval, ban])

theorem orG {v : Nat} {A : Set (Sig v)} {f g : Sig v} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {bor f g} 1 :=
  one .or [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (bor f g)
    (by simp [GateOp.eval, bor])

theorem notG {v : Nat} {A : Set (Sig v)} {f : Sig v} (hf : f ∈ A) :
    Build A {bnt f} 1 :=
  one .not [f] (by simp) (by simp) (by simpa using hf) (bnt f) (by simp [GateOp.eval, bnt])

private theorem listSets {v : Nat} {ι : Type*} {A : Set (Sig v)} (xs : List ι)
    (F : ι → Set (Sig v)) (c : Nat) (H : ∀ a ∈ xs, Build A (F a) c) :
    Build A {f | ∃ a ∈ xs, f ∈ F a} (xs.length * c) := by
  induction xs with
  | nil =>
    exact relax (idle (A := A) (B := ∅) (by simp)) le_rfl (by simp) (by simp)
  | cons a xs ih =>
    have h1 := H a List.mem_cons_self
    have h2 := ih (fun b hb => H b (List.mem_cons_of_mem a hb))
    have h2' := relax h2 (C := A ∪ F a) Set.subset_union_left le_rfl le_rfl
    refine relax (seq h1 h2') le_rfl ?_ ?_
    · rintro f ⟨b, hb, hf⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl hf
      · exact Or.inr ⟨b, hb, hf⟩
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]

theorem finSets {v k : Nat} {A : Set (Sig v)} (F : Fin k → Set (Sig v)) (c : Nat)
    (H : ∀ i, Build A (F i) c) : Build A (⋃ i, F i) (k * c) := by
  have h := listSets (List.finRange k) F c (fun i _ => H i)
  rw [List.length_finRange] at h
  refine relax h le_rfl ?_ le_rfl
  intro f hf
  obtain ⟨i, hfi⟩ := Set.mem_iUnion.mp hf
  exact ⟨i, List.mem_finRange i, hfi⟩

theorem finG {v k : Nat} {A : Set (Sig v)} (F : Fin k → Sig v) (c : Nat)
    (H : ∀ i, Build A {F i} c) : Build A (Set.range F) (k * c) := by
  refine relax (finSets (fun i => {F i}) c H) le_rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact Set.mem_iUnion.mpr ⟨i, rfl⟩

end PEqualNP.Outside.L_meta_61135.Compiler

namespace PEqualNP.Outside.L_meta_61135

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

def Admissible (v g : Nat) (C : Circuit) : Prop :=
  FanInTwo C ∧ ReadsBack (v+2) C ∧ C.output < v+2+C.size ∧ C.size ≤ g

def BitCircuit {v : Nat} (f : (Fin v → Bool) → Fin v → Bool) (g : Nat) : Prop :=
  ∃ C, Admissible v g C ∧ ∃ tap : Fin v → Fin (v+2+C.size),
    ∀ X i, (C.wires (Compiler.input X)).getD (tap i).val false = f X i

end PEqualNP.Outside.L_meta_61135

namespace PEqualNP.Outside.L_meta_61135.Inputs

open PEqualNP.CircuitLowerBounds
open Compiler

def raw {v : Nat} (i : Fin v) : Sig v := fun X => X i

def assigned {v : Nat} (f : (Fin v → Bool) → Fin v → Bool) (i : Fin v) : Sig v :=
  fun X => f X i

def constSignal {v : Nat} (b : Bool) : Sig v := fun _ => b

def basis {v : Nat} (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  Set.range raw ∪ (Set.range (assigned f) ∪ Set.range constSignal)

theorem wire_prefix (C : Circuit) (w : List Bool) {i : Nat} (hi : i < w.length) :
    (C.wires w).getD i false = w.getD i false := by
  rcases C with ⟨gs, out⟩
  unfold Circuit.wires
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    · exact List.getD_append _ _ _ _ hi
    · simp only [List.length_append, List.length_singleton]
      omega

theorem seed_basis_wires {v : Nat} {f : (Fin v → Bool) → Fin v → Bool} {C : Circuit}
    (tap : Fin v → Fin (v+2+C.size))
    (he : ∀ X i, (C.wires (Compiler.input X)).getD (tap i).val false = f X i) :
    ∀ signal ∈ basis f, ∃ i : Nat, i < v+2+C.size ∧
      ∀ X, (C.wires (Compiler.input X)).getD i false = signal X := by
  intro s hs
  rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨b, rfl⟩
  · refine ⟨i.val, by have := i.isLt; omega, fun X => ?_⟩
    have before : i.val < (Compiler.input X).length := by
      simp only [Compiler.input, List.length_append, List.length_ofFn]
      have := i.isLt
      omega
    rw [wire_prefix _ _ before]
    change (List.ofFn X ++ [false, true]).getD i.val false = X i
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
      List.getElem_ofFn]
  · exact ⟨(tap i).val, (tap i).isLt, fun X => he X i⟩
  · have bit_lt : b.toNat < 2 := by cases b <;> decide
    refine ⟨v+b.toNat, by omega, fun X => ?_⟩
    have before : v+b.toNat < (Compiler.input X).length := by
      simpa [Compiler.input] using Nat.add_lt_add_left bit_lt v
    rw [wire_prefix _ _ before]
    change (List.ofFn X ++ [false, true]).getD (v+b.toNat) false = b
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
    cases b <;> rfl

theorem seed {v g : Nat} {f : (Fin v → Bool) → Fin v → Bool} {C : Circuit}
    (ok : Admissible v g C) (tap : Fin v → Fin (v+2+C.size))
    (he : ∀ X i, (C.wires (Compiler.input X)).getD (tap i).val false = f X i) :
    Compiler.Scheduled v C.size (basis f) := by
  refine ⟨C.gates, rfl, ok.2.1, ok.1, ?_⟩
  exact seed_basis_wires tap he

end PEqualNP.Outside.L_meta_61135.Inputs

namespace PEqualNP.Outside.L_meta_61135.Scan

open PEqualNP.Outside.L_meta_61135.Compiler

def prefixSignal {v k : Nat} (L : Fin k → Sig v) : Nat → Sig v
  | 0 => fun _ => false
  | n + 1 => if h : n < k then bor (prefixSignal L n) (L ⟨n,h⟩) else prefixSignal L n

theorem prefix_true {v k : Nat} (L : Fin k → Sig v) (n : Nat) (x : Fin v → Bool) :
    prefixSignal L n x = true ↔ ∃ i : Fin k, i.val < n ∧ L i x = true := by
  induction n with
  | zero => simp [prefixSignal]
  | succ n ih =>
      by_cases hn : n < k
      · rw [prefixSignal, dite_eq_left hn]
        change (prefixSignal L n x || L ⟨n,hn⟩ x) = true ↔ _
        rw [Bool.or_eq_true, ih]
        constructor
        · rintro (⟨i,hi,hit⟩ | hit)
          · exact ⟨i, by omega, hit⟩
          · exact ⟨⟨n,hn⟩, Nat.lt_succ_self _, hit⟩
        · rintro ⟨i,hi,hit⟩
          by_cases before : i.val < n
          · exact Or.inl ⟨i,before,hit⟩
          · have same : i = (⟨n,hn⟩ : Fin k) := by
              apply Fin.ext
              change i.val = n
              omega
            exact Or.inr (same ▸ hit)
      · rw [prefixSignal, dite_eq_right hn, ih]
        constructor
        · rintro ⟨i,hi,hit⟩
          exact ⟨i, by omega, hit⟩
        · rintro ⟨i,_,hit⟩
          exact ⟨i, by have := i.isLt; omega, hit⟩

private def through {v k : Nat} (L : Fin k → Sig v) (n : Nat) : Set (Sig v) :=
  {f | ∃ j : Nat, j ≤ n ∧ f = prefixSignal L j}

private theorem build_through {v k : Nat} (L : Fin k → Sig v) {A : Set (Sig v)}
    (hf : ∀ i, L i ∈ A) (hfalse : (fun _ => false) ∈ A) :
    ∀ n ≤ k, Build A (through L n) n := by
  intro n
  induction n with
  | zero =>
      intro _
      apply idle
      rintro _ ⟨j,hj,rfl⟩
      have jzero : j = 0 := by omega
      simpa [jzero, prefixSignal] using hfalse
  | succ n ih =>
      intro hn
      have hit : n < k := by omega
      have prior : Build A (through L n) n := ih (by omega)
      have inStock : prefixSignal L n ∈ A ∪ through L n := Or.inr ⟨n,le_rfl,rfl⟩
      have nextGate := orG (A := A ∪ through L n) inStock (Or.inl (hf ⟨n,hit⟩))
      have nextEq : prefixSignal L (n+1) = bor (prefixSignal L n) (L ⟨n,hit⟩) := by
        rw [prefixSignal, dite_eq_left hit]
      rw [← nextEq] at nextGate
      refine relax (seq prior nextGate) le_rfl ?_ le_rfl
      rintro _ ⟨j,hj,rfl⟩
      by_cases earlier : j ≤ n
      · exact Or.inl ⟨j,earlier,rfl⟩
      · have last : j = n+1 := by omega
        exact Or.inr (congrArg (prefixSignal L) last)

theorem plan {v k : Nat} (L : Fin k → Sig v) {A : Set (Sig v)}
    (hf : ∀ i, L i ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A ({f | ∃ i : Fin k, f = prefixSignal L i.val} ∪
      {f | ∃ i : Fin k, f = bnt (prefixSignal L i.val)}) (2*k) := by
  have positives := build_through L hf hfalse (k-1) (by omega)
  let neg (i : Fin k) : Sig v := bnt (prefixSignal L i.val)
  have negatives : Build (A ∪ through L (k-1)) (Set.range neg) (k*1) := by
    apply finG neg 1
    intro i
    exact notG (Or.inr ⟨i.val, by have := i.isLt; omega, rfl⟩)
  refine relax (seq positives negatives) le_rfl ?_ (by omega)
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact Or.inl ⟨i.val, by have := i.isLt; omega, rfl⟩
  · exact Or.inr ⟨i,rfl⟩

end PEqualNP.Outside.L_meta_61135.Scan

namespace PEqualNP.SparseTriples

open PEqualNP.Outside.L_meta_61135.Compiler

private theorem listSets_varCost {v : Nat} {ι : Type*} {A : Set (Sig v)}
    (xs : List ι) (B : ι → Set (Sig v)) (cost : ι → Nat)
    (plan : ∀ i ∈ xs, Build A (B i) (cost i)) :
    Build A {f | ∃ i ∈ xs, f ∈ B i} (xs.map cost).sum := by
  induction xs with
  | nil =>
    exact idle (by simp)
  | cons i xs ih =>
    have first := plan i List.mem_cons_self
    have rest := ih (fun j hj => plan j (List.mem_cons_of_mem i hj))
    have after := relax rest (C := A ∪ B i) Set.subset_union_left le_rfl le_rfl
    refine relax (seq first after) le_rfl ?_ (by simp)
    rintro f ⟨j, hj, hf⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inl hf
    · exact Or.inr ⟨j, hj, hf⟩

theorem finSets_varCost {v k : Nat} {A : Set (Sig v)}
    (B : Fin k → Set (Sig v)) (cost : Fin k → Nat)
    (plan : ∀ i, Build A (B i) (cost i)) :
    Build A (⋃ i, B i) (∑ i, cost i) := by
  have h := listSets_varCost (List.finRange k) B cost (fun i _ => plan i)
  rw [← Fin.sum_univ_def] at h
  refine relax h le_rfl ?_ le_rfl
  intro f hf
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
  exact ⟨i, List.mem_finRange i, hi⟩

theorem image_flags {v : Nat} {α : Type*} [Fintype α] {A : Set (Sig v)}
    (F : α → Sig v) (cost : Nat) (plan : ∀ a, Build A {F a} cost) :
    Build A (Set.range F) (Fintype.card α * cost) := by
  classical
  let e := (Fintype.equivFin α).symm
  refine relax (finG (F ∘ e) cost (fun i => plan (e i))) le_rfl ?_ le_rfl
  rintro _ ⟨a, rfl⟩
  obtain ⟨i, hi⟩ := e.surjective a
  exact ⟨i, congrArg F hi⟩

open PEqualNP.Outside.L_meta_61135.Scan

def sparsePrefixes {v k : Nat} (L : Fin k → Sig v) : Set (Sig v) :=
  {f | ∃ i : Fin k, f = prefixSignal L i.val} ∪
    {f | ∃ i : Fin k, f = bnt (prefixSignal L i.val)}

theorem sparseScans {v m : Nat} (k : Fin m → Nat) (L : ∀ h, Fin (k h) → Sig v)
    {A : Set (Sig v)} (hL : ∀ h i, L h i ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A (⋃ h, sparsePrefixes (L h)) (2 * ∑ h, k h) := by
  rw [Finset.mul_sum]
  exact finSets_varCost (fun h => sparsePrefixes (L h)) (fun h => 2 * k h)
    (fun h => plan (L h) (hL h) hfalse)

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible BitCircuit)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs
open PEqualNP.Outside.L_meta_61135.Scan

variable {v m : Nat} {len : Fin m → Nat}

noncomputable def WireList (C : Circuit) (tap : Triple v len → Fin (v+2+C.size))
    (X : Fin v → Bool) : Finset (Triple v len) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun t => (C.wires (input X)).getD (tap t).val false = true)

theorem mem_wireList {C : Circuit} {tap : Triple v len → Fin (v+2+C.size)}
    {X : Fin v → Bool} {t : Triple v len} :
    t ∈ WireList C tap X ↔ (C.wires (input X)).getD (tap t).val false = true := by
  unfold WireList
  simp only [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_univ, true_and]

def ListCircuit (U : Finset (Fin v)) (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (g : Nat) : Prop :=
  ∃ C, Admissible v g C ∧ ∃ tap : Triple v len → Fin (v+2+C.size),
    ∀ X, Solves U F X (f X) (WireList C tap X)

theorem lists_to_bits {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat}
    (h : ListCircuit U F f g) : BitCircuit f g := by
  obtain ⟨C, ok, tap, hsolves⟩ := h
  refine ⟨C, ok, fun i => tap (cycleTrip F (.inl i) true), fun X i => ?_⟩
  exact Bool.eq_iff_iff.mpr (mem_wireList.symm.trans ((hsolves X).2.2 i).symm)

private def sign (s : Sig v) (b : Bool) : Sig v := if b then s else bnt s

private theorem sign_true (s : Sig v) (b : Bool) (X : Fin v → Bool) :
    sign s b X = true ↔ b = s X := by
  cases b <;> cases hs : s X <;> simp [sign, bnt, hs]

private def signs (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  Set.range (fun i => bnt (raw i)) ∪ Set.range (fun i => bnt (assigned f i))

private def signedBasis (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  basis f ∪ signs f

private theorem signs_plan (f : (Fin v → Bool) → Fin v → Bool) :
    Build (basis f) (signs f) (2*v) := by
  have a := finG (fun i : Fin v => bnt (raw i)) 1
    (fun i => notG (A := basis f) (Or.inl ⟨i,rfl⟩))
  have b := finG (fun i : Fin v => bnt (assigned f i)) 1
    (fun i => notG (A := basis f ∪ Set.range (fun i => bnt (raw i)))
      (Or.inl (Or.inr (Or.inl ⟨i,rfl⟩))))
  exact relax (seq a b) le_rfl le_rfl (by omega)

private theorem raw_sign (f : (Fin v → Bool) → Fin v → Bool) (i : Fin v) (b : Bool) :
    sign (raw i) b ∈ signedBasis f := by
  cases b
  · exact Or.inr (Or.inl ⟨i,rfl⟩)
  · exact Or.inl (Or.inl ⟨i,rfl⟩)

private theorem assigned_sign (f : (Fin v → Bool) → Fin v → Bool) (i : Fin v) (b : Bool) :
    sign (assigned f i) b ∈ signedBasis f := by
  cases b
  · exact Or.inr (Or.inr ⟨i,rfl⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨i,rfl⟩))

private def litSignal (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool)
    (h : Fin m) (j : Fin (len h)) : Sig v := sign (assigned f (F h j).1) (F h j).2

private theorem lit_true (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool)
    (h : Fin m) (j : Fin (len h)) (X : Fin v → Bool) :
    litSignal F f h j X = true ↔ literal F h j (f X (F h j).1) = true := by
  rw [litSignal, sign_true]
  simp [assigned, literal, eq_comm]

private def scans (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  ⋃ h, sparsePrefixes (litSignal F f h)

private def stock (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  signedBasis f ∪ scans F f

private theorem scans_plan (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool) :
    Build (signedBasis f) (scans F f) (2 * occurrences len) :=
  sparseScans len (litSignal F f) (fun h j => assigned_sign f (F h j).1 (F h j).2)
    (Or.inl (Or.inr (Or.inr ⟨false,rfl⟩)))

private def pinSignal (f : (Fin v → Bool) → Fin v → Bool)
    (a : Fin v × Bool × Bool) : Sig v :=
  ban (sign (raw a.1) a.2.1) (sign (assigned f a.1) a.2.2)

private def clauseSignal (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool)
    (a : Occurrence len × Bool × Bool) : Sig v :=
  let h := a.1.1
  let j := a.1.2
  let p := prefixSignal (litSignal F f h) j.val
  ban (sign (assigned f (F h j).1) a.2.1) (sign p a.2.2)

private noncomputable def flag {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (t : Triple v len) (X : Fin v → Bool) : Bool :=
  @decide (t ∈ selected F (hs X)) (Classical.propDecidable _)

private theorem flag_true {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (t : Triple v len) (X : Fin v → Bool) :
    flag F hs t X = true ↔ t ∈ selected F (hs X) := by
  unfold flag
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private def flags {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X)) : Set (Sig v) :=
  {s | ∃ t ∈ Board U F, s = flag F hs t}

private theorem cycle_flag {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (s : Slot v len) (y : Bool) :
    flag F hs (cycleTrip F s y) = sign (assigned f (owner F s)) y := by
  funext X
  apply Bool.eq_iff_iff.mpr
  simp only [flag_true, selected_cycle_mem F (hs X), sign_true, assigned]

private theorem pin_flag {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (i : Fin v) (z y : Bool) :
    flag F hs (pinTrip i z y) = pinSignal f (i,z,y) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [flag_true, selected_pin_mem F (hs X)]
  simp only [pinSignal, ban, Bool.and_eq_true, sign_true, raw, assigned]

private theorem clause_flag {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (h : Fin m) (j a : Fin (len h)) (y : Bool)
    (valid : PEqualNP.Outside.L_meta_61134.Clause.Allowed (fun _ => literal F h j y) j a.val) :
    flag F hs (clauseTrip h j a y) = clauseSignal F f (⟨h,j⟩,y,decide (0 < j.val ∧ a.val = j.val)) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [flag_true, selected_clause_mem F (hs X) h j a y valid]
  have pref : prefixSignal (litSignal F f h) j.val X = true ↔
      ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (f X (F h k).1) = true := by
    simp only [prefix_true, lit_true]
  have prefNeg : bnt (prefixSignal (litSignal F f h) j.val) X = true ↔
      ¬ ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (f X (F h k).1) = true := by
    change (!(prefixSignal (litSignal F f h) j.val X)) = true ↔ _
    rw [Bool.not_eq_true']
    constructor
    · intro falseValue hit
      have trueValue := pref.mpr hit
      rw [falseValue] at trueValue
      contradiction
    · intro miss
      cases value : prefixSignal (litSignal F f h) j.val X with
      | false => rfl
      | true => exact (miss (pref.mp value)).elim
  have assignedBit : sign (assigned f (F h j).1) y X = true ↔ y = f X (F h j).1 :=
    sign_true (assigned f (F h j).1) y X
  have earlier : sign (prefixSignal (litSignal F f h) j.val) true X = true ↔
      ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (f X (F h k).1) = true := pref
  have noEarlier : sign (prefixSignal (litSignal F f h) j.val) false X = true ↔
      ¬ ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (f X (F h k).1) = true := prefNeg
  by_cases stay : 0 < j.val ∧ a.val = j.val
  · have guard : decide (0 < j.val ∧ a.val = j.val) = true := by simp [stay]
    simp only [ite_eq_left stay, clauseSignal, ban, Bool.and_eq_true, assignedBit, guard, earlier]
  · have guard : decide (0 < j.val ∧ a.val = j.val) = false := by simp [stay]
    simp only [ite_eq_right stay, clauseSignal, ban, Bool.and_eq_true, assignedBit, guard, noEarlier]

private theorem candidate_plan (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) :
    Build (stock F f)
      (stock F f ∪ (Set.range (pinSignal f) ∪ Set.range (clauseSignal F f))) (4 * slots v len) := by
  classical
  let A := stock F f
  have pins : Build A (Set.range (pinSignal f)) (4*v) := by
    refine relax (image_flags (A := A) (pinSignal f) 1 (fun ⟨i,z,y⟩ => ?_)) le_rfl le_rfl ?_
    · exact andG (Or.inl (raw_sign f i z)) (Or.inl (assigned_sign f i y))
    · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      omega
  have clauses : Build A (Set.range (clauseSignal F f)) (4*occurrences len) := by
    refine relax (image_flags (A := A) (clauseSignal F f) 1 (fun ⟨⟨h,j⟩,y,b⟩ => ?_)) le_rfl le_rfl ?_
    · apply andG (Or.inl (assigned_sign f (F h j).1 y))
      apply Or.inr
      apply Set.mem_iUnion.mpr
      refine ⟨h,?_⟩
      cases b
      · exact Or.inr ⟨j,rfl⟩
      · exact Or.inl ⟨j,rfl⟩
    · simp only [Fintype.card_prod, Fintype.card_bool, card_occurrences]
      omega
  have filled := seq pins (relax clauses (C := A ∪ Set.range (pinSignal f))
    Set.subset_union_left le_rfl le_rfl)
  have keep : Build A A 0 := idle le_rfl
  refine relax (seq keep (relax filled (C := A ∪ A) Set.subset_union_left le_rfl le_rfl))
    le_rfl le_rfl (by unfold slots; omega)

private theorem flags_plan {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X)) :
    Build (stock F f) (flags F hs) (4 * slots v len) := by
  refine relax (candidate_plan F f) le_rfl ?_ le_rfl
  rintro _ ⟨t,ht,rfl⟩
  rcases mem_board.mp ht with ⟨s,y,rfl⟩ | ⟨i,z,y,_,rfl⟩ | ⟨h,j,a,y,valid,rfl⟩
  · rw [cycle_flag]
    exact Or.inl (Or.inl (assigned_sign f (owner F s) y))
  · rw [pin_flag]
    exact Or.inr (Or.inl ⟨(i,z,y),rfl⟩)
  · rw [clause_flag F hs h j a y valid]
    exact Or.inr (Or.inr ⟨_,rfl⟩)

private theorem transfer_plan {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X)) :
    Build (basis f) (flags F hs) (6 * slots v len) := by
  have prebuilt := seq (signs_plan f) (scans_plan F f)
  have last := relax (flags_plan F hs)
    (show stock F f ⊆ basis f ∪ (signs f ∪ scans F f) by
      rw [stock, signedBasis, Set.union_assoc]) le_rfl le_rfl
  exact relax (seq prebuilt last) le_rfl Set.subset_union_right (by unfold slots; omega)

theorem bits_to_lists {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat}
    (hs : ∀ X, Satisfies U F X (f X)) (h : BitCircuit f g) :
    ListCircuit U F f (g+6*slots v len) := by
  classical
  obtain ⟨C,ok,tap,he⟩ := h
  have seeded := seed ok tap he
  obtain ⟨cost,hcost,gs,hgs,back,fan,signals⟩ := (transfer_plan F hs).run seeded le_rfl
  let C' : Circuit := ⟨gs,0⟩
  have hsize : C'.size = C.size + cost := hgs
  have ad : Admissible v (g+6*slots v len) C' := by
    have hg := ok.2.2.2
    refine ⟨fan,back,?_,?_⟩
    · change 0 < v+2+C'.size
      omega
    · omega
  have representative (t : Triple v len) : ∃ w : Fin (v+2+C'.size),
      ∀ X, (C'.wires (input X)).getD w.val false = flag F hs t X := by
    by_cases ht : t ∈ Board U F
    · obtain ⟨i,hi,correct⟩ := signals (flag F hs t) (Or.inr ⟨t,ht,rfl⟩)
      exact ⟨⟨i,by omega⟩,correct⟩
    · have constant : constSignal (v:=v) false ∈ basis f := Or.inr (Or.inr ⟨false,rfl⟩)
      obtain ⟨i,hi,correct⟩ := signals _ (Or.inl constant)
      refine ⟨⟨i,by omega⟩,fun X => (correct X).trans ?_⟩
      change false = flag F hs t X
      cases hval : flag F hs t X
      · rfl
      · exact (ht ((selected_solves F (hs X)).1 ((flag_true F hs t X).mp hval))).elim
  choose wires hw using representative
  refine ⟨C',ad,wires,fun X => ?_⟩
  have eq : WireList C' wires X = selected F (hs X) := by
    ext t
    rw [mem_wireList,hw t X,flag_true]
  rw [eq]
  exact selected_solves F (hs X)

end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples.PrefixExample

/-- The chain has one initial position and `n` successor positions. -/
def variableCount (n : Nat) : Nat := (n + 1) + (n + 1)

def clauses (n : Nat) : Nat := 2 + n * 3

abbrev ClauseIndex (n : Nat) := Fin 2 ⊕ (Fin n × Fin 3)

def raw {n : Nat} (i : Fin (n + 1)) : Fin (variableCount n) :=
  Fin.castAdd (n + 1) i

def aux {n : Nat} (i : Fin (n + 1)) : Fin (variableCount n) :=
  Fin.natAdd (n + 1) i

def pins (n : Nat) : Finset (Fin (variableCount n)) :=
  Finset.univ.image raw

def clauseIndex (n : Nat) : ClauseIndex n ≃ Fin (clauses n) :=
  (Equiv.sumCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finSumFinEquiv

def clauseLength {n : Nat} : ClauseIndex n → Nat
  | .inl _ => 2
  | .inr (_, c) => if c.val = 2 then 3 else 2

def lengths (n : Nat) (h : Fin (clauses n)) : Nat :=
  clauseLength ((clauseIndex n).symm h)

def literal {n : Nat} (c : ClauseIndex n) (j : Fin (clauseLength c)) :
    Fin (variableCount n) × Bool :=
  match c with
  | .inl k =>
      if j.val = 0 then (raw 0, decide (k.val = 1)) else (aux 0, decide (k.val = 0))
  | .inr (i, k) =>
      if k.val = 0 then
        if j.val = 0 then (aux i.castSucc, false) else (aux i.succ, true)
      else if k.val = 1 then
        if j.val = 0 then (raw i.succ, false) else (aux i.succ, true)
      else if j.val = 0 then (aux i.castSucc, true)
      else if j.val = 1 then (raw i.succ, true)
      else (aux i.succ, false)

def formula (n : Nat) : Formula (variableCount n) (clauses n) (lengths n) :=
  fun h => literal ((clauseIndex n).symm h)

private def Holds {n : Nat} (Y : Fin (variableCount n) → Bool) (c : ClauseIndex n) : Prop :=
  ∃ j : Fin (clauseLength c), Y (literal c j).1 = (literal c j).2

private theorem base_clauses {n : Nat} (Y : Fin (variableCount n) → Bool) :
    (∀ c : Fin 2, Holds Y (.inl c)) ↔ Y (aux 0) = Y (raw 0) := by
  cases ha : Y (aux 0) <;> cases hx : Y (raw 0) <;>
    simp [Holds, literal, clauseLength, Fin.forall_fin_succ, Fin.exists_fin_succ, ha, hx]

private theorem step_clauses {n : Nat} (Y : Fin (variableCount n) → Bool) (i : Fin n) :
    (∀ c : Fin 3, Holds Y (.inr (i, c))) ↔
      Y (aux i.succ) = (Y (aux i.castSucc) || Y (raw i.succ)) := by
  have all_three (P : Fin 3 → Prop) :
      (∀ c, P c) ↔ P 0 ∧ P 1 ∧ P 2 := by
    refine ⟨fun h => ⟨h 0, h 1, h 2⟩, ?_⟩
    rintro ⟨first, second, last⟩ c
    fin_cases c
    · exact first
    · exact second
    · exact last
  have first : Holds Y (.inr (i, 0)) ↔
      Y (aux i.castSucc) = false ∨ Y (aux i.succ) = true := by
    simp [Holds, literal, clauseLength, Fin.exists_fin_succ]
  have second : Holds Y (.inr (i, 1)) ↔
      Y (raw i.succ) = false ∨ Y (aux i.succ) = true := by
    simp [Holds, literal, clauseLength, Fin.exists_fin_succ]
  have last : Holds Y (.inr (i, 2)) ↔
      Y (aux i.castSucc) = true ∨ Y (raw i.succ) = true ∨ Y (aux i.succ) = false := by
    simp [Holds, literal, clauseLength, Fin.exists_fin_succ]
  rw [all_three, first, second, last]
  cases hp : Y (aux i.castSucc) <;> cases hx : Y (raw i.succ) <;>
    cases ha : Y (aux i.succ) <;> simp

theorem satisfies_iff {n : Nat} (X Y : Fin (variableCount n) → Bool) :
    Satisfies (pins n) (formula n) X Y ↔
      (∀ i : Fin (n + 1), Y (raw i) = X (raw i)) ∧
      Y (aux 0) = Y (raw 0) ∧
      ∀ i : Fin n, Y (aux i.succ) = (Y (aux i.castSucc) || Y (raw i.succ)) := by
  constructor
  · intro h
    have allClauses (c : ClauseIndex n) : Holds Y c := by
      have hc := h.2 (clauseIndex n c)
      change Holds Y ((clauseIndex n).symm (clauseIndex n c)) at hc
      simpa only [Equiv.symm_apply_apply] using hc
    refine ⟨?_, (base_clauses Y).mp (fun c => allClauses (.inl c)), ?_⟩
    · intro i
      exact h.1 (raw i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · intro i
      exact (step_clauses Y i).mp (fun c => allClauses (.inr (i, c)))
  · rintro ⟨hp, hb, hs⟩
    constructor
    · intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact hp i
    · intro h
      change Holds Y ((clauseIndex n).symm h)
      rcases (clauseIndex n).symm h with c | ⟨i,c⟩
      · exact (base_clauses Y).mpr hb c
      · exact (step_clauses Y i).mpr (hs i) c

/-- The input modulo operation only matters outside the chain. -/
def prefixValue {n : Nat} (X : Fin (variableCount n) → Bool) : Nat → Bool
  | 0 => X (raw 0)
  | k + 1 => prefixValue X k || X (raw (Fin.ofNat (n + 1) (k + 1)))

def selector {n : Nat} (X : Fin (variableCount n) → Bool) : Fin (variableCount n) → Bool :=
  Fin.addCases (fun i => X (raw i)) (fun i => prefixValue X i.val)

theorem selector_raw {n : Nat} (X : Fin (variableCount n) → Bool) (i : Fin (n + 1)) :
    selector X (raw i) = X (raw i) := by
  simp [selector, raw]

theorem selector_aux {n : Nat} (X : Fin (variableCount n) → Bool) (i : Fin (n + 1)) :
    selector X (aux i) = prefixValue X i.val := by
  unfold selector aux
  rw [Fin.addCases_right]

theorem selector_satisfies {n : Nat} (X : Fin (variableCount n) → Bool) :
    Satisfies (pins n) (formula n) X (selector X) := by
  apply (satisfies_iff X (selector X)).mpr
  refine ⟨selector_raw X, ?_, ?_⟩
  · rw [selector_aux, selector_raw]
    rfl
  · intro i
    rw [selector_aux, selector_aux, selector_raw]
    have index : Fin.ofNat (n + 1) (i.val + 1) = i.succ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.succ.isLt
    change (prefixValue X i.val || X (raw (Fin.ofNat (n + 1) (i.val + 1)))) =
      (prefixValue X i.val || X (raw i.succ))
    rw [index]

theorem selector_unique {n : Nat} (X Y : Fin (variableCount n) → Bool)
    (h : Satisfies (pins n) (formula n) X Y) : Y = selector X := by
  obtain ⟨hp, hb, hs⟩ := (satisfies_iff X Y).mp h
  obtain ⟨_, hbase, hstep⟩ := (satisfies_iff X (selector X)).mp (selector_satisfies X)
  have hAux : ∀ i : Fin (n + 1), Y (aux i) = selector X (aux i) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [hb, hbase, hp, selector_raw]
    | succ i ih =>
      rw [hs i, hstep i, ih, hp, selector_raw]
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact (hp i).trans (selector_raw X i).symm
  · exact hAux i

theorem unique_satisfying_assignment {n : Nat} (X : Fin (variableCount n) → Bool) :
    ∃! Y, Satisfies (pins n) (formula n) X Y :=
  ⟨selector X, selector_satisfies X, fun Y h => selector_unique X Y h⟩

theorem lengths_positive {n : Nat} (h : Fin (clauses n)) : 0 < lengths n h := by
  unfold lengths
  rcases (clauseIndex n).symm h with c | ⟨i,c⟩
  · simp [clauseLength]
  · simp only [clauseLength]
    split <;> decide

theorem occurrences_eq (n : Nat) : occurrences (lengths n) = 7 * n + 4 := by
  unfold occurrences lengths
  calc
    (∑ h : Fin (clauses n), clauseLength ((clauseIndex n).symm h)) =
        ∑ c : ClauseIndex n, clauseLength c :=
      (clauseIndex n).symm.sum_comp _
    _ = 7 * n + 4 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [clauseLength, Fin.sum_univ_three, Nat.mul_comm, Nat.add_comm]

theorem list_lengths (n : Nat) :
    2 * (variableCount n * (clauses n + 1)) = 12 * (n + 1)^2 ∧
      2 * (variableCount n + occurrences (lengths n)) = 18 * (n + 1) - 6 := by
  rw [occurrences_eq]
  constructor
  · unfold variableCount clauses
    ring
  · unfold variableCount
    omega

end PEqualNP.SparseTriples.PrefixExample

namespace PEqualNP.SparseTriples.PrefixExample

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.Outside.L_meta_61135
open PEqualNP.Outside.L_meta_61135.Compiler

private def seedSignals (n : Nat) : Set (Sig (variableCount n)) :=
  Inputs.basis (fun X => X)

private theorem raw_mem_seed {n : Nat} (i : Fin (variableCount n)) :
    Inputs.raw i ∈ seedSignals n := Or.inl ⟨i, rfl⟩

private def prefixWire (n k : Nat) : Sig (variableCount n) :=
  fun X => prefixValue X k

private def prefixes (n k : Nat) : Set (Sig (variableCount n)) :=
  {f | ∃ j ≤ k, f = prefixWire n j}

private theorem initial (n : Nat) : Scheduled (variableCount n) 0 (seedSignals n) := by
  let C : Circuit := ⟨[], 0⟩
  let tap (i : Fin (variableCount n)) : Fin (variableCount n + 2 + C.size) :=
    ⟨i.val, by have := i.isLt; omega⟩
  have ok : Admissible (variableCount n) 0 C := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [C, FanInTwo]
    · simp [C, ReadsBack]
    · simp [C, Circuit.size]
    · simp [C, Circuit.size]
  have value (X : Fin (variableCount n) → Bool) (i : Fin (variableCount n)) :
      (C.wires (input X)).getD (tap i).val false = X i := by
    change (List.ofFn X ++ [false, true]).getD i.val false = X i
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
      List.getElem_ofFn]
  simpa [C, Circuit.size, seedSignals] using Inputs.seed (f := fun X => X) ok tap value

/-- The first prefix is already an input. Each successor uses a single OR gate. -/
private theorem prefix_plan (n k : Nat) : Build (seedSignals n) (prefixes n k) k := by
  induction k with
  | zero =>
    apply idle
    rintro f ⟨j, hj, rfl⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact raw_mem_seed (raw 0)
  | succ k ih =>
    let i : Fin (n + 1) := Fin.ofNat (n + 1) (k+1)
    have prev : prefixWire n k ∈ seedSignals n ∪ prefixes n k :=
      Or.inr ⟨k, le_rfl, rfl⟩
    have next : Inputs.raw (raw i) ∈ seedSignals n ∪ prefixes n k :=
      Or.inl (raw_mem_seed (raw i))
    have add : Build (seedSignals n ∪ prefixes n k) {prefixWire n (k+1)} 1 :=
      orG prev next
    refine relax (seq ih add) le_rfl ?_ le_rfl
    rintro f ⟨j, hj, rfl⟩
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr rfl

private theorem out_signal {n : Nat} (i : Fin (variableCount n)) :
    Inputs.assigned (@selector n) i ∈ seedSignals n ∪ prefixes n n := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h : Inputs.assigned (@selector n) (raw j) = Inputs.raw (raw j) :=
      funext fun X => selector_raw X j
    change Inputs.assigned (@selector n) (raw j) ∈ seedSignals n ∪ prefixes n n
    rw [h]
    exact Or.inl (raw_mem_seed (raw j))
  · change Inputs.assigned (@selector n) (aux j) ∈ seedSignals n ∪ prefixes n n
    exact Or.inr ⟨j.val, by have := j.isLt; omega, funext fun X => selector_aux X j⟩

theorem selector_circuit (n : Nat) : BitCircuit (@selector n) n := by
  classical
  obtain ⟨cost, hcost, gates, hsize, hback, hfan, wires⟩ :=
    (prefix_plan n n).run (initial n) le_rfl
  let C : Circuit := ⟨gates, 0⟩
  have size : C.size = cost := by simpa [C, Circuit.size] using hsize
  have taps (i : Fin (variableCount n)) :
      ∃ w : Fin (variableCount n + 2 + C.size), ∀ X,
        (C.wires (input X)).getD w.val false = selector X i := by
    obtain ⟨w, hw, he⟩ := wires _ (out_signal i)
    exact ⟨⟨w, by simpa [size] using hw⟩, he⟩
  choose tap values using taps
  refine ⟨C, ⟨hfan, hback, ?_, size ▸ hcost⟩, tap, ?_⟩
  · change 0 < variableCount n + 2 + C.size
    omega
  · intro X i
    exact values i X

theorem list_circuit_budget (n : Nat) :
    n + 6 * slots (variableCount n) (lengths n) = 55 * (n+1) - 19 := by
  unfold slots variableCount
  rw [occurrences_eq]
  omega

end PEqualNP.SparseTriples.PrefixExample

namespace PEqualNP.SparseTriples

open PEqualNP.Outside.L_meta_61135 (BitCircuit)

def denseLiteral {v m : Nat} {len : Fin m → Nat} (F : Formula v m len)
    (h : Fin m) (i : Fin v) (b : Bool) : Bool :=
  decide (∃ j : Fin (len h), F h j = (i,b))

theorem satisfies_dense_iff {v m : Nat} {len : Fin m → Nat}
    (U : Finset (Fin v)) (F : Formula v m len) (X Y : Fin v → Bool) :
    Satisfies U F X Y ↔
      (∀ i ∈ U, Y i = X i) ∧ ∀ h, ∃ i, denseLiteral F h i (Y i) = true := by
  constructor
  · rintro ⟨pin,clauses⟩
    refine ⟨pin, fun h => ?_⟩
    obtain ⟨j,bit⟩ := clauses h
    exact ⟨(F h j).1, decide_eq_true ⟨j,Prod.ext rfl bit.symm⟩⟩
  · rintro ⟨pin,clauses⟩
    refine ⟨pin, fun h => ?_⟩
    obtain ⟨i,hit⟩ := clauses h
    obtain ⟨j,eq⟩ := of_decide_eq_true hit
    exact ⟨j, by rw [eq]⟩

theorem sparse_reduction {v m : Nat} {len : Fin m → Nat}
    (U : Finset (Fin v)) (F : Formula v m len) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Fintype.card (Left v len) + Fintype.card (Middle v len) + Fintype.card (Right v len) =
      7*v + 6*occurrences len + m ∧
    (Board U F).card ≤ 6 * slots v len ∧
    (∀ X Y, (solutions U F X Y).card = if Satisfies U F X Y then 1 else 0) ∧
    (∀ X Y W, Solves U F X Y W → W.card = budget v len) ∧
    ∀ f : (Fin v → Bool) → Fin v → Bool, (∀ X, Satisfies U F X (f X)) → ∀ g,
      (ListCircuit U F f g → BitCircuit f g) ∧
      (BitCircuit f g → ListCircuit U F f (g + 6*slots v len)) := by
  classical
  refine ⟨card_parts, board_card U F, count_solutions U F, ?_, ?_⟩
  · intro X Y W h
    exact cover_card h.2.1
  · intro f total g
    exact ⟨lists_to_bits, bits_to_lists total⟩

theorem listCircuit_mono {v m : Nat} {len : Fin m → Nat} {U : Finset (Fin v)}
    {F : Formula v m len} {f : (Fin v → Bool) → Fin v → Bool} {g g' : Nat}
    (le : g ≤ g') (fit : ListCircuit U F f g) : ListCircuit U F f g' := by
  obtain ⟨C, ⟨basis, back, out, size⟩, tap, ok⟩ := fit
  exact ⟨C, ⟨basis, back, out, size.trans le⟩, tap, ok⟩

theorem three_cnf_bounds {v m : Nat} {len : Fin m → Nat}
    (U : Finset (Fin v)) (F : Formula v m len) (width : ∀ h, len h ≤ 3) :
    (Board U F).card ≤ 6 * (v + 3*m) ∧
    (∀ X Y W, Solves U F X Y W → W.card ≤ 2 * (v + 3*m)) ∧
    ∀ f : (Fin v → Bool) → Fin v → Bool, (∀ X, Satisfies U F X (f X)) → ∀ g,
      (ListCircuit U F f g → BitCircuit f g) ∧
      (BitCircuit f g → ListCircuit U F f (g + 6 * (v + 3*m))) := by
  have occ : occurrences len ≤ 3*m := by
    unfold occurrences
    calc
      _ ≤ ∑ _ : Fin m, (3 : Nat) := Finset.sum_le_sum fun h _ => width h
      _ = _ := by simp [Nat.mul_comm]
  have leSlots : slots v len ≤ v + 3*m := Nat.add_le_add_left occ _
  refine ⟨(board_card U F).trans (Nat.mul_le_mul_left 6 leSlots), ?_, ?_⟩
  · intro X Y W sol
    rw [cover_card sol.2.1]
    exact Nat.mul_le_mul_left 2 leSlots
  · intro f total g
    exact ⟨lists_to_bits, fun fit =>
      listCircuit_mono (Nat.add_le_add_left (Nat.mul_le_mul_left 6 leSlots) _) (bits_to_lists total fit)⟩

namespace PrefixExample

theorem unique_covering_list {n : Nat} (X : Fin (variableCount n) → Bool) :
    ∃! W : Finset (Triple (variableCount n) (lengths n)),
      W ⊆ Board (pins n) (formula n) ∧ Covers X W := by
  classical
  let sat := selector_satisfies X
  have sel := selected_solves (formula n) sat
  refine ⟨selected (formula n) sat, ⟨sel.1, sel.2.1⟩, ?_⟩
  intro W h
  let Y (i : Fin (variableCount n)) : Bool :=
    @decide (cycleTrip (formula n) (.inl i) true ∈ W) (Classical.propDecidable _)
  have sol : Solves (pins n) (formula n) X Y W :=
    ⟨h.1, h.2, fun i => @decide_eq_true_iff _ (Classical.propDecidable _)⟩
  have same : Y = selector X := selector_unique X Y (solves_requires_sat sol)
  rw [same] at sol
  exact (solves_iff_selected sat W).mp sol

theorem sparse_list_card {n : Nat} {X : Fin (variableCount n) → Bool}
    {W : Finset (Triple (variableCount n) (lengths n))} (cover : Covers X W) :
    W.card = 18 * (n + 1) - 6 :=
  (cover_card cover).trans (list_lengths n).2

theorem chain_list_circuit (n : Nat) :
    ListCircuit (pins n) (formula n) (@selector n) (55 * (n + 1) - 19) := by
  rw [← list_circuit_budget n]
  exact bits_to_lists selector_satisfies (selector_circuit n)

end PrefixExample
end PEqualNP.SparseTriples

namespace PEqualNP.SparseTriples

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs
open PEqualNP.Outside.L_meta_61135.Scan

variable {v m k : Nat} {len : Fin m → Nat}

/-- A partial selector need only match its specified values on the promise. -/
def SelectorOn (P : Set (Fin v → Bool)) (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : Fin v → Fin (v+2+C.size),
    ∀ X ∈ P, ∀ i, (C.wires (input X)).getD (tap i).val false = f X i

def SparseListOn (U : Finset (Fin v)) (F : Formula v m len) (P : Set (Fin v → Bool))
    (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : Triple v len → Fin (v+2+C.size),
    ∀ X ∈ P, Solves U F X (f X) (WireList C tap X)

private theorem seedExtra {C : Circuit} {f : (Fin v → Bool) → Fin v → Bool} {a : Sig v}
    (ok : Admissible v k C) (tap : Fin v → Fin (v+2+C.size)) (keep : Fin (v+2+C.size))
    (bits : ∀ X i, (C.wires (input X)).getD (tap i).val false = f X i)
    (guard : ∀ X, (C.wires (input X)).getD keep.val false = a X) :
    Scheduled v C.size (basis f ∪ {a}) := by
  refine ⟨C.gates,rfl,ok.2.1,ok.1,?_⟩
  intro signal m
  rcases m with existing | extra
  · exact seed_basis_wires tap bits signal existing
  · obtain rfl := Set.mem_singleton_iff.mp extra
    exact ⟨keep.val,keep.isLt,guard⟩

private theorem candidate_schedule (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool) :
    Build (basis f) (stock F f ∪ (Set.range (pinSignal f) ∪ Set.range (clauseSignal F f)))
      (6*slots v len) := by
  have first := seq (signs_plan f) (scans_plan F f)
  have last := relax (candidate_plan F f)
    (show stock F f ⊆ basis f ∪ (signs f ∪ scans F f) by
      rw [stock,signedBasis,Set.union_assoc]) le_rfl le_rfl
  exact relax (seq first last) le_rfl Set.subset_union_right (by unfold slots; omega)

private theorem prefix_sign_true (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (X : Fin v → Bool) (h : Fin m)
    (j : Fin (len h)) (b : Bool) :
    sign (prefixSignal (litSignal F f h) j.val) b X = true ↔
      if b then (∃ q : Fin (len h), q.val < j.val ∧ literal F h q (f X (F h q).1) = true)
      else ¬ (∃ q : Fin (len h), q.val < j.val ∧ literal F h q (f X (F h q).1) = true) := by
  have pref : prefixSignal (litSignal F f h) j.val X = true ↔
      ∃ q : Fin (len h), q.val < j.val ∧ literal F h q (f X (F h q).1) = true := by
    simp only [prefix_true,lit_true]
  cases b
  · change (!(prefixSignal (litSignal F f h) j.val X)) = true ↔ _
    rw [Bool.not_eq_true']
    cases value : prefixSignal (litSignal F f h) j.val X <;> simp_all
  · exact pref

private theorem row_signal (U : Finset (Fin v)) (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (t : Triple v len) :
    ∃ s ∈ stock F f ∪ (Set.range (pinSignal f) ∪ Set.range (clauseSignal F f)),
      ∀ X (sat : Satisfies U F X (f X)), s X = true ↔ t ∈ selected F sat := by
  classical
  by_cases ht : t ∈ Board U F
  · rcases mem_board.mp ht with ⟨q,y,rfl⟩ | ⟨i,z,y,_,rfl⟩ | ⟨h,j,a,y,valid,rfl⟩
    · refine ⟨_,Or.inl (Or.inl (assigned_sign f (owner F q) y)),fun X sat => ?_⟩
      rw [sign_true,selected_cycle_mem F sat]
      rfl
    · refine ⟨pinSignal f (i,z,y),Or.inr (Or.inl ⟨(i,z,y),rfl⟩),fun X sat => ?_⟩
      rw [selected_pin_mem F sat]
      simp only [pinSignal,ban,Bool.and_eq_true,sign_true,raw,assigned]
    · let b : Bool := decide (0 < j.val ∧ a.val = j.val)
      refine ⟨clauseSignal F f (⟨h,j⟩,y,b),Or.inr (Or.inr ⟨_,rfl⟩),fun X sat => ?_⟩
      rw [selected_clause_mem F sat h j a y valid]
      change (sign (assigned f (F h j).1) y X &&
        sign (prefixSignal (litSignal F f h) j.val) b X) = true ↔ _
      rw [Bool.and_eq_true,sign_true (assigned f (F h j).1) y X,prefix_sign_true F f X h j b]
      by_cases stay : 0 < j.val ∧ a.val = j.val
      · have enabled : b = true := by simpa only [b,decide_eq_true_eq] using stay
        simp [enabled,stay,assigned]
      · have disabled : b = false := by simpa only [b,decide_eq_false_iff_not] using stay
        simp [disabled,stay,assigned]
  · refine ⟨constSignal false,Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨false,rfl⟩)))),?_⟩
    intro X sat
    have absent : t ∉ selected F sat := fun hm => ht ((selected_solves F sat).1 hm)
    simp [constSignal,absent]

/-- Compile the actual tap values. The covering statement is pointwise in their satisfiability. -/
theorem compile_sparse_on {C : Circuit} (ok : Admissible v k C)
    (U : Finset (Fin v)) (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (a : Sig v)
    (bits : Fin v → Fin (v+2+C.size)) (guard : Fin (v+2+C.size))
    (evalBits : ∀ X i, (C.wires (input X)).getD (bits i).val false = f X i)
    (evalGuard : ∀ X, (C.wires (input X)).getD guard.val false = a X) :
    ∃ C' : Circuit, Admissible v (k+6*slots v len) C' ∧
      ∃ tap : Triple v len → Fin (v+2+C'.size), ∃ guard' : Fin (v+2+C'.size),
        (∀ X, (C'.wires (input X)).getD guard'.val false = a X) ∧
        ∀ X, Satisfies U F X (f X) → Solves U F X (f X) (WireList C' tap X) := by
  classical
  obtain ⟨cost,hcost,gs,hgs,back,fan,wires⟩ :=
    (candidate_schedule F f).run (seedExtra ok bits guard evalBits evalGuard) Set.subset_union_left
  let C' : Circuit := ⟨gs,0⟩
  have size : C'.size = C.size+cost := hgs
  have admission : Admissible v (k+6*slots v len) C' := by
    have bound := ok.2.2.2
    exact ⟨fan,back,by change 0 < v+2+C'.size; omega,by omega⟩
  obtain ⟨ia,hai,checkA⟩ := wires a (Or.inl (Or.inr rfl))
  have candidate (t : Triple v len) :
      ∃ w : Fin (v+2+C'.size), ∀ X (sat : Satisfies U F X (f X)),
        (C'.wires (input X)).getD w.val false = true ↔ t ∈ selected F sat := by
    obtain ⟨s,hs,eval⟩ := row_signal U F f t
    obtain ⟨i,hi,this⟩ := wires s (Or.inr hs)
    refine ⟨⟨i,by omega⟩,fun X sat => ?_⟩
    rw [show (C'.wires (input X)).getD i false = s X from this X]
    exact eval X sat
  choose tap ht using candidate
  refine ⟨C',admission,tap,⟨ia,by omega⟩,checkA,fun X sat => ?_⟩
  have equal : WireList C' tap X = selected F sat := by
    ext t
    exact mem_wireList.trans (ht t X sat)
  rw [equal]
  exact selected_solves F sat

theorem bits_to_sparse_on {U : Finset (Fin v)} {F : Formula v m len}
    {P : Set (Fin v → Bool)} {f : (Fin v → Bool) → Fin v → Bool}
    (sat : ∀ X ∈ P, Satisfies U F X (f X)) (fit : SelectorOn P f k) :
    SparseListOn U F P f (k+6*slots v len) := by
  obtain ⟨C,ok,bits,onP⟩ := fit
  let read (i : Fin (v+2+C.size)) : Sig v := fun X => (C.wires (input X)).getD i.val false
  let g (X : Fin v → Bool) (i : Fin v) := read (bits i) X
  let keep : Fin (v+2+C.size) := ⟨0,by omega⟩
  obtain ⟨C',ok',tap,_,_,sound⟩ :=
    compile_sparse_on ok U F g (read keep) bits keep (fun _ _ => rfl) (fun _ => rfl)
  refine ⟨C',ok',tap,fun X hx => ?_⟩
  have eq : g X = f X := funext (onP X hx)
  exact eq ▸ sound X (eq.symm ▸ sat X hx)

theorem sparse_to_bits_on {U : Finset (Fin v)} {F : Formula v m len}
    {P : Set (Fin v → Bool)} {f : (Fin v → Bool) → Fin v → Bool}
    (fit : SparseListOn U F P f k) : SelectorOn P f k := by
  obtain ⟨C,ok,tap,sound⟩ := fit
  refine ⟨C,ok,fun i => tap (cycleTrip F (.inl i) true),fun X hx i => ?_⟩
  exact Bool.eq_iff_iff.mpr (mem_wireList.symm.trans ((sound X hx).2.2 i).symm)

end PEqualNP.SparseTriples

namespace PEqualNP.SparseDegree

open PEqualNP.SparseTriples

variable {v m : Nat} {len : Fin m → Nat}

def width (v : Nat) {m : Nat} (len : Fin m → Nat) := 3*v + 2*occurrences len + m

private theorem card_left (v : Nat) {m : Nat} (len : Fin m → Nat) :
    Fintype.card (Left v len) = width v len := by
  simp only [Left, Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, card_occurrences, width]
  omega

private theorem budget_le_width (v : Nat) {m : Nat} (len : Fin m → Nat) :
    budget v len ≤ width v len := by unfold budget slots width; omega

noncomputable def leftEmbed (v : Nat) {m : Nat} (len : Fin m → Nat) :
    Left v len ↪ Fin (width v len) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (card_left v len).le)

noncomputable def middleEmbed (v : Nat) {m : Nat} (len : Fin m → Nat) :
    Middle v len ↪ Fin (width v len) :=
  (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (card_middle (v := v) (len := len) ▸ budget_le_width v len))

noncomputable def rightEmbed (v : Nat) {m : Nat} (len : Fin m → Nat) :
    Right v len ↪ Fin (width v len) :=
  (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (card_right (v := v) (len := len) ▸ budget_le_width v len))

noncomputable def encodeTrip (t : Triple v len) : Fin 3 → Fin (width v len) :=
  ![leftEmbed v len t.1, middleEmbed v len t.2.1, rightEmbed v len t.2.2]

theorem encodeTrip_injective : Function.Injective (encodeTrip (v := v) (len := len)) := by
  intro t u eq
  have a : t.1 = u.1 := (leftEmbed v len).injective (congrFun eq 0)
  have b : t.2.1 = u.2.1 := (middleEmbed v len).injective (congrFun eq 1)
  have c : t.2.2 = u.2.2 := (rightEmbed v len).injective (congrFun eq 2)
  exact Prod.ext a (Prod.ext b c)

variable (U : Finset (Fin v)) (F : Formula v m len)

noncomputable def count := (Board U F).card

noncomputable def enum : Fin (count U F) ≃ {t // t ∈ Board U F} :=
  (finCongr (by simp [count])).trans (Fintype.equivFin _).symm

noncomputable def E (r : Fin (count U F)) : Fin 3 → Fin (width v len) :=
  encodeTrip (enum U F r).val

private theorem enum_val_injective :
    Function.Injective (fun r => (enum U F r).val) :=
  fun _ _ e => (enum U F).injective (Subtype.ext e)

theorem E_injective : Function.Injective (E U F) := by
  intro r s e
  exact enum_val_injective U F (encodeTrip_injective e)

private noncomputable def leftAsked (X : Fin v → Bool) : Finset (Left v len) := by
  classical
  exact Finset.univ.filter (Required X)

noncomputable def menu (X : Fin v → Bool) : Fin 3 → Finset (Fin (width v len)) :=
  ![(leftAsked X).image (leftEmbed v len),
    Finset.univ.image (middleEmbed v len), Finset.univ.image (rightEmbed v len)]

noncomputable def fromIndex (S : Finset (Fin (count U F))) : Finset (Triple v len) := by
  classical
  exact S.image fun r => (enum U F r).val

noncomputable def toIndex (W : Finset (Triple v len)) : Finset (Fin (count U F)) := by
  classical
  exact (W ∩ Board U F).attach.image fun t =>
    (enum U F).symm ⟨t.val, (Finset.mem_inter.mp t.property).2⟩

theorem mem_fromIndex {S : Finset (Fin (count U F))} {t : Triple v len} :
    t ∈ fromIndex U F S ↔ ∃ r ∈ S, (enum U F r).val = t := by
  classical
  exact Finset.mem_image

theorem mem_toIndex {W : Finset (Triple v len)} {r : Fin (count U F)} :
    r ∈ toIndex U F W ↔ (enum U F r).val ∈ W := by
  classical
  constructor
  · intro hr
    obtain ⟨t, _, he⟩ := Finset.mem_image.mp hr
    have e := congrArg (fun s => (enum U F s).val) he
    rw [Equiv.apply_symm_apply] at e
    exact e ▸ (Finset.mem_inter.mp t.property).1
  · intro hr
    let t : ↥(W ∩ Board U F) :=
      ⟨(enum U F r).val, Finset.mem_inter.mpr ⟨hr,(enum U F r).property⟩⟩
    refine Finset.mem_image.mpr ⟨t,Finset.mem_attach _ t,?_⟩
    apply (enum U F).injective
    rw [Equiv.apply_symm_apply]

theorem from_to (W : Finset (Triple v len)) (sub : W ⊆ Board U F) :
    fromIndex U F (toIndex U F W) = W := by
  ext t
  rw [mem_fromIndex]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact (mem_toIndex U F).mp hr
  · intro ht
    let r := (enum U F).symm ⟨t, sub ht⟩
    have value : (enum U F r).val = t := by
      simp [r]
    exact ⟨r,(mem_toIndex U F).mpr (value.symm ▸ ht),value⟩

theorem to_from (S : Finset (Fin (count U F))) :
    toIndex U F (fromIndex U F S) = S := by
  ext r
  rw [mem_toIndex, mem_fromIndex]
  constructor
  · rintro ⟨s,hs,same⟩
    exact enum_val_injective U F same ▸ hs
  · exact fun hr => ⟨r,hr,rfl⟩

private theorem filter_count {α : Type} [DecidableEq α] (S : Finset (Fin (count U F)))
    (coord : Triple v len → α) (a : α) :
    ((fromIndex U F S).filter (fun t => coord t = a)).card =
      (S.filter (fun r => coord (enum U F r).val = a)).card := by
  classical
  have imageEq : (fromIndex U F S).filter (fun t => coord t = a) =
      fromIndex U F (S.filter (fun r => coord (enum U F r).val = a)) := by
    ext t
    simp only [Finset.mem_filter, mem_fromIndex]
    constructor
    · rintro ⟨⟨r,hr,he⟩,ha⟩
      exact ⟨r,⟨hr,he.symm ▸ ha⟩,he⟩
    · rintro ⟨r,⟨hr,ha⟩,he⟩
      exact ⟨⟨r,hr,he⟩,he ▸ ha⟩
  rw [imageEq, fromIndex, Finset.card_image_of_injective _ (enum_val_injective U F)]

private theorem raw_bank_exact {T α : Type} [DecidableEq α]
    (W : Finset T) (coord : T → α) (asked : Finset α) :
    (∀ a, (W.filter (fun t => coord t = a)).card = if a ∈ asked then 1 else 0) ↔
      (∀ a, a ∈ asked ↔ ∃ t ∈ W, coord t = a) ∧ Set.InjOn coord W := by
  classical
  constructor
  · intro h
    have atMost (a : α) : (W.filter (fun t => coord t = a)).card ≤ 1 := by
      rw [h]
      split <;> omega
    refine ⟨fun a => ?_, ?_⟩
    · have cert : (W.filter (fun t => coord t = a)).Nonempty ↔ a ∈ asked := by
        rw [← Finset.card_pos, h]
        by_cases ha : a ∈ asked <;> simp [ha]
      simpa only [Finset.Nonempty, Finset.mem_filter] using cert.symm
    · intro t ht u hu same
      exact (Finset.card_le_one.mp (atMost (coord u))) t
        (Finset.mem_filter.mpr ⟨ht,same⟩) u (Finset.mem_filter.mpr ⟨hu,rfl⟩)
  · rintro ⟨covers, separate⟩ a
    have atMost : (W.filter (fun t => coord t = a)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro t ht u hu
      obtain ⟨ht,et⟩ := Finset.mem_filter.mp ht
      obtain ⟨hu,eu⟩ := Finset.mem_filter.mp hu
      exact separate ht hu (et.trans eu.symm)
    by_cases ha : a ∈ asked
    · obtain ⟨t,ht,et⟩ := (covers a).mp ha
      have positive := Finset.card_pos.mpr
        (show (W.filter (fun t => coord t = a)).Nonempty from
          ⟨t,Finset.mem_filter.mpr ⟨ht,et⟩⟩)
      rw [ite_eq_left ha]
      omega
    · rw [ite_eq_right ha, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      exact ha ((covers a).mpr ⟨t,ht'.1,ht'.2⟩)

private theorem bank_exact {α : Type} [DecidableEq α] (S : Finset (Fin (count U F)))
    (coord : Triple v len → α) (ren : α ↪ Fin (width v len)) (asked : Finset α) :
    (∀ j, (S.filter (fun r => ren (coord (enum U F r).val) = j)).card =
      if j ∈ asked.image ren then 1 else 0) ↔
    (∀ a, a ∈ asked ↔ ∃ t ∈ fromIndex U F S, coord t = a) ∧
      Set.InjOn coord (fromIndex U F S) := by
  classical
  have mem (a : α) : ren a ∈ asked.image ren ↔ a ∈ asked := by
    simp [Finset.mem_image, ren.injective.eq_iff]
  have matchCount (a : α) :
      (S.filter (fun r => ren (coord (enum U F r).val) = ren a)).card =
      ((fromIndex U F S).filter (fun t => coord t = a)).card := by
    rw [filter_count U F S coord a]
    simp only [ren.injective.eq_iff]
  rw [← raw_bank_exact]
  constructor
  · intro h a
    rw [← matchCount a, h]
    simp only [mem]
  · intro h j
    by_cases available : ∃ a, ren a = j
    · obtain ⟨a,rfl⟩ := available
      rw [matchCount, h]
      simp only [mem]
    · have unasked : j ∉ asked.image ren := by
        intro hj
        obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hj
        exact available ⟨a,ha⟩
      rw [ite_eq_right unasked, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact available ⟨coord (enum U F r).val, (Finset.mem_filter.mp hr).2⟩

private theorem separate_right {X : Fin v → Bool} {W : Finset (Triple v len)}
    (cover : Covers X W) : Set.InjOn (fun t : Triple v len => t.2.2) W := by
  apply Finset.injOn_of_card_image_eq
  have surj : W.image (fun t => t.2.2) = Finset.univ := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact cover.2.2.2 c
  rw [surj, Finset.card_univ, card_right, cover_card cover]

theorem old_iff (X : Fin v → Bool) (S : Finset (Fin (count U F))) :
    PEqualNP.Outside.L_meta_61145.Old (E U F) (menu X) S ↔
      Covers X (fromIndex U F S) := by
  classical
  let W := fromIndex U F S
  have first := bank_exact U F S (fun t => t.1) (leftEmbed v len) (leftAsked X)
  have second := bank_exact U F S (fun t => t.2.1) (middleEmbed v len) Finset.univ
  have third := bank_exact U F S (fun t => t.2.2) (rightEmbed v len) Finset.univ
  constructor
  · intro old
    have a := first.mp (old 0)
    have b := second.mp (old 1)
    have c := third.mp (old 2)
    have cap : W.card ≤ budget v len := by
      rw [← Finset.card_image_of_injOn b.2, ← card_middle (v := v) (len := len)]
      exact Finset.card_le_univ _
    refine ⟨cap, ?_, fun j => (b.1 j).mp (Finset.mem_univ _),
      fun j => (c.1 j).mp (Finset.mem_univ _)⟩
    intro j
    simpa [leftAsked] using a.1 j
  · intro cover i j
    fin_cases i
    · exact first.mpr ⟨fun a => by simpa [leftAsked] using cover.2.1 a,
        separate_left cover⟩ j
    · exact second.mpr ⟨fun b => iff_of_true (Finset.mem_univ _) (cover.2.2.1 b),
        separate_middle cover⟩ j
    · exact third.mpr ⟨fun c => iff_of_true (Finset.mem_univ _) (cover.2.2.2 c),
        separate_right cover⟩ j

end PEqualNP.SparseDegree

namespace PEqualNP.SparseDegree

open PEqualNP.Outside.L_meta_61135.Compiler

variable {v m : Nat} {β : Type*} [DecidableEq β]

def suffixSignal (key : Fin m → β) (p : Fin m → Sig v) (r : Fin m) : Sig v :=
  fun X => decide (∃ s : Fin m, r ≤ s ∧ key s = key r ∧ p s X = true)

theorem suffix_true (key : Fin m → β) (p : Fin m → Sig v) (r : Fin m) (X : Fin v → Bool) :
    suffixSignal key p r X = true ↔ ∃ s : Fin m, r ≤ s ∧ key s = key r ∧ p s X = true := by
  simp only [suffixSignal, decide_eq_true_eq]

private theorem firstLater (key : Fin m → β) (r : Fin m)
    (existsLater : ∃ s : Fin m, r < s ∧ key s = key r) :
    ∃ q : Fin m, r < q ∧ key q = key r ∧
      ∀ s : Fin m, r < s → key s = key r → q ≤ s := by
  let later := Finset.univ.filter fun s : Fin m => r < s ∧ key s = key r
  have mem (s : Fin m) : s ∈ later ↔ r < s ∧ key s = key r := by simp [later]
  obtain ⟨s, hs⟩ := existsLater
  have nonempty : later.Nonempty := ⟨s, (mem s).mpr hs⟩
  let q := later.min' nonempty
  have hq := (mem q).mp (Finset.min'_mem later nonempty)
  exact ⟨q, hq.1, hq.2, fun t ht same => Finset.min'_le later t ((mem t).mpr ⟨ht, same⟩)⟩

theorem suffix_next (key : Fin m → β) (p : Fin m → Sig v) {r q : Fin m}
    (later : r < q) (same : key q = key r)
    (first : ∀ s : Fin m, r < s → key s = key r → q ≤ s) :
    suffixSignal key p r = bor (p r) (suffixSignal key p q) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  simp only [bor, Bool.or_eq_true, suffix_true]
  constructor
  · rintro ⟨s, hrs, sameClass, hs⟩
    rcases lt_or_eq_of_le hrs with before | rfl
    · exact Or.inr ⟨s, first s before sameClass, sameClass.trans same.symm, hs⟩
    · exact Or.inl hs
  · rintro (here | ⟨s, hrs, sameClass, hs⟩)
    · exact ⟨r, le_rfl, rfl, here⟩
    · exact ⟨s, later.le.trans hrs, sameClass.trans same, hs⟩

theorem suffix_last (key : Fin m → β) (p : Fin m → Sig v) (r : Fin m)
    (last : ¬ ∃ s : Fin m, r < s ∧ key s = key r) : suffixSignal key p r = p r := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [suffix_true]
  constructor
  · rintro ⟨s, hrs, same, hs⟩
    rcases lt_or_eq_of_le hrs with before | rfl
    · exact (last ⟨s, before, same⟩).elim
    · exact hs
  · intro here
    exact ⟨r, le_rfl, rfl, here⟩

private theorem one_suffix (key : Fin m → β) (p : Fin m → Sig v) {A : Set (Sig v)}
    (hp : ∀ r, p r ∈ A) (hfalse : (fun _ => false) ∈ A) (r : Fin m)
    (rest : ∀ q, r < q → suffixSignal key p q ∈ A) :
    Build A {suffixSignal key p r} 1 := by
  by_cases existsLater : ∃ s : Fin m, r < s ∧ key s = key r
  · obtain ⟨q, later, same, first⟩ := firstLater key r existsLater
    rw [suffix_next key p later same first]
    exact orG (hp r) (rest q later)
  · rw [suffix_last key p r existsLater]
    have same : bor (p r) (fun _ => false) = p r := by
      funext X
      exact Bool.or_false _
    rw [← same]
    exact orG (hp r) hfalse

private def suffixRange (key : Fin m → β) (p : Fin m → Sig v) (n : Nat) : Set (Sig v) :=
  {u | ∃ r : Fin m, n ≤ r.val ∧ u = suffixSignal key p r}

theorem suffixes (key : Fin m → β) (p : Fin m → Sig v) {A : Set (Sig v)}
    (hp : ∀ r, p r ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A (Set.range (suffixSignal key p)) m := by
  have descend : ∀ k ≤ m, Build A (suffixRange key p (m-k)) k := by
    intro k
    induction k with
    | zero =>
      intro _
      apply idle
      rintro _ ⟨r, hr, _⟩
      have bound := r.isLt
      omega
    | succ k ih =>
      intro bound
      let r : Fin m := ⟨m-(k+1), by omega⟩
      have done := ih (by omega)
      have current : Build (A ∪ suffixRange key p (m-k)) {suffixSignal key p r} 1 := by
        apply one_suffix key p (fun q => Or.inl (hp q)) (Or.inl hfalse) r
        intro q later
        have hv : r.val < q.val := later
        exact Or.inr ⟨q, by dsimp [r] at hv; omega, rfl⟩
      refine relax (seq done current) le_rfl ?_ le_rfl
      rintro _ ⟨q,hq,rfl⟩
      by_cases done : m-k ≤ q.val
      · exact Or.inl ⟨q,done,rfl⟩
      · have same : q = r := Fin.ext (by dsimp [r]; omega)
        exact Or.inr (congrArg (suffixSignal key p) same)
  refine relax (descend m le_rfl) le_rfl ?_ le_rfl
  rintro _ ⟨r,rfl⟩
  exact ⟨r, by omega, rfl⟩

theorem suffixes_with_negations (key : Fin m → β) (p : Fin m → Sig v) {A : Set (Sig v)}
    (hp : ∀ r, p r ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A (Set.range (suffixSignal key p) ∪ Set.range (fun r => bnt (suffixSignal key p r))) (2*m) := by
  have positive := suffixes key p hp hfalse
  have negative := finG (A := A ∪ Set.range (suffixSignal key p))
    (fun r => bnt (suffixSignal key p r)) 1
    (fun r => notG (Or.inr ⟨r,rfl⟩))
  exact relax (seq positive negative) le_rfl le_rfl (by omega)

end PEqualNP.SparseDegree

namespace PEqualNP.SparseDegree

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs

noncomputable def pick {v : Nat} {T : Type} (S : (Fin v → Bool) → Finset T)
    (t : T) : Sig v :=
  fun X => @decide (t ∈ S X) (Classical.propDecidable _)

theorem pick_true {v : Nat} {T : Type} (S : (Fin v → Bool) → Finset T)
    (t : T) (X : Fin v → Bool) : pick S t X = true ↔ t ∈ S X :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Membership flags have fixed taps, with repeated taps and the two constant inputs allowed. -/
def FlagCircuit {v : Nat} {T : Type} (S : (Fin v → Bool) → Finset T) (g : Nat) : Prop :=
  ∃ C : Circuit, Admissible v g C ∧ ∃ tap : T → Fin (v+2+C.size),
    ∀ X t, (C.wires (input X)).getD (tap t).val false = pick S t X

theorem reuse_taps {v g : Nat} {A B : Type} {S : (Fin v → Bool) → Finset A}
    {T : (Fin v → Bool) → Finset B} (index : B → A)
    (eq : ∀ X b, b ∈ T X ↔ index b ∈ S X) (fit : FlagCircuit S g) : FlagCircuit T g := by
  obtain ⟨C,ok,tap,sound⟩ := fit
  refine ⟨C,ok,tap ∘ index,fun X t => (sound X (index t)).trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [pick_true, pick_true, eq X t]

theorem flags_mono {v g g' : Nat} {T : Type} {S : (Fin v → Bool) → Finset T}
    (le : g ≤ g') (fit : FlagCircuit S g) : FlagCircuit S g' := by
  obtain ⟨C,⟨fan,back,out,size⟩,tap,eval⟩ := fit
  exact ⟨C,⟨fan,back,out,size.trans le⟩,tap,eval⟩

theorem seed_flags {v g : Nat} {T : Type} {S : (Fin v → Bool) → Finset T}
    {C : Circuit} {tap : T → Fin (v+2+C.size)}
    (ok : Admissible v g C)
    (eval : ∀ X t, (C.wires (input X)).getD (tap t).val false = pick S t X) :
    Scheduled v C.size (Set.range (pick S) ∪ {constSignal false}) := by
  refine ⟨C.gates,rfl,ok.2.1,ok.1,?_⟩
  intro s hs
  rcases hs with ⟨t,rfl⟩ | hfalse
  · exact ⟨(tap t).val,(tap t).isLt,fun X => eval X t⟩
  · obtain rfl := Set.mem_singleton_iff.mp hfalse
    refine ⟨v,by omega,fun X => ?_⟩
    have before : v < (input X).length := by simp [input]
    change (C.wires (input X)).getD v false = false
    rw [wire_prefix _ _ before]
    simp [input]

end PEqualNP.SparseDegree

namespace PEqualNP.SparseGirth

open PEqualNP.Outside.L_meta_61145
open PEqualNP.SparseDegree (pick pick_true)

variable {n m g s : Nat} {E : Fin m → Fin 3 → Fin n}

noncomputable def lifted (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m))
    (mode : Mode E) : Finset Triple :=
  (taggedMix S R mode).map (encodeEmb hs S)

theorem lifted_subset_board (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m))
    (mode : Mode E) : lifted hs S R mode ⊆ boardOf (encodeEmb (E := E) hs S) :=
  Finset.map_subset_map.mpr (Finset.subset_univ _)

theorem mem_lifted_tag (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m))
    (mode : Mode E) (tag : EncTag E S) :
    encodeEmb hs S tag ∈ lifted hs S R mode ↔ tag ∈ taggedMix S R mode := by
  unfold lifted
  constructor
  · intro h
    obtain ⟨a, ha, eq⟩ := Finset.mem_map.mp h
    exact (encodeEmb hs S).injective eq ▸ ha
  · intro h
    exact Finset.mem_map.mpr ⟨tag, h, rfl⟩

theorem mem_lifted_diag (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m))
    (mode : Mode E) (r : Fin m) : diagonal n r ∈ lifted hs S R mode ↔ r ∈ R := by
  classical
  exact (mem_lifted_tag hs S R mode (.inr r)).trans (by simp [taggedMix])

theorem mem_lifted_piece (hs : 0 < s) (S : Switch g s) (R : Finset (Fin m))
    (mode : Mode E) (K : Gadget E) (t : LocalTriple S) :
    piece hs S K t ∈ lifted hs S R mode ↔ t.val ∈ chosen S (mode K) := by
  classical
  exact (mem_lifted_tag hs S R mode (.inl (K,t))).trans (by simp [taggedMix])

noncomputable def switchPhase (S : Switch g s) (t : LocalTriple S) : Bool :=
  @decide (t.val ∈ S.active) (Classical.propDecidable _)

theorem switchPhase_true (S : Switch g s) (t : LocalTriple S) :
    switchPhase S t = true ↔ t.val ∈ S.active :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

theorem mem_chosen_iff (S : Switch g s) (t : LocalTriple S) (b : Bool) :
    t.val ∈ chosen S b ↔ switchPhase S t = b := by
  classical
  cases b with
  | true => exact (switchPhase_true S t).symm
  | false =>
    have hpass : t.val ∈ S.passive ↔ ¬ t.val ∈ S.active := by
      constructor
      · exact fun hp ha => Finset.disjoint_left.mp S.disjoint hp ha
      · intro hn
        have hu : t.val ∈ S.passive ∪ S.active := S.partition.symm ▸ t.property
        exact (Finset.mem_union.mp hu).resolve_right hn
    change t.val ∈ S.passive ↔ switchPhase S t = false
    cases h : switchPhase S t with
    | false =>
      have hn : ¬ t.val ∈ S.active := fun ha => by
        have z := (switchPhase_true S t).mpr ha
        simp [h] at z
      exact iff_of_true (hpass.mpr hn) rfl
    | true =>
      have ha := (switchPhase_true S t).mp h
      exact iff_of_false (fun hp => hpass.mp hp ha) (by decide)

theorem flag_lifted_diag {v : Nat} (hs : 0 < s) (S : Switch g s)
    (R : (Fin v → Bool) → Finset (Fin m)) (mode : (Fin v → Bool) → Mode E) (r : Fin m) :
    pick (fun X => lifted hs S (R X) (mode X)) (diagonal n r) = pick R r := by
  funext X
  exact Bool.eq_iff_iff.mpr ((pick_true _ _ _).trans
    ((mem_lifted_diag hs S (R X) (mode X) r).trans (pick_true _ _ _).symm))

theorem flag_lifted_piece {v : Nat} (hs : 0 < s) (S : Switch g s)
    (R : (Fin v → Bool) → Finset (Fin m)) (mode : (Fin v → Bool) → Mode E)
    (K : Gadget E) (t : LocalTriple S) :
    pick (fun X => lifted hs S (R X) (mode X)) (piece hs S K t) =
      (if switchPhase S t then (fun X => mode X K) else (fun X => !(mode X K))) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [pick_true, mem_lifted_piece, mem_chosen_iff]
  cases switchPhase S t <;> cases z : mode X K <;> simp [z]

theorem flag_lifted_outside {v : Nat} (hs : 0 < s) (S : Switch g s)
    (R : (Fin v → Bool) → Finset (Fin m)) (mode : (Fin v → Bool) → Mode E)
    (t : Triple) (ht : t ∉ boardOf (encodeEmb (E := E) hs S)) :
    pick (fun X => lifted hs S (R X) (mode X)) t = (fun _ => false) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [pick_true]
  exact iff_of_false (fun h => ht (lifted_subset_board hs S (R X) (mode X) h)) (by decide)

end PEqualNP.SparseGirth

namespace PEqualNP.SparseGirth

open PEqualNP.Outside.L_meta_61145
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.SparseDegree
open PEqualNP.SparseTriples (finSets_varCost)

variable {v n m : Nat}

private noncomputable def rowSignal (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    (i : Fin 3) (j : Fin n) (a : Fin (degree E i j)) : Sig v :=
  p (rowAt E i ⟨j,a⟩)

noncomputable def modeSignal (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    (K : Gadget E) : Sig v :=
  suffixSignal (fun _ : Fin (degree E K.1 K.2.1) => ())
    (rowSignal E p K.1 K.2.1) K.2.2

theorem mode_true (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    (i : Fin 3) (j : Fin n) (a : Fin (degree E i j)) (X : Fin v → Bool) :
    modeSignal E p ⟨i,⟨j,a⟩⟩ X = true ↔
      ∃ b : Fin (degree E i j), a ≤ b ∧ p (rowAt E i ⟨j,b⟩) X = true := by
  simp only [modeSignal, suffix_true, rowSignal, true_and]

private noncomputable def localStock (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    (i : Fin 3) (j : Fin n) : Set (Sig v) :=
  Set.range (fun a : Fin (degree E i j) => modeSignal E p ⟨i,⟨j,a⟩⟩) ∪
    Set.range (fun a : Fin (degree E i j) => bnt (modeSignal E p ⟨i,⟨j,a⟩⟩))

private theorem sum_degrees (E : Fin m → Fin 3 → Fin n) (i : Fin 3) :
    (∑ j : Fin n, degree E i j) = m := by
  calc
    _ = Fintype.card (Position E i) := by simp [Position, Fintype.card_sigma]
    _ = m := by simpa only [Fintype.card_fin] using Fintype.card_congr (positions E i)

private theorem axis_plan (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    {A : Set (Sig v)} (hp : ∀ r, p r ∈ A) (hfalse : (fun _ => false) ∈ A) (i : Fin 3) :
    Build A (⋃ j : Fin n, localStock E p i j) (2*m) := by
  have plan := finSets_varCost (localStock E p i) (fun j => 2 * degree E i j) (fun j =>
    suffixes_with_negations (fun _ : Fin (degree E i j) => ()) (rowSignal E p i j)
      (fun a => hp (rowAt E i ⟨j,a⟩)) hfalse)
  rw [← Finset.mul_sum, sum_degrees E i] at plan
  exact plan

theorem mode_plan (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v) {A : Set (Sig v)}
    (hp : ∀ r, p r ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A (Set.range (modeSignal E p) ∪ Set.range (fun K => bnt (modeSignal E p K))) (6*m) := by
  have plan := finSets (fun i : Fin 3 => ⋃ j : Fin n, localStock E p i j) (2*m)
    (axis_plan E p hp hfalse)
  refine relax plan le_rfl ?_ (by omega)
  rintro _ (⟨⟨i,⟨j,a⟩⟩, rfl⟩ | ⟨⟨i,⟨j,a⟩⟩, rfl⟩)
  · exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Or.inl ⟨a,rfl⟩⟩⟩
  · exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Or.inr ⟨a,rfl⟩⟩⟩

private theorem tail_positive {d : Nat} (p : Fin d → Bool) (a : Fin d) :
    0 < Chain.Tail p a.castSucc ↔ ∃ b : Fin d, a ≤ b ∧ p b = true := by
  classical
  constructor
  · intro positive
    by_contra miss
    have zero : Chain.Tail p a.castSucc = 0 := by
      unfold Chain.Tail
      apply Finset.sum_eq_zero
      intro b hb
      have before : a ≤ b := (Finset.mem_filter.mp hb).2
      cases mk : p b
      · simp
      · exact (miss ⟨b,before,mk⟩).elim
    omega
  · rintro ⟨b,before,mark⟩
    have atTail : b ∈ (Finset.univ : Finset (Fin d)).filter (fun r => a.castSucc.val ≤ r.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,before⟩
    have lower : Chain.bit (p b) ≤ ∑ r ∈ (Finset.univ : Finset (Fin d)).filter
        (fun r => a.castSucc.val ≤ r.val), Chain.bit (p r) :=
      Finset.single_le_sum (fun r _ => Nat.zero_le (Chain.bit (p r))) atTail
    rw [mark, Chain.bit_true] at lower
    exact Nat.lt_of_succ_le lower

theorem modeSignal_eq_of_route (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    {x : Menu n} {S : Finset (Fin m)} {mode : Mode E} (route : RouteValid E x S mode)
    (X : Fin v → Bool) (rows : ∀ r, p r X = true ↔ r ∈ S) (K : Gadget E) :
    modeSignal E p K X = mode K := by
  obtain ⟨i,⟨j,a⟩⟩ := K
  have value := Chain.flow_tail (route i j) a.castSucc
  rw [flow_cast] at value
  have positive : mode ⟨i,⟨j,a⟩⟩ = true ↔ 0 < Chain.Tail (mark E i j S) a.castSucc := by
    rw [← value]
    cases b : mode ⟨i,⟨j,a⟩⟩ <;> simp
  apply Bool.eq_iff_iff.mpr
  rw [mode_true, positive, tail_positive]
  simp only [rows, mark, decide_eq_true_eq]

theorem mode_valid (E : Fin m → Fin 3 → Fin n) (p : Fin m → Sig v)
    (x : Menu n) (S : Finset (Fin m)) (old : Old E x S)
    (X : Fin v → Bool) (rows : ∀ r, p r X = true ↔ r ∈ S) :
    RouteValid E x S (fun K => modeSignal E p K X) := by
  obtain ⟨mode,route,_⟩ := route_existsUnique E old
  have same : (fun K => modeSignal E p K X) = mode := funext (modeSignal_eq_of_route E p route X rows)
  rw [same]
  exact route

end PEqualNP.SparseGirth

namespace PEqualNP.SparseGirth

open PEqualNP.Outside.L_meta_61145

variable {h s n p : Nat} {E : Fin p → Fin 3 → Fin n}

theorem girth_board_properties (hs : 0 < s) (K : Switch h s) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let B := boardOf (encodeEmb (E := E) hs K)
    B.card = (6*s+1)*p ∧ NoShort h B ∧
    (∀ t ∈ B, ∀ i, t i < n+3*s*p) ∧
    ∀ i j, (B.filter (fun t => t i = j)).card ≤ if j < n then 1 else 3 := by
  classical
  let emb := encodeEmb (E := E) hs K
  let M := concreteCover (E := E) hs K
  refine ⟨board_card emb,encoded_noShort hs K,?_,?_⟩
  · intro t ht i
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp ht
    exact M.bounded a i
  · intro i j
    unfold boardOf
    rw [map_tagCount]
    have bound := abstract_degrees M hs i j
    by_cases old : j < n <;> simpa [old] using bound

theorem lifted_read (hs : 0 < s) (K : Switch h s) (R : Finset (Fin p))
    (mode : Mode E) :
    readBoard n p (lifted hs K R mode) = R :=
  (read_map (encodeEmb hs K) (fun _ => rfl) (taggedMix K R mode)).trans
    (mix_read K R mode)

theorem lifted_board_valid (hs : 0 < s) (K : Switch h s) {x : Menu n}
    {R : Finset (Fin p)} {mode : Mode E} (route : RouteValid E x R mode) :
    BoardValid (3*s*p) x (lifted hs K R mode) := by
  apply (tagValid_map (encodeEmb hs K) x (taggedMix K R mode)).mpr
  apply valid_of_route (concreteCover hs K) hs _ (mix_part K R mode)
  rw [mix_read]
  exact route


end PEqualNP.SparseGirth

namespace PEqualNP.SparseGirth

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs (constSignal)
open PEqualNP.SparseDegree (pick FlagCircuit reuse_taps seed_flags)
open PEqualNP.Outside.L_meta_61145

variable {h s n p v k : Nat} {E : Fin p → Fin 3 → Fin n}

noncomputable def liftedFlags (hs : 0 < s) (K : Switch h s)
    (R : (Fin v → Bool) → Finset (Fin p)) (X : Fin v → Bool) : Finset Triple :=
  lifted hs K (R X) (fun a => modeSignal E (pick R) a X)

theorem diagonal_flags (hs : 0 < s) (K : Switch h s)
    (R : (Fin v → Bool) → Finset (Fin p))
    (fit : FlagCircuit (liftedFlags (E := E) hs K R) k) : FlagCircuit R k :=
  reuse_taps (diagonal n)
    (fun X r => (mem_lifted_diag hs K (R X) (fun a => modeSignal E (pick R) a X) r).symm)
    fit

/-- Output taps within a switch reuse its two mode signals. -/
theorem high_girth_flags (hs : 0 < s) (K : Switch h s)
    (R : (Fin v → Bool) → Finset (Fin p)) (fit : FlagCircuit R k) :
    FlagCircuit (liftedFlags (E := E) hs K R) (k+6*p) := by
  classical
  obtain ⟨C,ok,tap,eval⟩ := fit
  let stock : Set (Sig v) := Set.range (pick R) ∪ {constSignal false}
  let modes : Set (Sig v) :=
    Set.range (modeSignal E (pick R)) ∪ Set.range (fun a => bnt (modeSignal E (pick R) a))
  have plan : Build stock modes (6*p) :=
    mode_plan E (pick R) (fun r => Or.inl ⟨r,rfl⟩) (Or.inr rfl)
  obtain ⟨cost,hle,gs,hgs,back,fan,signals⟩ :=
    plan.run (seed_flags ok eval) (fun _ h => h)
  let C' : Circuit := ⟨gs,0⟩
  have hsize : C'.size = C.size+cost := hgs
  have admission : Admissible v (k+6*p) C' := by
    have hk := ok.2.2.2
    exact ⟨fan,back,by change 0 < v+2+C'.size; omega,by omega⟩
  have allFlags (t : Triple) : pick (liftedFlags (E := E) hs K R) t ∈ stock ∪ modes := by
    by_cases ht : t ∈ boardOf (encodeEmb (E := E) hs K)
    · obtain ⟨tag,_,rfl⟩ := Finset.mem_map.mp ht
      rcases tag with ⟨a,u⟩ | r
      · change pick (liftedFlags (E := E) hs K R) (piece hs K a u) ∈ stock ∪ modes
        unfold liftedFlags
        rw [flag_lifted_piece]
        apply Or.inr
        cases val : switchPhase K u
        · exact Or.inr ⟨a,rfl⟩
        · exact Or.inl ⟨a,rfl⟩
      · change pick (liftedFlags (E := E) hs K R) (diagonal n r) ∈ stock ∪ modes
        unfold liftedFlags
        rw [flag_lifted_diag]
        exact Or.inl (Or.inl ⟨r,rfl⟩)
    · unfold liftedFlags
      rw [flag_lifted_outside hs K R _ t ht]
      exact Or.inl (Or.inr rfl)
  choose wire hwire hw using fun t => signals (pick (liftedFlags (E := E) hs K R) t) (allFlags t)
  exact ⟨C',admission,fun t => ⟨wire t,by have := hwire t; omega⟩,fun X t => hw t X⟩

end PEqualNP.SparseGirth

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples
open PEqualNP.Outside.L_meta_61145
open PEqualNP.SparseDegree (width count enum E menu fromIndex toIndex
  mem_fromIndex mem_toIndex from_to to_from old_iff pick pick_true FlagCircuit)
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible BitCircuit)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

variable {h s v m : Nat} {len : Fin m → Nat}

noncomputable def girthBoard (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) : Finset (Fin 3 → Nat) :=
  boardOf (encodeEmb (E := E U F) hs K)

def GirthCover (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (X : Fin v → Bool)
    (W : Finset (Fin 3 → Nat)) : Prop :=
  W ⊆ girthBoard hs K U F ∧ BoardValid (3*s*count U F) (menu (len := len) X) W

noncomputable def bitIndex (U : Finset (Fin v)) (F : Formula v m len)
    (i : Fin v) : Fin (count U F) :=
  (enum U F).symm ⟨cycleTrip F (.inl i) true,mem_board.mpr (Or.inl ⟨.inl i,true,rfl⟩)⟩

noncomputable def bitTriple (U : Finset (Fin v)) (F : Formula v m len)
    (i : Fin v) : Fin 3 → Nat :=
  diagonal (width v len) (bitIndex U F i)

theorem bitTriple_mem (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (i : Fin v) :
    bitTriple U F i ∈ girthBoard hs K U F :=
  Finset.mem_map.mpr ⟨Sum.inr (bitIndex U F i),Finset.mem_univ _,rfl⟩

def GirthSolves (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (X Y : Fin v → Bool)
    (W : Finset (Fin 3 → Nat)) : Prop :=
  GirthCover hs K U F X W ∧ ∀ i, Y i = true ↔ bitTriple U F i ∈ W

noncomputable def decoded (U : Finset (Fin v)) (F : Formula v m len)
    (W : Finset (Fin 3 → Nat)) : Finset (PEqualNP.SparseTriples.Triple v len) :=
  fromIndex U F (readBoard (width v len) (count U F) W)

theorem bitTriple_mem_iff {U : Finset (Fin v)} {F : Formula v m len}
    (W : Finset (Fin 3 → Nat)) (i : Fin v) :
    bitTriple U F i ∈ W ↔ cycleTrip F (.inl i) true ∈ decoded U F W := by
  classical
  unfold decoded
  rw [mem_fromIndex]
  have bit : (enum U F (bitIndex U F i)).val = cycleTrip F (.inl i) true := by
    simp [bitIndex]
  rw [← bit]
  have one (r : Fin (count U F)) :
      (enum U F r).val = (enum U F (bitIndex U F i)).val ↔ r = bitIndex U F i :=
    ⟨fun e => (enum U F).injective (Subtype.ext e),fun e => congrArg (fun a => (enum U F a).val) e⟩
  simp only [one,exists_eq_right,readBoard,Finset.mem_filter,Finset.mem_univ,true_and,
    bitTriple]
  rfl

theorem girth_cover_read {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {X : Fin v → Bool}
    {W : Finset (Fin 3 → Nat)} (ok : GirthCover hs K U F X W) :
    Old (E U F) (menu X) (readBoard (width v len) (count U F) W) ∧
    W.card = 3*s*count U F+(readBoard (width v len) (count U F) W).card :=
  (all_covers (concreteCover (E := E U F) hs K) hs (fun _ => rfl) (menu X)).2 W ok.1 ok.2

theorem girth_decodes {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    {W : Finset (Fin 3 → Nat)} (ok : GirthSolves hs K U F X Y W) :
    Solves U F X Y (decoded U F W) := by
  refine ⟨?_,(old_iff U F X _).mp (girth_cover_read ok.1).1,fun i =>
    (ok.2 i).trans (bitTriple_mem_iff W i)⟩
  intro t ht
  obtain ⟨r,_,rfl⟩ := (mem_fromIndex U F).mp ht
  exact (enum U F r).property

theorem girth_assignment {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    {W : Finset (Fin 3 → Nat)} (ok : GirthSolves hs K U F X Y W) :
    Satisfies U F X Y :=
  solves_requires_sat (girth_decodes ok)

theorem lift_girth_solution (hs : 0 < s) (K : Switch h s)
    {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    {W : Finset (PEqualNP.SparseTriples.Triple v len)} (ok : Solves U F X Y W) :
    ∃! W', GirthCover hs K U F X W' ∧
      readBoard (width v len) (count U F) W' = toIndex U F W := by
  have old : Old (E U F) (menu X) (toIndex U F W) := by
    apply (old_iff U F X _).mpr
    rw [from_to U F W ok.1]
    exact ok.2.1
  obtain ⟨W',valid,one⟩ :=
    (all_covers (concreteCover (E := E U F) hs K) hs (fun _ => rfl) (menu X)).1 _ old
  exact ⟨W',⟨⟨valid.1,valid.2.1⟩,valid.2.2⟩,fun Z good =>
    one Z ⟨good.1.1,good.1.2,good.2⟩⟩

theorem unique_girth_solution (hs : 0 < s) (K : Switch h s)
    {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) : ∃! W, GirthSolves hs K U F X Y W := by
  have ok := selected_solves F sat
  obtain ⟨W,hw,one⟩ := lift_girth_solution hs K ok
  refine ⟨W,⟨hw.1,fun i => ?_⟩,fun W' good => ?_⟩
  · rw [bitTriple_mem_iff,decoded,hw.2,from_to U F _ ok.1]
    exact ok.2.2 i
  · apply one W'
    refine ⟨good.1,?_⟩
    have eq := (solves_iff_selected sat _).mp (girth_decodes good)
    rw [← eq,decoded,to_from]

theorem girth_solution_count (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (X Y : Fin v → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ((girthBoard hs K U F).powerset.filter (GirthSolves hs K U F X Y)).card =
      if Satisfies U F X Y then 1 else 0 := by
  classical
  by_cases sat : Satisfies U F X Y
  · obtain ⟨W,ok,one⟩ := unique_girth_solution hs K sat
    have eq : ((girthBoard hs K U F).powerset.filter (GirthSolves hs K U F X Y)) = {W} := by
      ext Z
      simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_singleton]
      exact ⟨fun z => one Z z.2,fun e => e.symm ▸ ⟨ok.1.1,ok⟩⟩
    rw [eq,Finset.card_singleton,ite_eq_left sat]
  · have eq : ((girthBoard hs K U F).powerset.filter (GirthSolves hs K U F X Y)) = ∅ := by
      ext Z
      simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
      exact fun z => sat (girth_assignment z.2)
    rw [eq,Finset.card_empty,ite_eq_right sat]

theorem unique_girth_cover (hs : 0 < s) (K : Switch h s)
    {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) (unique : ∀ Z, Satisfies U F X Z → Z = Y) :
    ∃! W, GirthCover hs K U F X W := by
  obtain ⟨W,ok,one⟩ := unique_girth_solution hs K sat
  refine ⟨W,ok.1,fun Z good => ?_⟩
  let decode (i : Fin v) : Bool := @decide (bitTriple U F i ∈ Z) (Classical.propDecidable _)
  have hZ : GirthSolves hs K U F X decode Z :=
    ⟨good,fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)⟩
  exact one Z ((unique decode (girth_assignment hZ)) ▸ hZ)

end PEqualNP.SparseGirth

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples
open PEqualNP.Outside.L_meta_61145
open PEqualNP.SparseDegree (count width enum E menu toIndex mem_toIndex from_to pick pick_true FlagCircuit)
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible BitCircuit)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

variable {h s v m k : Nat} {len : Fin m → Nat}

abbrev GirthRow (hs : 0 < s) (K : Switch h s) (U : Finset (Fin v)) (F : Formula v m len) :=
  {t : Fin 3 → Nat // t ∈ girthBoard hs K U F}

def GirthListCircuit (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : GirthRow hs K U F → Fin (v+2+C.size),
    ∀ X, ∃ W : Finset (Fin 3 → Nat), GirthSolves hs K U F X (f X) W ∧ ∀ t,
      (C.wires (input X)).getD (tap t).val false = true ↔ t.val ∈ W

theorem girth_circuit_mono {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {k' : Nat} (le : k ≤ k')
    (fit : GirthListCircuit hs K U F f k) : GirthListCircuit hs K U F f k' := by
  obtain ⟨C,⟨fan,back,out,size⟩,tap,eval⟩ := fit
  exact ⟨C,⟨fan,back,out,size.trans le⟩,tap,eval⟩

theorem girth_to_bits {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {f : (Fin v → Bool) → Fin v → Bool}
    (fit : GirthListCircuit hs K U F f k) : BitCircuit f k := by
  obtain ⟨C,ok,tap,eval⟩ := fit
  let bitRow (i : Fin v) : GirthRow hs K U F := ⟨bitTriple U F i,bitTriple_mem hs K U F i⟩
  refine ⟨C,ok,fun i => tap (bitRow i),fun X i => ?_⟩
  obtain ⟨W,sol,wires⟩ := eval X
  exact Bool.eq_iff_iff.mpr ((wires (bitRow i)).trans (sol.2 i).symm)

theorem lists_to_girth (hs : 0 < s) (K : Switch h s)
    {U : Finset (Fin v)} {F : Formula v m len} {f : (Fin v → Bool) → Fin v → Bool}
    (fit : ListCircuit U F f k) :
    GirthListCircuit hs K U F f (k+6*count U F) := by
  classical
  obtain ⟨C,ok,tap,eval⟩ := fit
  let R (X : Fin v → Bool) := toIndex U F (WireList C tap X)
  have flags : FlagCircuit R k := by
    refine ⟨C,ok,fun r => tap (enum U F r).val,fun X r => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [pick_true]
    change _ ↔ r ∈ toIndex U F (WireList C tap X)
    rw [mem_toIndex,mem_wireList]
  obtain ⟨C',ok',tap',eval'⟩ := high_girth_flags (E := E U F) hs K R flags
  refine ⟨C',ok',fun t => tap' t.val,fun X => ?_⟩
  have old : Old (E U F) (menu X) (R X) := by
    apply (PEqualNP.SparseDegree.old_iff U F X _).mpr
    change Covers X (PEqualNP.SparseDegree.fromIndex U F (toIndex U F (WireList C tap X)))
    rw [from_to U F _ (eval X).1]
    exact (eval X).2.1
  let mode := fun a => modeSignal (E U F) (pick R) a X
  have route : RouteValid (E U F) (menu X) (R X) mode :=
    mode_valid (E U F) (pick R) (menu X) (R X) old X (fun r => pick_true R r X)
  refine ⟨liftedFlags (E := E U F) hs K R X,⟨⟨lifted_subset_board hs K _ mode,
    lifted_board_valid hs K route⟩,fun i => ?_⟩,fun t => ?_⟩
  · rw [bitTriple_mem_iff,decoded]
    change _ ↔ cycleTrip F (.inl i) true ∈ PEqualNP.SparseDegree.fromIndex U F
      (readBoard (width v len) (count U F) (lifted hs K (R X) mode))
    rw [lifted_read]
    change _ ↔ cycleTrip F (.inl i) true ∈ PEqualNP.SparseDegree.fromIndex U F
      (toIndex U F (WireList C tap X))
    rw [from_to U F _ (eval X).1]
    exact (eval X).2.2 i
  · rw [eval' X]
    exact pick_true _ _ _

theorem bits_to_girth (hs : 0 < s) (K : Switch h s)
    {U : Finset (Fin v)} {F : Formula v m len} {f : (Fin v → Bool) → Fin v → Bool}
    (total : ∀ X, Satisfies U F X (f X)) (fit : BitCircuit f k) :
    GirthListCircuit hs K U F f (k+42*slots v len) := by
  have cap : count U F ≤ 6 * slots v len := PEqualNP.SparseTriples.board_card U F
  apply girth_circuit_mono (k := k+6*slots v len+6*count U F) (by omega)
  exact lists_to_girth hs K (bits_to_lists total fit)

theorem girth_cover_card {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {X : Fin v → Bool}
    {W : Finset (Fin 3 → Nat)} (ok : GirthCover hs K U F X W) :
    W.card = 3*s*count U F+2*slots v len := by
  classical
  let R := readBoard (width v len) (count U F) W
  rw [(girth_cover_read ok).2]
  have cap := cover_card ((PEqualNP.SparseDegree.old_iff U F X R).mp (girth_cover_read ok).1)
  have same : (PEqualNP.SparseDegree.fromIndex U F R).card = R.card := by
    unfold PEqualNP.SparseDegree.fromIndex
    exact Finset.card_image_of_injective _ (fun _ _ eq => (enum U F).injective (Subtype.ext eq))
  rw [same] at cap
  exact congrArg (fun a => 3*s*count U F+a) cap

theorem sparse_girth_geometry (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (girthBoard hs K U F).card ≤ 6*(6*s+1)*slots v len ∧
    NoShort h (girthBoard hs K U F) ∧
    (∀ t ∈ girthBoard hs K U F, ∀ i, t i < width v len+18*s*slots v len) ∧
    ∀ i j, ((girthBoard hs K U F).filter (fun t => t i=j)).card ≤ 3 := by
  classical
  have cap : count U F ≤ 6*slots v len := PEqualNP.SparseTriples.board_card U F
  obtain ⟨size,long,range,deg⟩ := girth_board_properties (E := E U F) hs K
  refine ⟨?_,long,?_,?_⟩
  · calc
      (girthBoard hs K U F).card = (6*s+1)*count U F := size
      _ ≤ (6*s+1)*(6*slots v len) := Nat.mul_le_mul_left _ cap
      _ = 6*(6*s+1)*slots v len := by ring
  · intro t ht i
    apply (range t ht i).trans_le
    rw [show 18*s*slots v len = (3*s)*(6*slots v len) by ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _
  · intro i j
    have bound := deg i j
    by_cases old : j < width v len
    · rw [ite_eq_left old] at bound
      exact bound.trans (by decide : 1 ≤ 3)
    · rw [ite_eq_right old] at bound
      exact bound

/-- For each pinned assignment the sparse lift has exactly one solution or none. -/
theorem sparse_high_girth_reduction (h : Nat) (hg : 2 ≤ h)
    (U : Finset (Fin v)) (F : Formula v m len) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ (s : Nat) (hs : 0 < s) (K : Switch h s), s ≤ 8*2^h ∧
      (girthBoard hs K U F).card ≤ 6*(6*s+1)*slots v len ∧
      NoShort h (girthBoard hs K U F) ∧
      (∀ i j, ((girthBoard hs K U F).filter (fun t => t i=j)).card ≤ 3) ∧
      (∀ X Y, ((girthBoard hs K U F).powerset.filter (GirthSolves hs K U F X Y)).card =
        if Satisfies U F X Y then 1 else 0) ∧
      ∀ f : (Fin v → Bool) → Fin v → Bool, (∀ X, Satisfies U F X (f X)) → ∀ k,
        (GirthListCircuit hs K U F f k → BitCircuit f k) ∧
        (BitCircuit f k → GirthListCircuit hs K U F f (k+42*slots v len)) := by
  classical
  obtain ⟨s,hs,cap,⟨K⟩⟩ := switch_exists h hg
  obtain ⟨size,long,_,deg⟩ := sparse_girth_geometry hs K U F
  exact ⟨s,hs,K,cap,size,long,deg,girth_solution_count hs K U F,
    fun _ total _ => ⟨girth_to_bits,bits_to_girth hs K total⟩⟩

end PEqualNP.SparseGirth

namespace PEqualNP.SparseDegree.TraceFormula

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.SparseTriples (Formula Satisfies occurrences)

private def constantClauses {α : Type} (out : α) (value : Bool) :
    Fin 3 → List (α × Bool) :=
  fun _ => [(out, value)]

private def unaryClauses {α : Type} (out a : α) (negate : Bool) :
    Fin 3 → List (α × Bool) :=
  ![[(a, false), (out, !negate)], [(a, true), (out, negate)],
    [(a, false), (out, !negate)]]

private def binaryClauses {α : Type} (out a b : α) (isAnd : Bool) :
    Fin 3 → List (α × Bool) :=
  ![[(a, !isAnd), (b, !isAnd), (out, isAnd)],
    [(a, isAnd), (out, !isAnd)], [(b, isAnd), (out, !isAnd)]]

private def gateClauses {α : Type} (out : α) (op : GateOp) (inputs : List α) :
    Fin 3 → List (α × Bool) :=
  match op, inputs with
  | .and, [] => constantClauses out true
  | .and, [a] => unaryClauses out a false
  | .and, a :: b :: _ => binaryClauses out a b true
  | .or, [] => constantClauses out false
  | .or, [a] => unaryClauses out a false
  | .or, a :: b :: _ => binaryClauses out a b false
  | .not, [] => constantClauses out true
  | .not, a :: _ => unaryClauses out a true
  | _, _ => constantClauses out false

private def accepts {α : Type} (Y : α → Bool) (clause : List (α × Bool)) : Prop :=
  clause.any (fun p => Y p.1 == p.2)

private theorem accepts_nil {α : Type} (Y : α → Bool) : ¬ accepts Y [] := by
  simp [accepts]

private theorem accepts_cons {α : Type} (Y : α → Bool) (p : α × Bool)
    (rest : List (α × Bool)) : accepts Y (p :: rest) ↔ Y p.1 = p.2 ∨ accepts Y rest := by
  simp only [accepts, List.any_cons, Bool.or_eq_true, beq_iff_eq]

private theorem constant_correct {α : Type} (Y : α → Bool) (out : α) (value : Bool) :
    (∀ h, accepts Y (constantClauses out value h)) ↔ Y out = value := by
  simp [constantClauses, accepts_cons, accepts_nil]

private theorem unary_correct {α : Type} (Y : α → Bool) (out a : α) (negate : Bool) :
    (∀ h, accepts Y (unaryClauses out a negate h)) ↔
      Y out = (if negate then !Y a else Y a) := by
  cases negate <;> cases ha : Y a <;> cases ho : Y out <;>
    simp [unaryClauses, accepts_cons, accepts_nil, Fin.forall_fin_succ, ha, ho]

private theorem binary_correct {α : Type} (Y : α → Bool) (out a b : α) (isAnd : Bool) :
    (∀ h, accepts Y (binaryClauses out a b isAnd h)) ↔
      Y out = (if isAnd then Y a && Y b else Y a || Y b) := by
  cases isAnd <;> cases ha : Y a <;> cases hb : Y b <;> cases ho : Y out <;>
    simp [binaryClauses, accepts_cons, accepts_nil, Fin.forall_fin_succ, ha, hb, ho]

private theorem gate_correct {α : Type} (Y : α → Bool) (out : α) (op : GateOp)
    (inputs : List α) (hop : op = .and ∨ op = .or ∨ op = .not) (arity : inputs.length ≤ 2) :
    (∀ h, accepts Y (gateClauses out op inputs h)) ↔
      Y out = op.eval (inputs.map Y) := by
  rcases hop with rfl | rfl | rfl
  · cases inputs with
    | nil => simpa [gateClauses, GateOp.eval] using constant_correct Y out true
    | cons a rest =>
      cases rest with
      | nil => simpa [gateClauses, GateOp.eval] using unary_correct Y out a false
      | cons b tail =>
        have empty : tail = [] := by
          cases tail with
          | nil => rfl
          | cons c more => simp at arity
        subst tail
        simpa [gateClauses, GateOp.eval] using binary_correct Y out a b true
  · cases inputs with
    | nil => simpa [gateClauses, GateOp.eval] using constant_correct Y out false
    | cons a rest =>
      cases rest with
      | nil => simpa [gateClauses, GateOp.eval] using unary_correct Y out a false
      | cons b tail =>
        have empty : tail = [] := by
          cases tail with
          | nil => rfl
          | cons c more => simp at arity
        subst tail
        simpa [gateClauses, GateOp.eval] using binary_correct Y out a b false
  · cases inputs with
    | nil => simpa [gateClauses, GateOp.eval] using constant_correct Y out true
    | cons a rest => simpa [gateClauses, GateOp.eval] using unary_correct Y out a true

private theorem gate_occurrences {α : Type} (out : α) (op : GateOp) (inputs : List α) :
    (∑ h : Fin 3, (gateClauses out op inputs h).length) ≤ 7 := by
  cases inputs with
  | nil => cases op <;>
      simp [gateClauses, constantClauses]
  | cons a rest =>
    cases rest with
    | nil => cases op <;>
        simp [gateClauses, constantClauses, unaryClauses, Fin.sum_univ_three]
    | cons b tail => cases op <;>
        simp [gateClauses, constantClauses, unaryClauses, binaryClauses, Fin.sum_univ_three]

private theorem gate_nonempty {α : Type} (out : α) (op : GateOp) (inputs : List α)
    (h : Fin 3) : 0 < (gateClauses out op inputs h).length := by
  cases inputs with
  | nil => cases op <;> simp [gateClauses, constantClauses]
  | cons a rest =>
    cases rest with
    | nil => cases op <;> fin_cases h <;> simp [gateClauses, constantClauses, unaryClauses]
    | cons b tail =>
      cases op <;> fin_cases h <;>
        simp [gateClauses, constantClauses, unaryClauses, binaryClauses]

def clauseCount (C : Circuit) : Nat := C.size * 3

def pins (n : Nat) (C : Circuit) : Finset (Fin (n + C.size)) :=
  Finset.univ.image (Fin.castAdd C.size)

private def readRef (n : Nat) (C : Circuit) (j : Fin C.size) (i : Nat) : Fin (n + C.size) :=
  ⟨i % (n + C.size), Nat.mod_lt _ (by have := j.isLt; omega)⟩

private def gateInputs (n : Nat) (C : Circuit) (j : Fin C.size) : List (Fin (n + C.size)) :=
  (C.gates.get j).inputs.map (readRef n C j)

private def clausesAt (n : Nat) (C : Circuit) (j : Fin C.size) :
    Fin 3 → List (Fin (n + C.size) × Bool) :=
  gateClauses (Fin.natAdd n j) (C.gates.get j).op (gateInputs n C j)

private def clauseIndex (C : Circuit) : Fin C.size × Fin 3 ≃ Fin (clauseCount C) :=
  finProdFinEquiv

private def clauseAt (n : Nat) (C : Circuit) (h : Fin (clauseCount C)) :
    List (Fin (n + C.size) × Bool) :=
  let pair := (clauseIndex C).symm h
  clausesAt n C pair.1 pair.2

def lengths (n : Nat) (C : Circuit) (h : Fin (clauseCount C)) : Nat :=
  (clauseAt n C h).length

def formula (n : Nat) (C : Circuit) : Formula (n + C.size) (clauseCount C) (lengths n C) :=
  fun h j => (clauseAt n C h).get j

theorem lengths_positive (n : Nat) (C : Circuit) (h : Fin (clauseCount C)) :
    0 < lengths n C h :=
  gate_nonempty _ _ _ _

theorem occurrences_le (n : Nat) (C : Circuit) : occurrences (lengths n C) ≤ 7 * C.size := by
  unfold occurrences lengths clauseAt
  calc
    (∑ h : Fin (clauseCount C),
        (clausesAt n C ((clauseIndex C).symm h).1 ((clauseIndex C).symm h).2).length) =
        ∑ p : Fin C.size × Fin 3, (clausesAt n C p.1 p.2).length :=
      (clauseIndex C).symm.sum_comp (fun p => (clausesAt n C p.1 p.2).length)
    _ = ∑ j : Fin C.size, ∑ h : Fin 3, (clausesAt n C j h).length :=
      Fintype.sum_prod_type _
    _ ≤ ∑ _ : Fin C.size, 7 := Finset.sum_le_sum (fun j _ => gate_occurrences _ _ _)
    _ = 7 * C.size := by simp [Nat.mul_comm]

private theorem indexed_clause_iff {α : Type} (Y : α → Bool) (l : List (α × Bool)) :
    (∃ j : Fin l.length, Y (l.get j).1 = (l.get j).2) ↔ accepts Y l := by
  simp only [accepts, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨j, h⟩
    exact ⟨l.get j, List.get_mem l j, h⟩
  · rintro ⟨p, hm, h⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨j,hj⟩,h⟩

private theorem reads_before {n : Nat} {C : Circuit} (back : ReadsBack n C)
    (j : Fin C.size) (i : Nat) (h : i ∈ (C.gates.get j).inputs) :
    i < n + j.val := by
  have atIndex : gateAt C j.val = C.gates.get j := by
    unfold gateAt
    rw [List.getD_eq_getElem _ _ j.isLt]
    rfl
  apply back j.val j.isLt
  simpa only [atIndex] using h

private theorem gate_operand_value {n : Nat} {C : Circuit} (back : ReadsBack n C)
    (Y : Fin (n + C.size) → Bool) (j : Fin C.size) :
    (gateInputs n C j).map Y =
      (C.gates.get j).inputs.map (fun i => (List.ofFn Y).getD i false) := by
  simp only [gateInputs, List.map_map]
  apply List.map_congr_left
  intro i hi
  have before := reads_before back j i hi
  have inside : i < n + C.size := by have := j.isLt; omega
  have idRef : readRef n C j i = ⟨i, inside⟩ := Fin.ext (Nat.mod_eq_of_lt inside)
  change Y (readRef n C j i) = _
  rw [idRef, List.getD_eq_getElem _ _ (by simpa using inside), List.getElem_ofFn]

def CorrectTrace (n : Nat) (C : Circuit) (X Y : Fin (n + C.size) → Bool) : Prop :=
  (∀ i : Fin n, Y (Fin.castAdd C.size i) = X (Fin.castAdd C.size i)) ∧
    ∀ j : Fin C.size, Y (Fin.natAdd n j) =
      (C.gates.get j).op.eval ((C.gates.get j).inputs.map (fun i => (List.ofFn Y).getD i false))

theorem satisfies_iff {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (X Y : Fin (n + C.size) → Bool) :
    Satisfies (pins n C) (formula n C) X Y ↔ CorrectTrace n C X Y := by
  have gateCheck (j : Fin C.size) :
      (∀ h, accepts Y (clausesAt n C j h)) ↔
        Y (Fin.natAdd n j) =
          (C.gates.get j).op.eval ((C.gates.get j).inputs.map (fun i => (List.ofFn Y).getD i false)) := by
    have shape := fan (C.gates.get j) (List.get_mem C.gates j)
    have allowed : (C.gates.get j).op = .and ∨ (C.gates.get j).op = .or ∨
        (C.gates.get j).op = .not := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using shape.1
    have arity : (gateInputs n C j).length ≤ 2 := by simpa [gateInputs] using shape.2
    unfold clausesAt
    rw [gate_correct Y _ _ _ allowed arity, gate_operand_value back Y j]
  constructor
  · intro h
    refine ⟨fun i => h.1 _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), ?_⟩
    intro j
    apply (gateCheck j).mp
    intro k
    let a := clauseIndex C (j,k)
    have row := (indexed_clause_iff Y (clauseAt n C a)).mp (h.2 a)
    simpa [clauseAt, a] using row
  · intro h
    constructor
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact h.1 j
    · intro a
      apply (indexed_clause_iff Y (clauseAt n C a)).mpr
      exact (gateCheck ((clauseIndex C).symm a).1).mpr
        (h.2 ((clauseIndex C).symm a).1) ((clauseIndex C).symm a).2

def computedTrace (n : Nat) (C : Circuit) (X : Fin (n + C.size) → Bool)
    (j : Fin (n + C.size)) : Bool :=
  (C.wires (List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i)))).getD j.val false

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem step_length (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

private theorem keep (gs : List Gate) (w : List Bool) {i : Nat} (hi : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih (step w g) (by rw [step_length]; omega)]
    exact List.getD_append _ _ _ _ hi

private theorem fold_gate (gs : List Gate) (w : List Bool) (j : Fin gs.length)
    (before : ∀ i ∈ (gs.get j).inputs, i < w.length + j.val) :
    (gs.foldl step w).getD (w.length + j.val) false =
      (gs.get j).op.eval ((gs.get j).inputs.map fun i => (gs.foldl step w).getD i false) := by
  induction gs generalizing w with
  | nil => exact Fin.elim0 j
  | cons g gs ih =>
    revert before
    refine Fin.cases ?_ (fun k => ?_) j
    · intro before
      change ∀ i ∈ g.inputs, i < _ at before
      simp only [Fin.val_zero, Nat.add_zero] at before
      change (gs.foldl step (step w g)).getD w.length false =
        g.op.eval (g.inputs.map fun i => (gs.foldl step (step w g)).getD i false)
      rw [keep gs (step w g) (by rw [step_length]; omega)]
      have inputs : (g.inputs.map fun i => (gs.foldl step (step w g)).getD i false) =
          g.inputs.map (fun i => w.getD i false) := by
        apply List.map_congr_left
        intro i hi
        have earlier := before i hi
        rw [keep gs (step w g) (by rw [step_length]; omega)]
        exact List.getD_append _ _ _ _ earlier
      rw [inputs]
      simp [step]
    · intro before
      have offset : w.length + k.succ.val = (step w g).length + k.val := by
        simp only [step_length, Fin.val_succ]
        omega
      change ∀ i ∈ (gs.get k).inputs, i < w.length + k.succ.val at before
      change (gs.foldl step (step w g)).getD (w.length + k.succ.val) false =
        (gs.get k).op.eval ((gs.get k).inputs.map fun i =>
          (gs.foldl step (step w g)).getD i false)
      rw [offset] at before ⊢
      exact ih (step w g) k before

theorem computed_correct {n : Nat} {C : Circuit} (back : ReadsBack n C)
    (X : Fin (n + C.size) → Bool) : CorrectTrace n C X (computedTrace n C X) := by
  let w := List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i))
  have len : w.length = n := by simp [w]
  constructor
  · intro i
    change (C.gates.foldl step w).getD i.val false = X (Fin.castAdd C.size i)
    have bound : i.val < w.length := by simpa only [len] using i.isLt
    rw [keep C.gates w bound, List.getD_eq_getElem _ _ bound]
    exact List.getElem_ofFn (i := i.val) _
  · intro j
    have actual := fold_gate C.gates w j (by simpa only [len] using reads_before back j)
    rw [len] at actual
    change (C.gates.foldl step w).getD (n + j.val) false =
      (C.gates.get j).op.eval ((C.gates.get j).inputs.map fun i =>
        (List.ofFn (computedTrace n C X)).getD i false)
    rw [actual]
    congr 1
    apply List.map_congr_left
    intro i hi
    have before := reads_before back j i hi
    have inside : i < n + C.size := by have := j.isLt; omega
    rw [List.getD_eq_getElem (List.ofFn (computedTrace n C X)) _ (by simpa using inside),
      List.getElem_ofFn]
    rfl

theorem correct_unique {n : Nat} {C : Circuit} (back : ReadsBack n C)
    {X Y Z : Fin (n + C.size) → Bool} (hy : CorrectTrace n C X Y)
    (hz : CorrectTrace n C X Z) : Y = Z := by
  have agree (w : Nat) : ∀ hw : w < n + C.size, Y ⟨w, hw⟩ = Z ⟨w, hw⟩ := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases raw : w < n
      · exact (hy.1 ⟨w, raw⟩).trans (hz.1 ⟨w, raw⟩).symm
      · let j : Fin C.size := ⟨w - n, by omega⟩
        have pos : Fin.natAdd n j = (⟨w, hw⟩ : Fin (n + C.size)) := by
          apply Fin.ext
          change n + (w - n) = w
          omega
        have operands : (C.gates.get j).inputs.map (fun i => (List.ofFn Y).getD i false) =
            (C.gates.get j).inputs.map (fun i => (List.ofFn Z).getD i false) := by
          apply List.map_congr_left
          intro i hi
          have earlier := reads_before back j i hi
          change i < n + (w - n) at earlier
          have lt : i < w := by omega
          have inside := Nat.lt_trans lt hw
          rw [List.getD_eq_getElem _ _ (by simpa using inside), List.getElem_ofFn,
            List.getD_eq_getElem _ _ (by simpa using inside), List.getElem_ofFn]
          exact ih i lt inside
        rw [←pos, hy.2 j, hz.2 j, operands]
  exact funext (fun j => agree j.val j.isLt)

theorem satisfies_trace {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (X : Fin (n + C.size) → Bool) : Satisfies (pins n C) (formula n C) X (computedTrace n C X) :=
  (satisfies_iff fan back X _).mpr (computed_correct back X)

theorem satisfying_trace {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (X Y : Fin (n + C.size) → Bool) (h : Satisfies (pins n C) (formula n C) X Y) :
    Y = computedTrace n C X :=
  correct_unique back ((satisfies_iff fan back X Y).mp h) (computed_correct back X)

theorem unique_satisfying_trace {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (X : Fin (n + C.size) → Bool) : ∃! Y, Satisfies (pins n C) (formula n C) X Y :=
  ⟨computedTrace n C X, satisfies_trace fan back X, fun Y h => satisfying_trace fan back X Y h⟩

end PEqualNP.SparseDegree.TraceFormula

namespace PEqualNP.SparseDegree

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.Outside.L_meta_61135 (Admissible BitCircuit)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

def traceSelector (n : Nat) (C : Circuit) (X : Fin (n+C.size) → Bool) :
    Fin (n+C.size) → Bool :=
  fun j => (C.wires (List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i)))).getD j.val false

private def moveWire (n extra i : Nat) : Nat := if i < n then i else i + extra

private def moveGate (n extra : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (moveWire n extra)⟩

private def moveCircuit (n extra : Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (moveGate n extra), 0⟩

private theorem move_size (n extra : Nat) (C : Circuit) :
    (moveCircuit n extra C).size = C.size := by
  simp [Circuit.size, moveCircuit]

private theorem shifted_getD (xs extra tail : List Bool) (i : Nat) :
    (xs ++ (extra ++ tail)).getD (moveWire xs.length extra.length i) false =
      (xs ++ tail).getD i false := by
  by_cases raw : i < xs.length
  · rw [moveWire, ite_eq_left raw, List.getD_append _ _ _ _ raw, List.getD_append _ _ _ _ raw]
  · rw [moveWire, ite_eq_right raw]
    have h₀ : xs.length ≤ i := by omega
    have h₁ : xs.length ≤ i + extra.length := by omega
    have h₂ : extra.length ≤ i + extra.length - xs.length := by omega
    rw [List.getD_append_right _ _ _ _ h₁, List.getD_append_right _ _ _ _ h₂,
      List.getD_append_right _ _ _ _ h₀]
    congr 1
    omega

private def appendGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem align_folds (gs : List Gate) (xs extra tail : List Bool) :
    ∃ result : List Bool, gs.foldl appendGate (xs ++ tail) = xs ++ result ∧
      (gs.map (moveGate xs.length extra.length)).foldl appendGate (xs ++ (extra ++ tail)) =
        xs ++ (extra ++ result) := by
  induction gs generalizing tail with
  | nil => exact ⟨tail,rfl,rfl⟩
  | cons g gs ih =>
    let val := g.op.eval (g.inputs.map fun i => (xs ++ tail).getD i false)
    have agree : (moveGate xs.length extra.length g).op.eval
        ((moveGate xs.length extra.length g).inputs.map
          fun i => (xs ++ (extra ++ tail)).getD i false) = val := by
      simp only [moveGate, List.map_map, val]
      congr 2
      exact funext (shifted_getD xs extra tail)
    obtain ⟨result, old, moved⟩ := ih (tail ++ [val])
    refine ⟨result, ?_, ?_⟩
    · simpa only [List.foldl_cons, appendGate, List.append_assoc, val] using old
    · simpa only [List.map_cons, List.foldl_cons, appendGate, agree, List.append_assoc] using moved

private theorem moved_wires (C : Circuit) (xs extra : List Bool) (i : Nat) :
    ((moveCircuit xs.length extra.length C).wires (xs ++ extra)).getD
      (moveWire xs.length extra.length i) false = (C.wires xs).getD i false := by
  obtain ⟨result, old, moved⟩ := align_folds C.gates xs extra []
  have old' : C.wires xs = xs ++ result := by
    change C.gates.foldl appendGate xs = _
    simpa only [List.append_nil] using old
  have moved' : (moveCircuit xs.length extra.length C).wires (xs ++ extra) =
      xs ++ (extra ++ result) := by
    change (C.gates.map (moveGate xs.length extra.length)).foldl appendGate (xs ++ extra) = _
    simpa only [List.append_nil] using moved
  rw [old', moved']
  exact shifted_getD xs extra result i

private theorem moved_fan (n extra : Nat) {C : Circuit} (fan : FanInTwo C) :
    FanInTwo (moveCircuit n extra C) := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact ⟨(fan a ha).1, by simpa [moveGate] using (fan a ha).2⟩

private theorem moved_back {n : Nat} (extra : Nat) {C : Circuit} (back : ReadsBack n C) :
    ReadsBack (n+extra) (moveCircuit n extra C) := by
  intro j hj i hi
  have old : j < C.gates.length := by simpa [moveCircuit] using hj
  have gate : gateAt (moveCircuit n extra C) j = moveGate n extra (gateAt C j) := by
    have hnew : j < (C.gates.map (moveGate n extra)).length := by simpa using old
    simp only [gateAt, moveCircuit, List.getD_eq_getElem _ _ hnew,
      List.getD_eq_getElem _ _ old, List.getElem_map]
  rw [gate] at hi
  obtain ⟨other, used, rfl⟩ := List.mem_map.mp hi
  have bound := back j old other used
  unfold moveWire
  split_ifs <;> omega

theorem trace_selector_circuit {n : Nat} {C : Circuit}
    (fan : FanInTwo C) (back : ReadsBack n C) : BitCircuit (traceSelector n C) C.size := by
  let C' := moveCircuit n (C.size+2) C
  have size : C'.size = C.size := move_size _ _ _
  have admissible : Admissible (n+C.size) C.size C' := by
    refine ⟨moved_fan _ _ fan, ?_, ?_, size.le⟩
    · simpa only [Nat.add_assoc] using moved_back (C.size+2) back
    · change 0 < n+C.size+2+C'.size
      omega
  let tap (j : Fin (n+C.size)) : Fin (n+C.size+2+C'.size) :=
    ⟨moveWire n (C.size+2) j.val, by
      have bound := j.isLt
      unfold moveWire
      split_ifs <;> omega⟩
  refine ⟨C',admissible,tap,fun X j => ?_⟩
  let xs := List.ofFn (fun i : Fin n => X (Fin.castAdd C.size i))
  let extra := List.ofFn (fun i : Fin C.size => X (Fin.natAdd n i)) ++ [false,true]
  have hxs : xs.length = n := by simp [xs]
  have hextra : extra.length = C.size+2 := by simp [extra]
  have hinput : input X = xs ++ extra := by
    rw [input, List.ofFn_add, List.append_assoc]
    rfl
  have align := moved_wires C xs extra j.val
  rw [hxs, hextra] at align
  change (C'.wires (input X)).getD (moveWire n (C.size+2) j.val) false =
    (C.wires xs).getD j.val false
  rw [hinput]
  exact align

end PEqualNP.SparseDegree

namespace PEqualNP.SparseGirth

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

def padZeros (n extra : Nat) (X : Fin n → Bool) : Fin (n+extra) → Bool :=
  Fin.addCases X (fun _ => false)

@[simp] theorem padZeros_raw {n extra : Nat} (X : Fin n → Bool) (i : Fin n) :
    padZeros n extra X (Fin.castAdd extra i) = X i := Fin.addCases_left i

private def collapseWire (n extra i : Nat) : Nat :=
  if i < n then i else if i < n+extra then n else i-extra

private def collapseGate (n extra : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (collapseWire n extra)⟩

private def collapseCircuit (n extra : Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (collapseGate n extra), 0⟩

private theorem collapse_size (n extra : Nat) (C : Circuit) :
    (collapseCircuit n extra C).size = C.size := by
  simp [Circuit.size, collapseCircuit]

private theorem collapsed_getD (xs tail : List Bool) (extra i : Nat) :
    (xs ++ (false :: tail)).getD (collapseWire xs.length extra i) false =
      (xs ++ (List.replicate extra false ++ (false :: tail))).getD i false := by
  by_cases raw : i < xs.length
  · rw [collapseWire, ite_eq_left raw, List.getD_append _ _ _ _ raw, List.getD_append _ _ _ _ raw]
  · rw [collapseWire, ite_eq_right raw]
    have pastRaw : xs.length ≤ i := by omega
    by_cases padding : i < xs.length+extra
    · have inside : i-xs.length < (List.replicate extra false).length := by
        rw [List.length_replicate]
        omega
      rw [ite_eq_left padding, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
        List.getD_append_right _ _ _ _ pastRaw, List.getD_append _ _ _ _ inside]
      have offset : i-xs.length < extra := by omega
      exact (List.getD_replicate (x := false) (y := false) offset).symm
    · have small : xs.length ≤ i-extra := by omega
      have old : (List.replicate extra false).length ≤ i-xs.length := by
        rw [List.length_replicate]
        omega
      rw [ite_eq_right padding, List.getD_append_right _ _ _ _ small,
        List.getD_append_right _ _ _ _ pastRaw, List.getD_append_right _ _ _ _ old,
        List.length_replicate]
      congr 1
      omega

private def appendGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem aligned_folds (gs : List Gate) (xs tail : List Bool) (extra : Nat) :
    ∃ result : List Bool,
      gs.foldl appendGate (xs ++ (List.replicate extra false ++ (false :: tail))) =
        xs ++ (List.replicate extra false ++ (false :: result)) ∧
      (gs.map (collapseGate xs.length extra)).foldl appendGate (xs ++ (false :: tail)) =
        xs ++ (false :: result) := by
  induction gs generalizing tail with
  | nil => exact ⟨tail,rfl,rfl⟩
  | cons g gs ih =>
    let val := g.op.eval (g.inputs.map fun i =>
      (xs ++ (List.replicate extra false ++ (false :: tail))).getD i false)
    have agree : (collapseGate xs.length extra g).op.eval
        ((collapseGate xs.length extra g).inputs.map
          fun i => (xs ++ (false :: tail)).getD i false) = val := by
      simp only [collapseGate, List.map_map, val]
      congr 2
      exact funext (collapsed_getD xs tail extra)
    obtain ⟨result, old, small⟩ := ih (tail ++ [val])
    refine ⟨result, ?_, ?_⟩
    · simpa only [List.foldl_cons, appendGate, List.append_assoc, List.cons_append, val] using old
    · simpa only [List.map_cons, List.foldl_cons, appendGate, agree, List.append_assoc,
        List.cons_append] using small

private theorem collapsed_wires (C : Circuit) (xs : List Bool) (extra i : Nat) :
    ((collapseCircuit xs.length extra C).wires (xs ++ [false,true])).getD
      (collapseWire xs.length extra i) false =
        (C.wires (xs ++ (List.replicate extra false ++ [false,true]))).getD i false := by
  obtain ⟨result, old, small⟩ := aligned_folds C.gates xs [true] extra
  have old' : C.wires (xs ++ (List.replicate extra false ++ [false,true])) =
      xs ++ (List.replicate extra false ++ (false :: result)) := old
  have small' : (collapseCircuit xs.length extra C).wires (xs ++ [false,true]) =
      xs ++ (false :: result) := small
  rw [small', old']
  exact collapsed_getD xs result extra i

private theorem collapsed_fan (n extra : Nat) {C : Circuit} (fan : FanInTwo C) :
    FanInTwo (collapseCircuit n extra C) := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact ⟨(fan a ha).1, by simpa [collapseGate] using (fan a ha).2⟩

private theorem collapsed_back {n extra : Nat} {C : Circuit} (back : ReadsBack (n+extra+2) C) :
    ReadsBack (n+2) (collapseCircuit n extra C) := by
  intro j hj i hi
  have old : j < C.gates.length := by simpa [collapseCircuit] using hj
  have gate : gateAt (collapseCircuit n extra C) j = collapseGate n extra (gateAt C j) := by
    have hnew : j < (C.gates.map (collapseGate n extra)).length := by simpa using old
    simp only [gateAt, collapseCircuit, List.getD_eq_getElem _ _ hnew,
      List.getD_eq_getElem _ _ old, List.getElem_map]
  rw [gate] at hi
  obtain ⟨other, used, rfl⟩ := List.mem_map.mp hi
  have bound := back j old other used
  unfold collapseWire
  split_ifs <;> omega

theorem specialize_pad_zeros {n extra k : Nat} {C : Circuit}
    (fit : Admissible (n+extra) k C) :
    ∃ D : Circuit, Admissible n k D ∧
      ∃ tapMap : Fin (n+extra+2+C.size) → Fin (n+2+D.size),
        ∀ (X : Fin n → Bool) j,
          (D.wires (input X)).getD (tapMap j).val false =
            (C.wires (input (padZeros n extra X))).getD j.val false := by
  let D := collapseCircuit n extra C
  have size : D.size = C.size := collapse_size _ _ _
  have admissible : Admissible n k D := by
    refine ⟨collapsed_fan _ _ fit.1, collapsed_back fit.2.1, ?_, ?_⟩
    · change 0 < n+2+D.size
      omega
    · exact size.trans_le fit.2.2.2
  let tapMap (j : Fin (n+extra+2+C.size)) : Fin (n+2+D.size) :=
    ⟨collapseWire n extra j.val, by
      have bound := j.isLt
      unfold collapseWire
      split_ifs <;> omega⟩
  refine ⟨D,admissible,tapMap,fun X j => ?_⟩
  have padded : List.ofFn (padZeros n extra X) = List.ofFn X ++ List.replicate extra false := by
    rw [List.ofFn_add]
    change (List.ofFn (fun i : Fin n => padZeros n extra X (Fin.castAdd extra i))) ++
      (List.ofFn (fun i : Fin extra => padZeros n extra X (Fin.natAdd n i))) = _
    simp [padZeros, List.ofFn_const]
  have source : input (padZeros n extra X) =
      List.ofFn X ++ (List.replicate extra false ++ [false,true]) := by
    rw [input, padded, List.append_assoc]
  have agree := collapsed_wires C (List.ofFn X) extra j.val
  rw [List.length_ofFn] at agree
  change (D.wires (input X)).getD (collapseWire n extra j.val) false = _
  rw [source]
  exact agree

end PEqualNP.SparseGirth

namespace PEqualNP.SparseGirth

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs (constSignal wire_prefix)
open PEqualNP.Outside.L_meta_61145
open PEqualNP.SparseDegree (pick pick_true)
open PEqualNP.SparseTriples (image_flags)

variable {v h s n p k : Nat} {E : Fin p → Fin 3 → Fin n}

def guardedSet {T : Type} (A : Sig v) (R : (Fin v → Bool) → Finset T)
    (X : Fin v → Bool) : Finset T := if A X then R X else ∅

def FlagCircuitWithGuard {T : Type} (A : Sig v) (R : (Fin v → Bool) → Finset T)
    (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : T → Fin (v+2+C.size),
    ∃ guard : Fin (v+2+C.size), (∀ X, (C.wires (input X)).getD guard.val false = A X) ∧
      ∀ X t, (C.wires (input X)).getD (tap t).val false = pick R t X

theorem pick_guarded {T : Type} (A : Sig v) (R : (Fin v → Bool) → Finset T) (t : T) :
    pick (guardedSet A R) t = ban A (pick R t) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  cases onGuard : A X <;> simp [pick_true, guardedSet, ban, onGuard]

theorem mode_guarded (E : Fin p → Fin 3 → Fin n) (A : Sig v)
    (R : (Fin v → Bool) → Finset (Fin p)) (a : Gadget E) :
    modeSignal E (pick (guardedSet A R)) a = ban A (modeSignal E (pick R) a) := by
  obtain ⟨i,⟨j,r⟩⟩ := a
  funext X
  apply Bool.eq_iff_iff.mpr
  cases onGuard : A X <;> simp [mode_true, pick_true, guardedSet, ban, onGuard]

private noncomputable def initialStock {T : Type} (A : Sig v)
    (R : (Fin v → Bool) → Finset T) : Set (Sig v) :=
  (Set.range (pick R) ∪ {constSignal false}) ∪ {A}

private theorem seed_guarded {T : Type} {A : Sig v} {R : (Fin v → Bool) → Finset T}
    {C : Circuit} (ok : Admissible v k C) (tap : T → Fin (v+2+C.size))
    (guard : Fin (v+2+C.size)) (evalGuard : ∀ X, (C.wires (input X)).getD guard.val false = A X)
    (eval : ∀ X t, (C.wires (input X)).getD (tap t).val false = pick R t X) :
    Scheduled v C.size (initialStock A R) := by
  refine ⟨C.gates,rfl,ok.2.1,ok.1,?_⟩
  intro f hf
  rcases hf with (⟨t,rfl⟩ | constant) | guarded
  · exact ⟨(tap t).val,(tap t).isLt,fun X => eval X t⟩
  · obtain rfl := Set.mem_singleton_iff.mp constant
    refine ⟨v,by omega,fun X => ?_⟩
    change (C.wires (input X)).getD v false = false
    rw [wire_prefix _ _ (by simp [input])]
    simp [input]
  · obtain rfl := Set.mem_singleton_iff.mp guarded
    exact ⟨guard.val,guard.isLt,evalGuard⟩

private theorem passive_gate (A B : Sig v) : ban A (bnt B) = ban A (bnt (ban A B)) := by
  funext X
  cases a : A X <;> cases b : B X <;> simp [ban,bnt,a,b]

private theorem gadget_card (E : Fin p → Fin 3 → Fin n) :
    Fintype.card (Gadget E) = 3*p := by
  have each (i : Fin 3) : Fintype.card (Position E i) = p := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (positions E i)
  simp [Gadget, Fintype.card_sigma, each, Nat.mul_comm]

theorem high_girth_flags_guarded (hs : 0 < s) (K : Switch h s) (A : Sig v)
    (R : (Fin v → Bool) → Finset (Fin p)) (fit : FlagCircuitWithGuard A R k) :
    FlagCircuitWithGuard A (guardedSet A (liftedFlags (E := E) hs K R)) (k+10*p) := by
  classical
  obtain ⟨C,ok,tap,cguard,evalGuard,eval⟩ := fit
  let stock := initialStock A R
  let Q := guardedSet A R
  let guardedRows := Set.range (pick Q)
  let active := modeSignal E (pick Q)
  let modes := Set.range active ∪ Set.range (fun a => bnt (active a))
  let passive := Set.range (fun a => ban A (bnt (active a)))
  have inGuard : A ∈ stock := Or.inr rfl
  have inFalse : constSignal (v := v) false ∈ stock := Or.inl (Or.inr rfl)
  have guardRows : Build stock guardedRows p := by
    refine relax (finG (pick Q) 1 (fun r => ?_)) le_rfl le_rfl (by omega)
    change Build stock {pick (guardedSet A R) r} 1
    rw [pick_guarded]
    exact andG inGuard (Or.inl (Or.inl ⟨r,rfl⟩))
  have scan : Build (stock ∪ guardedRows) modes (6*p) :=
    mode_plan E (pick Q) (fun r => Or.inr ⟨r,rfl⟩) (Or.inl inFalse)
  have guardPassive : Build (stock ∪ (guardedRows ∪ modes)) passive (3*p) := by
    refine relax (image_flags (fun a => ban A (bnt (active a))) 1 (fun a => ?_))
      le_rfl le_rfl ?_
    · exact andG (Or.inl inGuard) (Or.inr (Or.inr (Or.inr ⟨a,rfl⟩)))
    · simpa only [gadget_card E, Nat.mul_one] using (le_rfl : 3*p ≤ 3*p)
  have plan : Build stock ((guardedRows ∪ modes) ∪ passive) (10*p) :=
    relax (seq (seq guardRows scan) guardPassive) le_rfl le_rfl (by omega)
  obtain ⟨cost,hcost,gs,hgs,back,fan,signals⟩ :=
    plan.run (seed_guarded ok tap cguard evalGuard eval) le_rfl
  let D : Circuit := ⟨gs,0⟩
  have hsize : D.size = C.size+cost := hgs
  have admission : Admissible v (k+10*p) D := by
    have hk := ok.2.2.2
    exact ⟨fan,back,by change 0 < v+2+D.size; omega,by omega⟩
  have allFlags (t : Triple) :
      pick (guardedSet A (liftedFlags (E := E) hs K R)) t ∈
        stock ∪ ((guardedRows ∪ modes) ∪ passive) := by
    by_cases onBoard : t ∈ boardOf (encodeEmb (E := E) hs K)
    · obtain ⟨tag,_,rfl⟩ := Finset.mem_map.mp onBoard
      rcases tag with ⟨a,u⟩ | r
      · change pick (guardedSet A (liftedFlags (E := E) hs K R)) (piece hs K a u) ∈ _
        rw [pick_guarded]
        unfold liftedFlags
        rw [flag_lifted_piece]
        cases phase : switchPhase K u
        · change ban A (bnt (modeSignal E (pick R) a)) ∈ _
          rw [passive_gate, ← mode_guarded]
          exact Or.inr (Or.inr ⟨a,rfl⟩)
        · change ban A (modeSignal E (pick R) a) ∈ _
          rw [← mode_guarded]
          exact Or.inr (Or.inl (Or.inr (Or.inl ⟨a,rfl⟩)))
      · change pick (guardedSet A (liftedFlags (E := E) hs K R)) (diagonal n r) ∈ _
        rw [pick_guarded]
        unfold liftedFlags
        rw [flag_lifted_diag, ← pick_guarded]
        exact Or.inr (Or.inl (Or.inl ⟨r,rfl⟩))
    · rw [pick_guarded]
      unfold liftedFlags
      rw [flag_lifted_outside hs K R _ t onBoard]
      have zero : ban A (fun _ => false) = constSignal false := by
        funext X
        exact Bool.and_false _
      rw [zero]
      exact Or.inl inFalse
  obtain ⟨guard,hguard,eGuard⟩ := signals A (Or.inl inGuard)
  choose wire hwire hw using fun t => signals _ (allFlags t)
  exact ⟨D,admission,fun t => ⟨wire t,by have := hwire t; omega⟩,
    ⟨guard,by omega⟩,eGuard,fun X t => hw t X⟩

end PEqualNP.SparseGirth

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples
open PEqualNP.Outside.L_meta_61145 (Switch Old RouteValid readBoard)
open PEqualNP.SparseDegree (count width enum E menu toIndex fromIndex
  mem_toIndex from_to old_iff pick pick_true FlagCircuit)
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input Sig)

variable {v m k h s : Nat} {len : Fin m → Nat}

theorem lifted_flags_solves_at (hs : 0 < s) (K : Switch h s)
    {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    {W : Finset (PEqualNP.SparseTriples.Triple v len)}
    (R : (Fin v → Bool) → Finset (Fin (count U F)))
    (ok : Solves U F X Y W) (read : R X = toIndex U F W) :
    GirthSolves hs K U F X Y (liftedFlags (E := E U F) hs K R X) := by
  have old : Old (E U F) (menu X) (R X) := by
    apply (old_iff U F X _).mpr
    rw [read,from_to U F W ok.1]
    exact ok.2.1
  let mode := fun a => modeSignal (E U F) (pick R) a X
  have route : RouteValid (E U F) (menu X) (R X) mode :=
    mode_valid (E U F) (pick R) (menu X) (R X) old X (fun r => pick_true R r X)
  refine ⟨⟨lifted_subset_board hs K _ mode,lifted_board_valid hs K route⟩,fun i => ?_⟩
  rw [bitTriple_mem_iff,decoded]
  change _ ↔ cycleTrip F (.inl i) true ∈ fromIndex U F
    (readBoard (width v len) (count U F) (lifted hs K (R X) mode))
  rw [lifted_read,read,from_to U F W ok.1]
  exact ok.2.2 i

def GirthListOn (hs : 0 < s) (K : Switch h s) (U : Finset (Fin v)) (F : Formula v m len)
    (P : Set (Fin v → Bool)) (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : GirthRow hs K U F → Fin (v+2+C.size),
    ∀ X ∈ P, ∃ W, GirthSolves hs K U F X (f X) W ∧
      ∀ t, (C.wires (input X)).getD (tap t).val false = true ↔ t.val ∈ W

theorem girth_to_bits_on {hs : 0 < s} {K : Switch h s} {U : Finset (Fin v)}
    {F : Formula v m len} {P : Set (Fin v → Bool)} {f : (Fin v → Bool) → Fin v → Bool}
    (fit : GirthListOn hs K U F P f k) :
    SelectorOn P f k := by
  obtain ⟨C,ok,tap,eval⟩ := fit
  let bit (i : Fin v) : GirthRow hs K U F := ⟨bitTriple U F i,bitTriple_mem hs K U F i⟩
  refine ⟨C,ok,fun i => tap (bit i),fun X hx i => ?_⟩
  obtain ⟨W,sol,wires⟩ := eval X hx
  exact Bool.eq_iff_iff.mpr ((wires (bit i)).trans (sol.2 i).symm)

private theorem enum_flag {C : Circuit} (U : Finset (Fin v)) (F : Formula v m len)
    (tap : PEqualNP.SparseTriples.Triple v len → Fin (v+2+C.size))
    (X : Fin v → Bool) (r : Fin (count U F)) :
    (C.wires (input X)).getD (tap (enum U F r).val).val false =
      pick (fun X => toIndex U F (WireList C tap X)) r X := by
  apply Bool.eq_iff_iff.mpr
  rw [pick_true,mem_toIndex,mem_wireList]

theorem bits_to_girth_on (hs : 0 < s) (K : Switch h s) {U : Finset (Fin v)}
    {F : Formula v m len} {P : Set (Fin v → Bool)} {f : (Fin v → Bool) → Fin v → Bool}
    (sat : ∀ X ∈ P, Satisfies U F X (f X)) (fit : SelectorOn P f k) :
    GirthListOn hs K U F P f (k+42*slots v len) := by
  obtain ⟨C,ok,tap,valid⟩ := bits_to_sparse_on sat fit
  let R (X : Fin v → Bool) := toIndex U F (WireList C tap X)
  have flags : FlagCircuit R (k+6*slots v len) :=
    ⟨C,ok,fun r => tap (enum U F r).val,enum_flag U F tap⟩
  obtain ⟨D,⟨fd,bd,od,sd⟩,wired,eval⟩ := high_girth_flags (E := E U F) hs K R flags
  have bound : count U F ≤ 6*slots v len := PEqualNP.SparseTriples.board_card U F
  refine ⟨D,⟨fd,bd,od,by omega⟩,fun t => wired t.val,fun X hx => ?_⟩
  refine ⟨liftedFlags (E := E U F) hs K R X,lifted_flags_solves_at hs K R (valid X hx) rfl,fun t => ?_⟩
  rw [eval X]
  exact pick_true _ _ _

/-- One circuit supplies a guard and the selector on inputs passing the guard. -/
def SelectorWithGuard (A : Sig v) (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : Fin v → Fin (v+2+C.size),
    ∃ guard : Fin (v+2+C.size),
      (∀ X, (C.wires (input X)).getD guard.val false = A X) ∧
      ∀ X, A X = true → ∀ i, (C.wires (input X)).getD (tap i).val false = f X i

def GuardedGirthList (hs : 0 < s) (K : Switch h s) (U : Finset (Fin v)) (F : Formula v m len)
    (A : Sig v) (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : GirthRow hs K U F → Fin (v+2+C.size),
    ∃ guard : Fin (v+2+C.size), (∀ X, (C.wires (input X)).getD guard.val false = A X) ∧
      ∀ X, ∃ W, (if A X then GirthSolves hs K U F X (f X) W else W = ∅) ∧
        ∀ t, (C.wires (input X)).getD (tap t).val false = true ↔ t.val ∈ W

theorem guarded_bits_to_girth (hs : 0 < s) (K : Switch h s) {U : Finset (Fin v)}
    {F : Formula v m len} {A : Sig v} {f : (Fin v → Bool) → Fin v → Bool}
    (sat : ∀ X, A X = true → Satisfies U F X (f X)) (fit : SelectorWithGuard A f k) :
    GuardedGirthList hs K U F A f (k+66*slots v len) := by
  obtain ⟨C,ok,bits,guard,evalG,evalB⟩ := fit
  let g (X : Fin v → Bool) (i : Fin v) := (C.wires (input X)).getD (bits i).val false
  obtain ⟨C',ok',tap,keep,keepA,cover⟩ :=
    compile_sparse_on ok U F g A bits guard (fun _ _ => rfl) evalG
  let R (X : Fin v → Bool) := toIndex U F (WireList C' tap X)
  have flag : FlagCircuitWithGuard A R (k+6*slots v len) :=
    ⟨C',ok',fun r => tap (enum U F r).val,keep,keepA,enum_flag U F tap⟩
  obtain ⟨D,⟨fd,bd,od,sd⟩,wired,check,checkA,eval⟩ :=
    high_girth_flags_guarded (E := E U F) hs K A R flag
  have bound : count U F ≤ 6*slots v len := PEqualNP.SparseTriples.board_card U F
  refine ⟨D,⟨fd,bd,od,by omega⟩,fun t => wired t.val,check,checkA,fun X => ?_⟩
  refine ⟨guardedSet A (liftedFlags (E := E U F) hs K R) X,?_ ,fun t => ?_⟩
  · cases enabled : A X
    · simp [guardedSet,enabled]
    · have eq : g X = f X := funext (evalB X enabled)
      have okX := cover X (eq.symm ▸ sat X enabled)
      have lifted := lifted_flags_solves_at hs K R okX rfl
      simpa only [eq,guardedSet,enabled,Bool.true_eq,ite_true] using lifted
  · rw [eval X]
    exact pick_true _ _ _

theorem guarded_girth_read (hs : 0 < s) (K : Switch h s) {U : Finset (Fin v)}
    {F : Formula v m len} {A : Sig v} {f : (Fin v → Bool) → Fin v → Bool}
    (fit : GuardedGirthList hs K U F A f k) :
    ∃ C : Circuit, Admissible v k C ∧ ∃ bits : Fin v → Fin (v+2+C.size),
      ∃ guard : Fin (v+2+C.size),
        (∀ X, (C.wires (input X)).getD guard.val false = A X) ∧
        ∀ X i, (C.wires (input X)).getD (bits i).val false = (A X && f X i) := by
  obtain ⟨C,ok,tap,guard,evalG,eval⟩ := fit
  let bit (i : Fin v) : GirthRow hs K U F := ⟨bitTriple U F i,bitTriple_mem hs K U F i⟩
  refine ⟨C,ok,fun i => tap (bit i),guard,evalG,fun X i => ?_⟩
  obtain ⟨W,valid,flags⟩ := eval X
  apply Bool.eq_iff_iff.mpr
  cases enabled : A X
  · have empty : W = ∅ := by simpa [enabled] using valid
    rw [flags (bit i),empty]
    simp
  · have sol : GirthSolves hs K U F X (f X) W := by simpa [enabled] using valid
    simpa only [Bool.true_and] using (flags (bit i)).trans (sol.2 i).symm

end PEqualNP.SparseGirth

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples (Formula Slot Middle slots occurrences)
open PEqualNP.SparseDegree (middleEmbed width count E menu)
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135.Compiler (Sig input)
open PEqualNP.Outside.L_meta_61135.Inputs (wire_prefix)
open PEqualNP.Outside.L_meta_61145

variable {h s v m : Nat} {len : Fin m → Nat}

private theorem requested_row {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {X : Fin v → Bool} {W : Finset Triple}
    (cover : GirthCover hs K U F X W) (j : Fin (width v len))
    (required : j ∈ menu (len := len) X 1) : ∃ t ∈ W, t 1 = j.val := by
  classical
  have active : IsActive (3*s*count U F) (menu (len := len) X) 1 j.val :=
    Or.inl ⟨j,required,rfl⟩
  have card := cover.2 1 j.val
  rw [ite_eq_left active] at card
  let filtered := @Finset.filter Triple (fun t => t 1 = j.val)
    (fun _ => Classical.propDecidable _) W
  change filtered.card = 1 at card
  have someRow : filtered.Nonempty := by
    apply Finset.card_pos.mp
    rw [card]
    decide
  obtain ⟨t,ht⟩ := someRow
  have both := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp ht
  exact ⟨t,both.1,both.2⟩

theorem read_guard (hs : 0 < s) (K : Switch h s) (A : Sig v)
    {U : Finset (Fin v)} {F : Formula v m len} {C : Circuit}
    (nonempty : 0 < slots v len) (tap : GirthRow hs K U F → Fin (v+2+C.size))
    (rules : ∀ X : Fin v → Bool, ∃ W : Finset Triple,
      (if A X then GirthCover hs K U F X W else W = ∅) ∧
      ∀ t : GirthRow hs K U F, (C.wires (input X)).getD (tap t).val false = true ↔ t.val ∈ W) :
    ∃ guard : Fin (v+2+C.size), ∀ X : Fin v → Bool,
      (C.wires (input X)).getD guard.val false = A X := by
  classical
  by_cases hit : ∃ X, A X = true
  · obtain ⟨X₀,on₀⟩ := hit
    have slotCard : Fintype.card (Slot v len) = slots v len := by
      simp [Slot, slots, occurrences]
    have hasSlot : Nonempty (Slot v len) := Fintype.card_pos_iff.mp (slotCard.symm ▸ nonempty)
    let b : Middle v len := Sum.inl (Classical.choice hasSlot)
    let j := middleEmbed v len b
    have requested (X : Fin v → Bool) : j ∈ menu (len := len) X 1 := by
      change j ∈ Finset.univ.image (middleEmbed v len)
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
    obtain ⟨W₀,rule₀,_⟩ := rules X₀
    have cover₀ : GirthCover hs K U F X₀ W₀ := by simpa only [ite_eq_left on₀] using rule₀
    obtain ⟨t₀,ht₀,hj₀⟩ := requested_row cover₀ j (requested X₀)
    let r₀ : GirthRow hs K U F := ⟨t₀,cover₀.1 ht₀⟩
    have degree := (girth_board_properties (E := E U F) hs K).2.2.2 1 j.val
    rw [ite_eq_left j.isLt] at degree
    let filtered := @Finset.filter Triple (fun t => t 1 = j.val)
      (fun _ => Classical.propDecidable _) (girthBoard hs K U F)
    have bounded : filtered.card ≤ 1 := degree
    have inFiber {t : Triple} (ht : t ∈ girthBoard hs K U F) (hj : t 1 = j.val) : t ∈ filtered :=
      (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨ht,hj⟩
    have equal {t : Triple} (ht : t ∈ girthBoard hs K U F) (hj : t 1 = j.val) : t = t₀ :=
      Finset.card_le_one.mp bounded t (inFiber ht hj) t₀ (inFiber (cover₀.1 ht₀) hj₀)
    refine ⟨tap r₀,fun X => ?_⟩
    obtain ⟨W,rule,wires⟩ := rules X
    apply Bool.eq_iff_iff.mpr
    rw [wires r₀]
    cases on : A X with
    | false =>
      have empty : W = ∅ := by simpa only [on, Bool.false_eq_true, ite_false] using rule
      simp [empty]
    | true =>
      have cover : GirthCover hs K U F X W := by simpa only [ite_eq_left on] using rule
      obtain ⟨t,ht,hj⟩ := requested_row cover j (requested X)
      have same := equal (cover.1 ht) hj
      change t₀ ∈ W ↔ true = true
      exact iff_of_true (same ▸ ht) rfl
  · refine ⟨⟨v,by omega⟩,fun X => ?_⟩
    have off : A X = false := by
      cases on : A X with
      | false => rfl
      | true => exact (hit ⟨X,on⟩).elim
    rw [off]
    change (C.wires (input X)).getD v false = false
    rw [wire_prefix _ _ (by simp [input])]
    simp [input]

end PEqualNP.SparseGirth

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples
open PEqualNP.Outside.L_meta_61145 (Switch NoShort switch_exists)
open PEqualNP.Outside.L_meta_61135.Compiler (Sig)

variable {v m k h s : Nat} {len : Fin m → Nat}

theorem guarded_girth_to_bits {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len}
    {A : Sig v} {f : (Fin v → Bool) → Fin v → Bool}
    (fit : GuardedGirthList hs K U F A f k) : SelectorWithGuard A f k := by
  obtain ⟨C,ok,bits,guard,enabled,eval⟩ := guarded_girth_read hs K fit
  exact ⟨C,ok,bits,guard,enabled,fun X yes i => by simpa [yes] using eval X i⟩

/--
One fixed board supports any specified domain. With a guard in the input
circuit, every flag can also be made identically false outside the domain.
-/
theorem sparse_high_girth_promises (h : Nat) (hg : 2 ≤ h)
    (U : Finset (Fin v)) (F : Formula v m len) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ (s : Nat) (hs : 0 < s) (K : Switch h s), s ≤ 8*2^h ∧
      (girthBoard hs K U F).card ≤ 6*(6*s+1)*slots v len ∧
      NoShort h (girthBoard hs K U F) ∧
      (∀ i j, ((girthBoard hs K U F).filter (fun t => t i=j)).card ≤ 3) ∧
      (∀ X Y, ((girthBoard hs K U F).powerset.filter (GirthSolves hs K U F X Y)).card =
        if Satisfies U F X Y then 1 else 0) ∧
      (∀ (P : Set (Fin v → Bool)) (f : (Fin v → Bool) → Fin v → Bool),
        (∀ X ∈ P, Satisfies U F X (f X)) → ∀ k,
          (GirthListOn hs K U F P f k → SelectorOn P f k) ∧
          (SelectorOn P f k → GirthListOn hs K U F P f (k+42*slots v len))) ∧
      (∀ (A : Sig v) (f : (Fin v → Bool) → Fin v → Bool),
        (∀ X, A X = true → Satisfies U F X (f X)) → ∀ k,
          (GuardedGirthList hs K U F A f k → SelectorWithGuard A f k) ∧
          (SelectorWithGuard A f k → GuardedGirthList hs K U F A f (k+66*slots v len))) := by
  classical
  obtain ⟨s,hs,cap,⟨K⟩⟩ := switch_exists h hg
  obtain ⟨size,long,_,degree⟩ := sparse_girth_geometry hs K U F
  exact ⟨s,hs,K,cap,size,long,degree,girth_solution_count hs K U F,
    fun _ _ sat _ => ⟨girth_to_bits_on,bits_to_girth_on hs K sat⟩,
    fun _ _ sat _ => ⟨guarded_girth_to_bits,guarded_bits_to_girth hs K sat⟩⟩

end PEqualNP.SparseGirth

namespace PEqualNP.SparseDegree.TraceAccept

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.SparseTriples (Formula Satisfies occurrences)

def lengths (n : Nat) (C : Circuit) (h : Fin (TraceFormula.clauseCount C + 1)) : Nat :=
  Fin.lastCases 1 (TraceFormula.lengths n C) h

@[simp] theorem lengths_castSucc (n : Nat) (C : Circuit) (h : Fin (TraceFormula.clauseCount C)) :
    lengths n C h.castSucc = TraceFormula.lengths n C h := by
  simp [lengths]

@[simp] theorem lengths_last (n : Nat) (C : Circuit) :
    lengths n C (Fin.last (TraceFormula.clauseCount C)) = 1 := by
  simp [lengths]

/-- The Tseitin clauses followed by the unit clause on the designated output. -/
def acceptFormula (n : Nat) (C : Circuit) (out : C.output < n+C.size) :
    Formula (n+C.size) (TraceFormula.clauseCount C+1) (lengths n C) :=
  Fin.lastCases (motive := fun h => Fin (lengths n C h) → Fin (n+C.size) × Bool)
    (fun _ => (⟨C.output,out⟩,true))
    (fun h j => TraceFormula.formula n C h (Fin.cast (lengths_castSucc n C h) j))

@[simp] theorem acceptFormula_castSucc (n : Nat) (C : Circuit) (out : C.output < n+C.size)
    (h : Fin (TraceFormula.clauseCount C)) (j : Fin (lengths n C h.castSucc)) :
    acceptFormula n C out h.castSucc j =
      TraceFormula.formula n C h (Fin.cast (lengths_castSucc n C h) j) := by
  simp [acceptFormula]

@[simp] theorem acceptFormula_last (n : Nat) (C : Circuit) (out : C.output < n+C.size)
    (j : Fin (lengths n C (Fin.last (TraceFormula.clauseCount C)))) :
    acceptFormula n C out (Fin.last (TraceFormula.clauseCount C)) j = (⟨C.output,out⟩,true) := by
  simp [acceptFormula]

theorem occurrences_le (n : Nat) (C : Circuit) : occurrences (lengths n C) ≤ 7*C.size+1 := by
  unfold occurrences
  rw [Fin.sum_univ_castSucc]
  simp only [lengths_castSucc, lengths_last]
  exact Nat.add_le_add_right (TraceFormula.occurrences_le n C) 1

theorem lengths_positive (n : Nat) (C : Circuit) (h : Fin (TraceFormula.clauseCount C+1)) :
    0 < lengths n C h := by
  refine Fin.lastCases (by simp) (fun j => ?_) h
  exact (lengths_castSucc n C j).symm ▸ TraceFormula.lengths_positive n C j

theorem satisfies_old_and_out {n : Nat} {C : Circuit} (out : C.output < n+C.size)
    (X Y : Fin (n+C.size) → Bool) :
    Satisfies (TraceFormula.pins n C) (acceptFormula n C out) X Y ↔
      Satisfies (TraceFormula.pins n C) (TraceFormula.formula n C) X Y ∧ Y ⟨C.output,out⟩ = true := by
  constructor
  · intro sat
    refine ⟨⟨sat.1,fun h => ?_⟩,?_⟩
    · obtain ⟨j,hj⟩ := sat.2 h.castSucc
      exact ⟨Fin.cast (lengths_castSucc n C h) j,by simpa only [acceptFormula_castSucc] using hj⟩
    · obtain ⟨j,hj⟩ := sat.2 (Fin.last (TraceFormula.clauseCount C))
      simpa only [acceptFormula_last] using hj
  · rintro ⟨sat,accept⟩
    refine ⟨sat.1,fun h => Fin.lastCases ?_ (fun j => ?_) h⟩
    · exact ⟨Fin.cast (lengths_last n C).symm 0,by simpa only [acceptFormula_last] using accept⟩
    · obtain ⟨a,ha⟩ := sat.2 j
      exact ⟨Fin.cast (lengths_castSucc n C j).symm a,
        by simpa only [acceptFormula_castSucc, Fin.cast_cast, Fin.cast_eq_self] using ha⟩

theorem satisfies_iff {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (out : C.output < n+C.size) (X Y : Fin (n+C.size) → Bool) :
    Satisfies (TraceFormula.pins n C) (acceptFormula n C out) X Y ↔
      traceSelector n C X ⟨C.output,out⟩ = true ∧ Y = traceSelector n C X := by
  rw [satisfies_old_and_out]
  constructor
  · rintro ⟨sat,accept⟩
    have eq : Y = traceSelector n C X := TraceFormula.satisfying_trace fan back X Y sat
    exact ⟨eq ▸ accept,eq⟩
  · rintro ⟨accept,rfl⟩
    exact ⟨TraceFormula.satisfies_trace fan back X,accept⟩

theorem output_eq_eval {n : Nat} {C : Circuit} (out : C.output < n+C.size)
    (X : Fin (n+C.size) → Bool) :
    traceSelector n C X ⟨C.output,out⟩ =
      C.eval (List.ofFn fun i : Fin n => X (Fin.castAdd C.size i)) := rfl

theorem unique_of_accept {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (out : C.output < n+C.size) (X : Fin (n+C.size) → Bool)
    (accept : traceSelector n C X ⟨C.output,out⟩ = true) :
    ∃! Y, Satisfies (TraceFormula.pins n C) (acceptFormula n C out) X Y :=
  ⟨traceSelector n C X,(satisfies_iff fan back out X _).mpr ⟨accept,rfl⟩,
    fun Y h => ((satisfies_iff fan back out X Y).mp h).2⟩

theorem unsat_of_reject {n : Nat} {C : Circuit} (fan : FanInTwo C) (back : ReadsBack n C)
    (out : C.output < n+C.size) (X : Fin (n+C.size) → Bool)
    (reject : traceSelector n C X ⟨C.output,out⟩ = false) :
    ¬ ∃ Y, Satisfies (TraceFormula.pins n C) (acceptFormula n C out) X Y := by
  rintro ⟨Y,h⟩
  have yes := ((satisfies_iff fan back out X Y).mp h).1
  simp [reject] at yes

end PEqualNP.SparseDegree.TraceAccept

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples
open PEqualNP.SparseDegree
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_meta_61145 (Switch NoShort)

variable {h s n : Nat} {C : Circuit}

@[simp] theorem trace_output_pad (out : C.output < n+C.size) (X : Fin n → Bool) :
    traceSelector n C (padZeros n C.size X) ⟨C.output,out⟩ = C.eval (List.ofFn X) := by
  simp [TraceAccept.output_eq_eval]

theorem trace_cover_count (hs : 0 < s) (K : Switch h s)
    (fan : FanInTwo C) (back : ReadsBack n C) (out : C.output < n+C.size) (X : Fin n → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let U := TraceFormula.pins n C
    let F := TraceAccept.acceptFormula n C out
    ((girthBoard hs K U F).powerset.filter (GirthCover hs K U F (padZeros n C.size X))).card =
      if C.eval (List.ofFn X) then 1 else 0 := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let U := TraceFormula.pins n C
  let F := TraceAccept.acceptFormula n C out
  let X' := padZeros n C.size X
  let B := girthBoard hs K U F
  let cover := GirthCover hs K U F X'
  change (B.powerset.filter cover).card = if C.eval (List.ofFn X) then 1 else 0
  by_cases enabled : C.eval (List.ofFn X) = true
  · have pass : traceSelector n C X' ⟨C.output,out⟩ = true := by simpa [X'] using enabled
    have sat : Satisfies U F X' (traceSelector n C X') :=
      (TraceAccept.satisfies_iff fan back out X' _).mpr ⟨pass,rfl⟩
    have trace_unique (Y : Fin (n+C.size) → Bool) (satY : Satisfies U F X' Y) :
        Y = traceSelector n C X' := ((TraceAccept.satisfies_iff fan back out X' Y).mp satY).2
    obtain ⟨W,ok,one⟩ := unique_girth_cover hs K sat trace_unique
    have only : B.powerset.filter cover = {W} := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun z => one Z z.2,fun e => e.symm ▸ ⟨ok.1,ok⟩⟩
    simp [only,enabled]
  · have empty : B.powerset.filter cover = ∅ := by
      ext W
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro ok
      let Y (i : Fin (n+C.size)) : Bool :=
        @decide (bitTriple U F i ∈ W) (Classical.propDecidable _)
      have solv : GirthSolves hs K U F X' Y W :=
        ⟨ok.2,fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)⟩
      have pass := ((TraceAccept.satisfies_iff fan back out X' Y).mp (girth_assignment solv)).1
      exact enabled (by simpa [X'] using pass)
    simp [empty,enabled]

noncomputable def traceOutputRow (hs : 0 < s) (K : Switch h s)
    (n : Nat) (C : Circuit) (out : C.output < n+C.size) :
    GirthRow hs K (TraceFormula.pins n C) (TraceAccept.acceptFormula n C out) :=
  ⟨bitTriple (TraceFormula.pins n C) (TraceAccept.acceptFormula n C out) ⟨C.output,out⟩,
    bitTriple_mem hs K _ _ _⟩

/-- Fixed membership taps on raw inputs. The trace's output row is also a guard tap. -/
def RawTraceFlags (hs : 0 < s) (K : Switch h s) (n : Nat) (C : Circuit)
    (out : C.output < n+C.size) (k : Nat) : Prop :=
  let U := TraceFormula.pins n C
  let F := TraceAccept.acceptFormula n C out
  ∃ D : Circuit, Admissible n k D ∧ ∃ tap : GirthRow hs K U F → Fin (n+2+D.size),
    ∀ X : Fin n → Bool,
      (D.wires (input X)).getD (tap (traceOutputRow hs K n C out)).val false =
        C.eval (List.ofFn X) ∧
      ∃ W, (if C.eval (List.ofFn X) then GirthCover hs K U F (padZeros n C.size X) W else W = ∅) ∧
        ∀ t, (D.wires (input X)).getD (tap t).val false = true ↔ t.val ∈ W

private theorem accept_slots_le (n : Nat) (C : Circuit) :
    slots (n+C.size) (TraceAccept.lengths n C) ≤ n+8*C.size+1 := by
  have cap := TraceAccept.occurrences_le n C
  unfold slots
  omega

theorem trace_guarded_flags (hs : 0 < s) (K : Switch h s)
    (fan : FanInTwo C) (back : ReadsBack n C) (out : C.output < n+C.size) :
    RawTraceFlags hs K n C out (66*n+529*C.size+66) := by
  let U := TraceFormula.pins n C
  let F := TraceAccept.acceptFormula n C out
  let A (X : Fin (n+C.size) → Bool) := traceSelector n C X ⟨C.output,out⟩
  obtain ⟨S,ok,bits,eval⟩ := trace_selector_circuit fan back
  have fit : SelectorWithGuard A (traceSelector n C) C.size :=
    ⟨S,ok,bits,bits ⟨C.output,out⟩,fun X => eval X _,fun X _ => eval X⟩
  have sat (X : Fin (n+C.size) → Bool) (on : A X = true) :
      Satisfies U F X (traceSelector n C X) :=
    (TraceAccept.satisfies_iff fan back out X _).mpr ⟨on,rfl⟩
  obtain ⟨D,okD,taps,_,_,flags⟩ := guarded_bits_to_girth hs K sat fit
  obtain ⟨D₀,⟨f₀,b₀,o₀,s₀⟩,map,wire⟩ := specialize_pad_zeros (n := n) (extra := C.size) okD
  have cap := accept_slots_le n C
  refine ⟨D₀,⟨f₀,b₀,o₀,by omega⟩,map ∘ taps,fun X => ?_⟩
  let X' := padZeros n C.size X
  obtain ⟨W,valid,mem⟩ := flags X'
  have exactFlags (t : GirthRow hs K U F) :
      (D₀.wires (input X)).getD (map (taps t)).val false = true ↔ t.val ∈ W := by
    rw [wire X (taps t)]
    exact mem t
  have valid' : if C.eval (List.ofFn X) then GirthSolves hs K U F X' (traceSelector n C X') W
      else W = ∅ := by simpa only [A,X',trace_output_pad] using valid
  cases enabled : C.eval (List.ofFn X) with
  | false =>
    have empty : W = ∅ := by simpa [enabled] using valid'
    refine ⟨?_,W,by simp [empty],exactFlags⟩
    apply Bool.eq_iff_iff.mpr
    change (D₀.wires (input X)).getD (map (taps _)).val false = true ↔ false = true
    rw [exactFlags (traceOutputRow hs K n C out),empty]
    simp
  | true =>
    have sol : GirthSolves hs K U F X' (traceSelector n C X') W := by
      simpa [enabled] using valid'
    refine ⟨?_,W,sol.1,exactFlags⟩
    have pass : traceSelector n C X' ⟨C.output,out⟩ = true := by simpa [X'] using enabled
    exact (exactFlags (traceOutputRow hs K n C out)).mpr ((sol.2 _).mp pass)

/-- Accepting raw inputs have one cover, and rejecting inputs have no cover and zero flags. -/
theorem trace_guarded_logarithmic_girth (fan : FanInTwo C) (back : ReadsBack n C)
    (out : C.output < n+C.size) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let N := max 4 (n+8*C.size+1)
    let U := TraceFormula.pins n C
    let F := TraceAccept.acceptFormula n C out
    ∃ (s : Nat) (hs : 0 < s) (K : Switch (Nat.log2 N) s),
      let B := girthBoard hs K U F
      B.card ≤ 294*N*N ∧ NoShort (Nat.log2 N) B ∧
      (∀ i j, (B.filter (fun t => t i = j)).card ≤ 3) ∧
      (∀ X : Fin n → Bool,
        (B.powerset.filter (GirthCover hs K U F (padZeros n C.size X))).card =
          if C.eval (List.ofFn X) then 1 else 0) ∧
      RawTraceFlags hs K n C out (66*n+529*C.size+66) := by
  classical
  let N := max 4 (n+8*C.size+1)
  have enough : 4 ≤ N := le_max_left _ _
  have positive : N ≠ 0 := by omega
  have log : 2 ≤ Nat.log2 N := (Nat.le_log2 positive).mpr enough
  obtain ⟨s,hs,cap,⟨K⟩⟩ := PEqualNP.Outside.L_meta_61145.switch_exists (Nat.log2 N) log
  obtain ⟨size,long,_,degree⟩ := sparse_girth_geometry hs K
    (TraceFormula.pins n C) (TraceAccept.acceptFormula n C out)
  have slotsN : slots (n+C.size) (TraceAccept.lengths n C) ≤ N :=
    (accept_slots_le n C).trans (le_max_right _ _)
  have cap' : s ≤ 8*N := cap.trans (Nat.mul_le_mul_left _ (Nat.log2_self_le positive))
  have coeff : 6*(6*s+1) ≤ 294*N := by omega
  have card := size.trans ((Nat.mul_le_mul_left _ slotsN).trans (Nat.mul_le_mul_right N coeff))
  exact ⟨s,hs,K,card,long,degree,trace_cover_count hs K fan back out,
    trace_guarded_flags hs K fan back out⟩

end PEqualNP.SparseGirth

#print axioms PEqualNP.SparseTriples.bits_to_sparse_on
#print axioms PEqualNP.SparseDegree.TraceAccept.satisfies_iff
#print axioms PEqualNP.SparseGirth.bits_to_girth_on
#print axioms PEqualNP.SparseGirth.girth_to_bits_on
#print axioms PEqualNP.SparseGirth.high_girth_flags_guarded
#print axioms PEqualNP.SparseGirth.guarded_bits_to_girth
#print axioms PEqualNP.SparseGirth.guarded_girth_read
#print axioms PEqualNP.SparseGirth.read_guard
#print axioms PEqualNP.SparseGirth.sparse_high_girth_promises
#print axioms PEqualNP.SparseGirth.trace_cover_count
#print axioms PEqualNP.SparseGirth.trace_guarded_logarithmic_girth
