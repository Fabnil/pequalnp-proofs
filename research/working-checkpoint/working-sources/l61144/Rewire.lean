import Mathlib.Combinatorics.SimpleGraph.Girth

open scoped ENat
open SimpleGraph

namespace PEqualNP.Outside.L_meta_61144.Rewire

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

end PEqualNP.Outside.L_meta_61144.Rewire
