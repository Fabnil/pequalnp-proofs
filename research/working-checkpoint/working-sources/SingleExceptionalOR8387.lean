import PEqualNP.Defs.TopForm

namespace PEqualNP.Outside.L_meta_8387

open PEqualNP.TopForm

/-- Two oriented residual edges with one common anchor cannot both be required
of a conjunction of homogeneous clauses of the indicated shape. -/
theorem anchored_residual_card_le_one {κ : Type*} {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (noFour : NoFourCycle G)
    (color : Fin n → Bool) (bipartite : ∀ u v, G.Adj u v → color u ≠ color v)
    (edges : Finset (Sym2 (Fin n))) (sub : edges ⊆ G.edgeFinset)
    (anchor : Fin n) (clause : κ → Finset (Fin n))
    (shape : ∀ i, (clause i).card ≤ 1 ∨
      ∃ z : Fin n, ∀ w ∈ clause i, (G.deleteEdges ↑edges).Adj w z)
    (hits : ∀ u v : Fin n, s(u, v) ∈ edges →
      ∀ i, u ∈ clause i ∨ v ∈ clause i)
    (oriented : ∀ e ∈ edges, ∃ p b : Fin n, e = s(p, b) ∧
      (G.deleteEdges ↑edges).Adj p anchor ∧
      ∀ W : Finset (Fin n), p ∈ W →
        (∀ u ∈ W, ∀ v ∈ W, ¬G.Adj u v) → ∃ i, Disjoint (clause i) W) :
    edges.card ≤ 1 := by
  classical
  have common (p r : Fin n) (hne : p ≠ r) {a b : Fin n}
      (ha : G.Adj p a ∧ G.Adj r a) (hb : G.Adj p b ∧ G.Adj r b) : a = b :=
    Finset.card_le_one.mp (noFour p r hne) a (by simpa) b (by simpa)
  have colorSame {a b z : Fin n} (ha : G.Adj a z) (hb : G.Adj b z) : color a = color b := by
    have aOpp := bipartite a z ha
    have bOpp := bipartite b z hb
    cases ca : color a <;> cases cb : color b <;> cases cz : color z <;>
      simp [ca, cb, cz] at aOpp bOpp ⊢
  have edgeAdj {a b : Fin n} (he : s(a, b) ∈ edges) : G.Adj a b :=
    G.mem_edgeFinset.mp (sub he)
  have oldAdj {a b : Fin n} (h : (G.deleteEdges ↑edges).Adj a b) : G.Adj a b := h.1
  have oldExcludes {a b : Fin n} (h : (G.deleteEdges ↑edges).Adj a b)
      (he : s(a, b) ∈ edges) : False := by
    apply h.2
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨he, h.1.ne⟩
  have mono (i : κ) {u v : Fin n} (hu : u ∈ clause i) (hv : v ∈ clause i) :
      color u = color v := by
    rcases shape i with small | ⟨z, hz⟩
    · exact congrArg color (Finset.card_le_one.mp small u hu v hv)
    · exact colorSame (oldAdj (hz _ hu)) (oldAdj (hz _ hv))
  apply Finset.card_le_one.mpr
  intro e he f hf
  obtain ⟨p, b, rfl, hp, reject⟩ := oriented e he
  obtain ⟨r, d, rfl, hr, _⟩ := oriented f hf
  by_cases pr : p = r
  · subst r
    by_cases bd : b = d
    · subst d
      rfl
    obtain ⟨i, avoid⟩ := reject {p} (by simp) (by
      intro u hu v hv
      simp only [Finset.mem_singleton] at hu hv
      rw [hu, hv]
      exact G.irrefl)
    have miss : p ∉ clause i := fun mem => Finset.disjoint_left.mp avoid mem (by simp)
    have hb := (hits p b he i).resolve_left miss
    have hd := (hits p d hf i).resolve_left miss
    rcases shape i with small | ⟨z, old⟩
    · exact (bd (Finset.card_le_one.mp small b hb d hd)).elim
    · have eq := common b d bd ⟨(edgeAdj he).symm, (edgeAdj hf).symm⟩
        ⟨oldAdj (old b hb), oldAdj (old d hd)⟩
      have remaining : (G.deleteEdges ↑edges).Adj b p := eq.symm ▸ old b hb
      have removed : s(b, p) ∈ edges := by rwa [Sym2.eq_swap]
      exact (oldExcludes remaining removed).elim
  · have cross : ¬ G.Adj p d := by
      intro adj
      have eq := common p r pr ⟨oldAdj hp, oldAdj hr⟩ ⟨adj, edgeAdj hf⟩
      exact oldExcludes (eq ▸ hr) hf
    obtain ⟨i, avoid⟩ := reject {p, d} (by simp) (by
      intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact G.irrefl
      · exact cross
      · exact fun h => cross h.symm
      · exact G.irrefl)
    have missP : p ∉ clause i := fun mem => Finset.disjoint_left.mp avoid mem (by simp)
    have missD : d ∉ clause i := fun mem => Finset.disjoint_left.mp avoid mem (by simp)
    have hb := (hits p b he i).resolve_left missP
    have hR := (hits r d hf i).resolve_right missD
    have col := (colorSame (oldAdj hp) (oldAdj hr)).trans (mono i hR hb)
    exact (bipartite p b (edgeAdj he) col).elim

#print axioms anchored_residual_card_le_one

end PEqualNP.Outside.L_meta_8387
