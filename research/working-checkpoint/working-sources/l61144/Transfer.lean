namespace PEqualNP.Outside.L_meta_61144.Transfer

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

end PEqualNP.Outside.L_meta_61144.Transfer
