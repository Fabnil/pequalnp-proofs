namespace PEqualNP.Outside.L_meta_61144.Component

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

end PEqualNP.Outside.L_meta_61144.Component
