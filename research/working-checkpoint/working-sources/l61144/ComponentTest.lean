import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Hall
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61144.Existence

open scoped BigOperators ENat

abbrev V (n : Nat) := Fin n ⊕ Fin n

def Bip {n : Nat} (G : SimpleGraph (V n)) : Prop :=
  ∀ {u v}, G.Adj u v →
    (∃ a b, u = Sum.inl a ∧ v = Sum.inr b) ∨ (∃ a b, u = Sum.inr b ∧ v = Sum.inl a)

def Cap {n : Nat} (G : SimpleGraph (V n)) : Prop :=
  ∀ x, (G.neighborSet x).ncard ≤ 3

end PEqualNP.Outside.L_meta_61144.Existence


namespace PEqualNP.Outside.L_meta_61144.Colors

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

end PEqualNP.Outside.L_meta_61144.Colors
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
