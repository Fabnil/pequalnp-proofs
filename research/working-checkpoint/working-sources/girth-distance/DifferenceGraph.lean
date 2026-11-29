import GirthBase

namespace PEqualNP.GirthDistance

open PEqualNP.Outside.L_meta_61145 (Triple NoShort Menu BoardValid)
open scoped symmDiff

abbrev Diff (W Z : Finset Triple) := ↥(W \ Z) ⊕ ↥(Z \ W)

def row (W Z : Finset Triple) : Diff W Z ↪ Triple :=
  ⟨Sum.elim Subtype.val Subtype.val,by
    rintro (w|z) (w'|z') eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · change w.val = z'.val at eq
      exact False.elim ((Finset.mem_sdiff.mp w.property).2
        (eq.symm ▸ (Finset.mem_sdiff.mp z'.property).1))
    · change z.val = w'.val at eq
      exact False.elim ((Finset.mem_sdiff.mp z.property).2
        (eq.symm ▸ (Finset.mem_sdiff.mp w'.property).1))
    · exact congrArg Sum.inr (Subtype.ext eq)⟩

theorem row_mem {B W Z : Finset Triple} (subW : W ⊆ B) (subZ : Z ⊆ B) (v : Diff W Z) :
    row W Z v ∈ B := by
  rcases v with w | z
  · exact subW (Finset.mem_sdiff.mp w.property).1
  · exact subZ (Finset.mem_sdiff.mp z.property).1

theorem diff_nonempty_iff (W Z : Finset Triple) : Nonempty (Diff W Z) ↔ W ≠ Z := by
  constructor
  · rintro ⟨v⟩ rfl
    rcases v with w | z
    · exact (Finset.mem_sdiff.mp w.property).2 (Finset.mem_sdiff.mp w.property).1
    · exact (Finset.mem_sdiff.mp z.property).2 (Finset.mem_sdiff.mp z.property).1
  · intro ne
    obtain ⟨t,ht⟩ := Finset.symmDiff_nonempty.mpr ne
    rcases Finset.mem_symmDiff.mp ht with h | h
    · exact ⟨Sum.inl ⟨t,Finset.mem_sdiff.mpr h⟩⟩
    · exact ⟨Sum.inr ⟨t,Finset.mem_sdiff.mpr h⟩⟩

theorem card_diff (W Z : Finset Triple) : Fintype.card (Diff W Z) = (W ∆ Z).card := by
  simp only [Diff,Fintype.card_sum,Fintype.card_coe,Finset.symmDiff_def]
  rw [Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun t hw hz =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mp hz).1)

def graph (W Z : Finset Triple) : SimpleGraph (Diff W Z) where
  Adj u v :=
    match u,v with
    | Sum.inl w, Sum.inr z => ∃ i : Fin 3, w.val i = z.val i
    | Sum.inr z, Sum.inl w => ∃ i : Fin 3, z.val i = w.val i
    | _,_ => False
  symm := ⟨by
    rintro (u|u) (v|v) e
    · exact e
    · obtain ⟨i,hi⟩ := e
      exact ⟨i,hi.symm⟩
    · obtain ⟨i,hi⟩ := e
      exact ⟨i,hi.symm⟩
    · exact e⟩
  loopless := ⟨by
    rintro (u|u) e <;> exact e⟩

def Shares (W Z : Finset Triple) (u v : Diff W Z) (a : Fin 3 × Nat) : Prop :=
  row W Z u a.1 = a.2 ∧ row W Z v a.1 = a.2

theorem adj_shared {W Z : Finset Triple} {u v : Diff W Z} (adj : (graph W Z).Adj u v) :
    ∃ a, Shares W Z u v a := by
  cases u <;> cases v
  · exact False.elim adj
  · obtain ⟨i,eq⟩ := adj
    exact ⟨(i,_),rfl,eq.symm⟩
  · obtain ⟨i,eq⟩ := adj
    exact ⟨(i,_),rfl,eq.symm⟩
  · exact False.elim adj

private theorem edge_sides {W Z : Finset Triple} {u v : Diff W Z} (adj : (graph W Z).Adj u v) :
    (∃ (w : ↥(W \ Z)) (z : ↥(Z \ W)), u = Sum.inl w ∧ v = Sum.inr z) ∨
    (∃ (w : ↥(W \ Z)) (z : ↥(Z \ W)), u = Sum.inr z ∧ v = Sum.inl w) := by
  cases u <;> cases v
  · exact False.elim adj
  · exact Or.inl ⟨_,_,rfl,rfl⟩
  · exact Or.inr ⟨_,_,rfl,rfl⟩
  · exact False.elim adj

private noncomputable def fiber (W : Finset Triple) (a : Fin 3 × Nat) : Finset Triple :=
  @Finset.filter _ (fun t => t a.1 = a.2) (fun _ => Classical.propDecidable _) W

private theorem mem_fiber {W : Finset Triple} {a : Fin 3 × Nat} {t : Triple} :
    t ∈ fiber W a ↔ t ∈ W ∧ t a.1 = a.2 := by
  exact @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _

private theorem cover_label_unique {n q : Nat} {x : Menu n} {W : Finset Triple}
    (ok : BoardValid q x W) (a : Fin 3 × Nat) {t u : Triple}
    (ht : t ∈ W) (hu : u ∈ W) (atT : t a.1 = a.2) (atU : u a.1 = a.2) : t = u := by
  have count := ok a.1 a.2
  change (fiber W a).card = _ at count
  have small : (fiber W a).card ≤ 1 := by
    split at count <;> omega
  exact Finset.card_le_one.mp small t (mem_fiber.mpr ⟨ht,atT⟩) u (mem_fiber.mpr ⟨hu,atU⟩)

/-- Any coordinate label is shared across at most one unordered pair of difference vertices. -/
theorem shared_edge_unique {n q : Nat} {x : Menu n} {W Z : Finset Triple}
    (okW : BoardValid q x W) (okZ : BoardValid q x Z)
    {u v u' v' : Diff W Z} {a : Fin 3 × Nat}
    (e : (graph W Z).Adj u v) (e' : (graph W Z).Adj u' v')
    (hit : Shares W Z u v a) (hit' : Shares W Z u' v' a) :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  have left {w w' : ↥(W \ Z)} (hw : w.val a.1 = a.2) (hw' : w'.val a.1 = a.2) : w = w' :=
    Subtype.ext (cover_label_unique okW a
      (Finset.mem_sdiff.mp w.property).1 (Finset.mem_sdiff.mp w'.property).1 hw hw')
  have right {z z' : ↥(Z \ W)} (hz : z.val a.1 = a.2) (hz' : z'.val a.1 = a.2) : z = z' :=
    Subtype.ext (cover_label_unique okZ a
      (Finset.mem_sdiff.mp z.property).1 (Finset.mem_sdiff.mp z'.property).1 hz hz')
  rcases edge_sides e with ⟨w,z,rfl,rfl⟩ | ⟨w,z,rfl,rfl⟩
  · rcases edge_sides e' with ⟨w',z',rfl,rfl⟩ | ⟨w',z',rfl,rfl⟩
    · exact Or.inl ⟨congrArg Sum.inl (left hit.1 hit'.1),congrArg Sum.inr (right hit.2 hit'.2)⟩
    · exact Or.inr ⟨congrArg Sum.inl (left hit.1 hit'.2),congrArg Sum.inr (right hit.2 hit'.1)⟩
  · rcases edge_sides e' with ⟨w',z',rfl,rfl⟩ | ⟨w',z',rfl,rfl⟩
    · exact Or.inr ⟨congrArg Sum.inr (right hit.1 hit'.2),congrArg Sum.inl (left hit.2 hit'.1)⟩
    · exact Or.inl ⟨congrArg Sum.inr (right hit.1 hit'.1),congrArg Sum.inl (left hit.2 hit'.2)⟩

private theorem opposite_exists {n q : Nat} {x : Menu n} {W Z : Finset Triple}
    (okW : BoardValid q x W) (okZ : BoardValid q x Z) (w : ↥(W \ Z)) (i : Fin 3) :
    ∃ z : ↥(Z \ W), z.val i = w.val i := by
  let a : Fin 3 × Nat := (i,w.val i)
  have hw := Finset.mem_sdiff.mp w.property
  have same : (fiber W a).card = (fiber Z a).card :=
    (okW a.1 a.2).trans (okZ a.1 a.2).symm
  have positive : 0 < (fiber Z a).card := by
    rw [← same]
    exact Finset.card_pos.mpr ⟨w.val,mem_fiber.mpr ⟨hw.1,rfl⟩⟩
  obtain ⟨z,hz⟩ := Finset.card_pos.mp positive
  have hits := mem_fiber.mp hz
  have outside : z ∉ W := by
    intro hzW
    have eq := cover_label_unique okW a hzW hw.1 hits.2 rfl
    exact hw.2 (eq ▸ hits.1)
  exact ⟨⟨z,Finset.mem_sdiff.mpr ⟨hits.1,outside⟩⟩,hits.2⟩

theorem neighbor_by_bank {n q : Nat} {x : Menu n} {W Z : Finset Triple}
    (okW : BoardValid q x W) (okZ : BoardValid q x Z) (v : Diff W Z) (i : Fin 3) :
    ∃ u, (graph W Z).Adj v u ∧ row W Z v i = row W Z u i := by
  rcases v with w | z
  · obtain ⟨z,eq⟩ := opposite_exists okW okZ w i
    exact ⟨.inr z,⟨i,eq.symm⟩,eq.symm⟩
  · obtain ⟨w,eq⟩ := opposite_exists okZ okW z i
    exact ⟨.inl w,⟨i,eq.symm⟩,eq.symm⟩

theorem shared_bank_unique {h : Nat} {B : Finset Triple} (long : NoShort h B) (h2 : 2 ≤ h)
    {t u : Triple} (ht : t ∈ B) (hu : u ∈ B) (different : t ≠ u)
    {i j : Fin 3} (hi : t i = u i) (hj : t j = u j) : i = j := by
  by_contra apart
  apply long 0 h2
  let e : Fin 2 → Triple := ![t,u]
  let a : Fin 2 → Fin 3 × Nat := ![(i,t i),(j,t j)]
  refine ⟨e,a,?_,?_,?_⟩
  · intro p q eq
    fin_cases p <;> fin_cases q <;> simp_all [e]
  · intro p q eq
    have coords := congrArg Prod.fst eq
    fin_cases p <;> fin_cases q <;> simp_all [a]
  · intro p
    fin_cases p <;> simp [e,a,ht,hu,hi,hj,show (1 : Fin 2) + 1 = 0 by decide]

/-- Exact coverage gives one different neighbor in each of the three banks. -/
theorem neighbor_ncard {h n q : Nat} {x : Menu n} {B W Z : Finset Triple}
    (long : NoShort h B) (h2 : 2 ≤ h) (subW : W ⊆ B) (subZ : Z ⊆ B)
    (okW : BoardValid q x W) (okZ : BoardValid q x Z) (v : Diff W Z) :
    ((graph W Z).neighborSet v).ncard = 3 := by
  classical
  choose f hf using neighbor_by_bank okW okZ v
  have inj : Function.Injective f := by
    intro i j eq
    have different : row W Z v ≠ row W Z (f i) :=
      fun same => (hf i).1.ne ((row W Z).injective same)
    apply shared_bank_unique long h2 (row_mem subW subZ v) (row_mem subW subZ (f i))
      different (hf i).2
    rw [eq]
    exact (hf j).2
  have all : (graph W Z).neighborSet v = Set.range f := by
    ext u
    constructor
    · intro hu
      have e : (graph W Z).Adj v u := hu
      obtain ⟨a,hit⟩ := adj_shared e
      have target : Shares W Z v (f a.1) a := ⟨hit.1,((hf a.1).2).symm.trans hit.1⟩
      rcases shared_edge_unique okW okZ (hf a.1).1 e target hit with same | flip
      · exact ⟨a.1,same.2⟩
      · exact (e.ne flip.1).elim
    · rintro ⟨i,rfl⟩
      exact (hf i).1
  rw [all,Set.ncard_range_of_injective inj]
  simp

def color (W Z : Finset Triple) : Diff W Z → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

theorem adj_color_ne {W Z : Finset Triple} {u v : Diff W Z} (e : (graph W Z).Adj u v) :
    color W Z u ≠ color W Z v := by
  cases u <;> cases v
  · exact False.elim e
  · exact Bool.false_ne_true
  · exact Ne.symm Bool.false_ne_true
  · exact False.elim e

theorem card_left_eq_right {n q : Nat} {x : Menu n} {W Z : Finset Triple}
    (okW : BoardValid q x W) (okZ : BoardValid q x Z) : (W \ Z).card = (Z \ W).card := by
  apply Finset.card_sdiff_eq_card_sdiff_iff.mpr
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  let labels := (W.image (fun t => t 0)) ∪ (Z.image (fun t => t 0))
  have inW (t : Triple) (ht : t ∈ W) : t 0 ∈ labels :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)
  have inZ (t : Triple) (ht : t ∈ Z) : t 0 ∈ labels :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)
  rw [Finset.card_eq_sum_card_fiberwise (s := W) (t := labels) (f := fun t => t 0)
      (fun t ht => inW t ht),
    Finset.card_eq_sum_card_fiberwise (s := Z) (t := labels) (f := fun t => t 0)
      (fun t ht => inZ t ht)]
  exact Finset.sum_congr rfl (fun j _ => (okW 0 j).trans (okZ 0 j).symm)

theorem balanced_coloring {n q : Nat} {x : Menu n} {W Z : Finset Triple}
    (okW : BoardValid q x W) (okZ : BoardValid q x Z) :
    ((Finset.univ : Finset (Diff W Z)).filter (fun v => color W Z v = false)).card =
      ((Finset.univ : Finset (Diff W Z)).filter (fun v => color W Z v = true)).card := by
  have left :
      (Finset.univ : Finset (Diff W Z)).filter (fun v => color W Z v = false) =
        (Finset.univ : Finset ↥(W \ Z)).map Function.Embedding.inl := by
    apply Finset.ext
    intro v
    rw [Finset.mem_filter,Finset.mem_map]
    cases v <;> simp [color]
  have right :
      (Finset.univ : Finset (Diff W Z)).filter (fun v => color W Z v = true) =
        (Finset.univ : Finset ↥(Z \ W)).map Function.Embedding.inr := by
    apply Finset.ext
    intro v
    rw [Finset.mem_filter,Finset.mem_map]
    cases v <;> simp [color]
  simp only [left,right,Finset.card_map,Finset.card_univ,Fintype.card_coe]
  exact card_left_eq_right okW okZ

end PEqualNP.GirthDistance
