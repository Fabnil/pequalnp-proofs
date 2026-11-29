import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Girth

namespace PEqualNP.Outside.L_meta_61144.Geometry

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

end PEqualNP.Outside.L_meta_61144.Geometry
