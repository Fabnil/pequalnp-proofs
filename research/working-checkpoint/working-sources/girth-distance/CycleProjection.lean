import GirthBase

namespace PEqualNP.GirthDistance

open PEqualNP.Outside.L_meta_61145 (Triple NoShort)
open SimpleGraph
open scoped ENat

variable {V : Type*} {G : SimpleGraph V}

private theorem cyclic_succ {u : V} (w : G.Walk u u) {l : Nat}
    (len : l+2=w.length) (i : Fin (l+2)) :
    w.getVert (i+1 : Fin (l+2)).val = w.getVert (i.val+1) := by
  have value : (i+1 : Fin (l+2)).val = (i.val+1) % (l+2) := by
    rw [Fin.val_add,Fin.val_one]
  rw [value]
  by_cases before : i.val+1 < l+2
  · rw [Nat.mod_eq_of_lt before]
  · have last : i.val+1 = l+2 := by have := i.isLt; omega
    rw [last,Nat.mod_self,len,w.getVert_zero,w.getVert_length]

private def Label (row : V ↪ Triple) (u v : V) (a : Fin 3 × Nat) : Prop :=
  row u a.1 = a.2 ∧ row v a.1 = a.2

/-- Every simple graph cycle gives a Berge cycle if slots determine unordered endpoints. -/
theorem embedded_girth (G : SimpleGraph V) (row : V ↪ Triple) {B : Finset Triple} {h : Nat}
    (long : NoShort h B) (onBoard : ∀ v, row v ∈ B)
    (edgeLabel : ∀ {u v}, G.Adj u v → ∃ a : Fin 3 × Nat, Label row u v a)
    (oneEdge : ∀ {u v u' v'} {a : Fin 3 × Nat}, G.Adj u v → G.Adj u' v' →
      Label row u v a → Label row u' v' a →
        (u=u' ∧ v=v') ∨ (u=v' ∧ v=u')) :
    (h : ℕ∞) < G.egirth := by
  classical
  have more : ((h+1 : Nat) : ℕ∞) ≤ G.egirth := by
    apply SimpleGraph.le_egirth.mpr
    intro u w cycle
    apply ENat.natCast_le_natCast.mpr
    by_contra! short
    let l := w.length-2
    have minlen := cycle.three_le_length
    have len : l+2=w.length := by dsimp [l]; omega
    have cap : l+2 ≤ h := by omega
    let node (i : Fin (l+2)) := w.getVert i.val
    have nodes : Function.Injective node := by
      intro i j eq
      apply Fin.ext
      apply cycle.getVert_injOn' _ _ eq
      · change i.val ≤ w.length-1
        have := i.isLt
        omega
      · change j.val ≤ w.length-1
        have := j.isLt
        omega
    have step (i : Fin (l+2)) : G.Adj (node i) (node (i+1)) := by
      change G.Adj (w.getVert i.val) (w.getVert (i+1 : Fin (l+2)).val)
      rw [cyclic_succ w len]
      exact w.adj_getVert_succ (len ▸ i.isLt)
    choose label holds using fun i => edgeLabel (step i)
    have index (i : Fin (l+2)) : i.val < w.edges.length := by
      rw [w.length_edges,← len]
      exact i.isLt
    have eqEdge (i : Fin (l+2)) :
        w.edges[i.val]'(index i) = s(node i,node (i+1)) := by
      rw [SimpleGraph.Walk.getElem_edges]
      change _ = s(w.getVert i.val,w.getVert (i+1 : Fin (l+2)).val)
      rw [cyclic_succ w len]
    have labels : Function.Injective label := by
      intro i j eq
      have same : s(node i,node (i+1)) = s(node j,node (j+1)) :=
        Sym2.eq_iff.mpr (oneEdge (step i) (step j) (holds i) (eq.symm ▸ holds j))
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff cycle.isTrail.edges_nodup).mp
        ((eqEdge i).trans (same.trans (eqEdge j).symm))
    exact long l cap ⟨row ∘ node,label,row.injective.comp nodes,labels,fun i =>
      ⟨onBoard (node i),(holds i).1,(holds i).2⟩⟩
  exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self h)).trans_le more

end PEqualNP.GirthDistance
