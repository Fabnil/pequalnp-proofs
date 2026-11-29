import Mathlib.Combinatorics.SimpleGraph.Girth

namespace PEqualNP.Outside.L_meta_61144.Tape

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

end PEqualNP.Outside.L_meta_61144.Tape
