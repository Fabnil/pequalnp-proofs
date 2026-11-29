import Mathlib.Combinatorics.SimpleGraph.Metric

namespace PEqualNP.Outside.L_meta_61144.Ball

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

end PEqualNP.Outside.L_meta_61144.Ball
