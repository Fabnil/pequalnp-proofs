import BudgetedAvoidance

namespace PEqualNP.SparsePartite.Collision

open scoped BigOperators

variable {k c : ℕ}

private def colorUsers (N : Fin k → Finset (Fin c)) (a : Fin c) : Finset (Fin k) :=
  Finset.univ.filter (fun i => a ∈ N i)

private def neighbors (N : Fin k → Finset (Fin c)) (i : Fin k) : Finset (Fin k) :=
  (N i).biUnion (fun a => (colorUsers N a).erase i)

private theorem mem_neighbors (N : Fin k → Finset (Fin c)) (i j : Fin k) :
    j ∈ neighbors N i ↔ j ≠ i ∧ ¬ Disjoint (N i) (N j) := by
  simp only [neighbors, colorUsers, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨a, here, different, there⟩
    exact ⟨different, a, here, there⟩
  · rintro ⟨different, a, here, there⟩
    exact ⟨a, here, different, there⟩

private theorem neighbors_card (N : Fin k → Finset (Fin c))
    (four : ∀ i, (N i).card ≤ 4) (eight : ∀ a, (colorUsers N a).card ≤ 8) (i : Fin k) :
    (neighbors N i).card ≤ 28 := by
  calc
    _ ≤ ∑ a ∈ N i, ((colorUsers N a).erase i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ N i, (7 : ℕ) := by
      refine Finset.sum_le_sum (fun a member => ?_)
      have owns : i ∈ colorUsers N a := by simp [colorUsers, member]
      rw [Finset.card_erase_of_mem owns]
      have bound := eight a
      omega
    _ = (N i).card*7 := by simp
    _ ≤ 4*7 := Nat.mul_le_mul_right 7 (four i)
    _ = _ := rfl

private def orientedPair (N : Fin k → Finset (Fin c)) (t : PartPair N × Bool) :
    Σ i : Fin k, ↥(neighbors N i) :=
  if t.2 then
    ⟨t.1.val.2, ⟨t.1.val.1, (mem_neighbors N _ _).mpr
      ⟨ne_of_lt t.1.property.1, fun disjoint => t.1.property.2 disjoint.symm⟩⟩⟩
  else
    ⟨t.1.val.1, ⟨t.1.val.2, (mem_neighbors N _ _).mpr
      ⟨(ne_of_lt t.1.property.1).symm, t.1.property.2⟩⟩⟩

private theorem orientedPair_injective (N : Fin k → Finset (Fin c)) :
    Function.Injective (orientedPair N) := by
  rintro ⟨p,dir⟩ ⟨q,other⟩ equal
  have endpoints := congrArg (fun v : (Σ i : Fin k, ↥(neighbors N i)) => (v.1,v.2.val)) equal
  cases dir <;> cases other
  · have same : p.val = q.val := by simpa [orientedPair] using endpoints
    exact Prod.ext (Subtype.ext same) rfl
  · have opposite : p.val = (q.val.2,q.val.1) := by simpa [orientedPair] using endpoints
    have wrong : q.val.2 < q.val.1 := by simpa only [opposite] using p.property.1
    exact (lt_asymm q.property.1 wrong).elim
  · have opposite : q.val = (p.val.2,p.val.1) := by simpa [orientedPair] using endpoints.symm
    have wrong : p.val.2 < p.val.1 := by simpa only [opposite] using q.property.1
    exact (lt_asymm p.property.1 wrong).elim
  · have reversed : (p.val.2,p.val.1) = (q.val.2,q.val.1) := by
      simpa [orientedPair] using endpoints
    have same : p.val = q.val := congrArg (fun v : Fin k × Fin k => (v.2,v.1)) reversed
    exact Prod.ext (Subtype.ext same) rfl

/-- A list of at most four colors, each occurring in at most eight lists,
meets at most 28 other lists. Count each collision at its two endpoints. -/
theorem bounded_color_list_collisions (N : Fin (2*c) → Finset (Fin c))
    (four : ∀ i, (N i).card ≤ 4)
    (eight : ∀ a, (Finset.univ.filter (fun i => a ∈ N i)).card ≤ 8) :
    (∀ i, (Finset.univ.filter (fun p : PartPair N => p.val.1 = i)).card ≤ 28) ∧
      collisionPairCount N ≤ 28*c := by
  have degree (i : Fin (2*c)) := neighbors_card N four eight i
  constructor
  · intro i
    refine (Finset.card_le_card_of_injOn (t := neighbors N i) (fun p : PartPair N => p.val.2)
      ?_ ?_).trans (degree i)
    · intro p member
      have first := (Finset.mem_filter.mp member).2
      have connected : p.val.2 ∈ neighbors N p.val.1 :=
        (mem_neighbors N _ _).mpr ⟨(ne_of_lt p.property.1).symm, p.property.2⟩
      exact first ▸ connected
    · intro p hp q hq same
      apply Subtype.ext
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) same
  · have cardPairs : Fintype.card (PartPair N) = collisionPairCount N :=
      Fintype.card_subtype (fun p : Fin (2*c) × Fin (2*c) =>
        p.1 < p.2 ∧ ¬ Disjoint (N p.1) (N p.2))
    have orientations := Fintype.card_le_of_injective (orientedPair N) (orientedPair_injective N)
    rw [Fintype.card_prod, Fintype.card_bool, cardPairs, Fintype.card_sigma] at orientations
    simp only [Fintype.card_coe] at orientations
    have total : (∑ i : Fin (2*c), (neighbors N i).card) ≤ (2*c)*28 := by
      calc
        _ ≤ ∑ _ : Fin (2*c), (28 : ℕ) := Finset.sum_le_sum (fun i _ => degree i)
        _ = _ := by simp [Nat.mul_comm]
    omega

end PEqualNP.SparsePartite.Collision
