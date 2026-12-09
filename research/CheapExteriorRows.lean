import Mathlib

namespace CheapExteriorRows

variable {F M I : Type*} [Field F] [AddCommGroup M] [Module F M] [Fintype I]
variable [DecidableEq F]

/-- The support size in the anchor coordinates. -/
def weight (x : I → F) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

private theorem weight_add (x y : I → F) :
    weight (x + y) ≤ weight x + weight y := by
  classical
  unfold weight
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra! h
  exact hi (by simp [h.1, h.2])

private theorem weight_smul (c : F) (x : I → F) :
    weight (c • x) ≤ weight x := by
  unfold weight
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro h
  exact (Finset.mem_filter.mp hi).2 (by simp [h])

private theorem weight_sum {J : Type*} (S : Finset J) (x : J → I → F) :
    weight (∑ j ∈ S, x j) ≤ ∑ j ∈ S, weight (x j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weight]
  | insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact (weight_add _ _).trans (Nat.add_le_add_left ih _)

/-- A low-weight family of exterior rows cannot have more independent
directions than the codimension of its anchor row space. -/
theorem not_independent_cheap [Module.Finite F M]
    (L : M →ₗ[F] (I → F)) (W : Submodule F M) (s d : ℕ)
    (hcodim : Module.finrank F (M ⧸ W) ≤ s)
    (hdist : ∀ w ∈ W, w ≠ 0 → d ≤ weight (L w))
    (v : Fin (s + 1) → M)
    (hcheap : ∀ i, (s + 1) * weight (L (v i)) < d) :
    ¬LinearIndependent F v := by
  classical
  intro hv
  have hd : ¬ LinearIndependent F (fun i => W.mkQ (v i)) := by
    intro hind
    have hdim := hind.fintype_card_le_finrank
    rw [Fintype.card_fin] at hdim
    omega
  obtain ⟨c, hc, ⟨i, hi⟩⟩ := Fintype.not_linearIndependent_iff.mp hd
  let x := ∑ j, c j • v j
  have hx : x ∈ W := by
    rw [← Submodule.ker_mkQ W, LinearMap.mem_ker]
    simpa [x, map_smul, map_sum] using hc
  have hx0 : x ≠ 0 := fun heq =>
    hi ((Fintype.linearIndependent_iff.mp hv) c heq i)
  have hsum : ∑ j, weight (L (v j)) < d := by
    apply Nat.lt_of_mul_lt_mul_left
    suffices (s + 1) * (∑ j, weight (L (v j))) < (s + 1) * d from this
    rw [Finset.mul_sum]
    have hstrict : (∑ j, (s + 1) * weight (L (v j))) < ∑ _j : Fin (s+1), d :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hcheap j)
    simpa using hstrict
  have hbound : weight (L x) ≤ ∑ j, weight (L (v j)) := by
    simp only [x, map_sum, map_smul]
    apply (weight_sum _ _).trans
    exact Finset.sum_le_sum (fun j _ => weight_smul _ _)
  exact (Nat.not_lt_of_ge (hdist x hx hx0)) (hbound.trans_lt hsum)

/-- The exterior low-weight rows span at most the available quotient dimensions. -/
theorem finrank_span_cheap [Module.Finite F M]
    (L : M →ₗ[F] (I → F)) (W : Submodule F M) (s d : ℕ)
    (hcodim : Module.finrank F (M ⧸ W) ≤ s)
    (hdist : ∀ w ∈ W, w ≠ 0 → d ≤ weight (L w))
    (S : Set M) (hcheap : ∀ v ∈ S, (s + 1) * weight (L v) < d) :
    Module.finrank F (Submodule.span F S) ≤ s := by
  classical
  by_contra! hn
  have hempty : LinearIndepOn F id (∅ : Set M) := linearIndepOn_empty F id
  let T := hempty.extend (Set.empty_subset S)
  have hT : LinearIndepOn F id T := hempty.linearIndepOn_extend _
  have hTs : T ⊆ S := hempty.extend_subset _
  have hspan : Submodule.span F T = Submodule.span F S := hempty.span_extend_eq_span _
  have hli : LinearIndependent F (fun i : T => (i : M)) := hT.linearIndependent
  let _ : Finite T := hli.finite
  let _ : Fintype T := Fintype.ofFinite T
  have hcard : Module.finrank F (Submodule.span F S) = Fintype.card T := by
    rw [← hspan, finrank_span_set_eq_ncard hT, Set.ncard_eq_toFinset_card']
    exact (Fintype.card_of_subtype T.toFinset (fun i => Set.mem_toFinset)).symm
  have hcard' : Fintype.card (Fin (s + 1)) ≤ Fintype.card T := by
    rw [Fintype.card_fin, ← hcard]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard'
  exact not_independent_cheap L W s d hcodim hdist
    (fun i => (e i : M)) (fun i => hcheap _ (hTs (e i).property))
    (hli.comp e e.injective)

end CheapExteriorRows

#print axioms CheapExteriorRows.not_independent_cheap
#print axioms CheapExteriorRows.finrank_span_cheap
