import Mathlib.Data.Fintype.BigOperators

namespace DisjointClauseCounts

open scoped BigOperators Classical

section

variable {V I R : Type*} {S : I → Type*}
variable [Fintype V] [Fintype I] [Fintype R] [∀ i, Fintype (S i)]

/-- With disjoint local supports, the satisfying count is the product of the local counts
    and the factor for all unused bits. -/
theorem card_local (ports : V ≃ (Σ i, S i) ⊕ R) (localModels : ∀ i, Finset (S i → Bool)) :
    Fintype.card {a : V → Bool // ∀ i, (fun s => a (ports.symm (.inl ⟨i, s⟩))) ∈ localModels i} =
      (∏ i, (localModels i).card) * 2 ^ Fintype.card R := by
  classical
  let split : {a : V → Bool // ∀ i, (fun s => a (ports.symm (.inl ⟨i, s⟩))) ∈ localModels i} ≃
      (∀ i, ↥(localModels i)) × (R → Bool) :=
    { toFun := fun a => (fun i => ⟨_, a.property i⟩, fun r => a.val (ports.symm (.inr r)))
      invFun := fun p => ⟨fun v => match ports v with
        | .inl ⟨i, s⟩ => (p.1 i).val s
        | .inr r => p.2 r, by intro i; simp⟩
      left_inv := by
        intro a
        apply Subtype.ext
        funext v
        cases h : ports v with
        | inl slot =>
          obtain ⟨i, s⟩ := slot
          have inv : ports.symm (.inl ⟨i, s⟩) = v := by
            rw [← h, ports.symm_apply_apply]
          simp [h, inv]
        | inr r =>
          have inv : ports.symm (.inr r) = v := by
            rw [← h, ports.symm_apply_apply]
          simp [h, inv]
      right_inv := by
        intro p
        apply Prod.ext
        · funext i
          apply Subtype.ext
          funext s
          simp
        · funext r
          simp }
  rw [Fintype.card_congr split, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun]
  simp

/-- Disjoint binary clauses forbid exactly one of the four local assignments per support. -/
theorem card_binary (ports : V ≃ (Σ _ : I, Fin 2) ⊕ R) (excluded : I → Fin 2 → Bool) :
    Fintype.card {a : V → Bool // ∀ i, (fun s => a (ports.symm (.inl ⟨i, s⟩))) ≠ excluded i} =
      3 ^ Fintype.card I * 2 ^ Fintype.card R := by
  classical
  simpa using card_local ports (fun i => Finset.univ.erase (excluded i))

end

#print axioms card_local
#print axioms card_binary

end DisjointClauseCounts
