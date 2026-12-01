import CbEssentialSupport

namespace PEqualNP.ResolutionCover.SliceComparator.WitnessMaskedSeparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {α β γ : Type} {s : ℕ}

def Hits (V : (α → Bool) → (γ → Bool) → Bool) (A : Finset α) : Prop :=
  ∀ y w, V y w = true → ∃ i ∈ A, y i = true

def Separates (V : (α → Bool) → (γ → Bool) → Bool) (D : (β → Bool) → γ → Bool)
    (F : (α ⊕ β → Bool) → Bool) : Prop :=
  F (fun _ => false) = false ∧
    ∀ X, V (X ∘ Sum.inl) (D (X ∘ Sum.inr)) = true → F X = true

variable {V : (α → Bool) → (γ → Bool) → Bool} {D : (β → Bool) → γ → Bool}

/-- The auxiliary reads can be forced to zero while retaining any
particular witness. The remaining data reads must hit every accepted datum. -/
theorem hitting_set_of_cb [Fintype α] [Fintype β] {F : (α ⊕ β → Bool) → Bool}
    (source : Cb (α ⊕ β) s F)
    (masks : ∀ T : Finset β, T.card ≤ s+1 → ∀ w : γ → Bool,
      ∃ a : β → Bool, D a = w ∧ ∀ j ∈ T, a j = false)
    (zero : F (fun _ => false) = false)
    (accepts : ∀ X, V (X ∘ Sum.inl) (D (X ∘ Sum.inr)) = true → F X = true) :
    ∃ A : Finset α, A.card ≤ s+1 ∧ Hits V A := by
  classical
  obtain ⟨S, size, depends⟩ := cb_essential_support source
  let dataReads := S.preimage (Sum.inl : α → α ⊕ β) Sum.inl_injective.injOn
  let auxReads := S.preimage (Sum.inr : β → α ⊕ β) Sum.inr_injective.injOn
  have dataSmall : dataReads.card ≤ s+1 := by
    unfold dataReads
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans size
  have auxSmall : auxReads.card ≤ s+1 := by
    unfold auxReads
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans size
  refine ⟨dataReads, dataSmall, ?_⟩
  intro y w verified
  obtain ⟨a, decoded, blank⟩ := masks auxReads auxSmall w
  let X := Sum.elim y a
  have dataEq : X ∘ Sum.inl = y := rfl
  have auxEq : X ∘ Sum.inr = a := rfl
  have yes := accepts X (by rwa [dataEq, auxEq, decoded])
  by_contra misses
  have equal : F X = F (fun _ => false) := by
    apply depends
    intro i read
    cases i with
    | inl j =>
      change y j = false
      apply Bool.eq_false_of_not_eq_true
      intro on
      exact misses ⟨j, Finset.mem_preimage.mpr read, on⟩
    | inr j => exact blank j (Finset.mem_preimage.mpr read)
  exact Bool.false_ne_true (zero.symm.trans (equal.symm.trans yes))

private theorem cb_nonempty_or {ι : Type} {A : Finset ι} (nonempty : A.Nonempty) :
    Cb ι (A.card-1) (fun x => decide (∃ i ∈ A, x i = true)) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty nonempty).elim
  | @insert i A fresh ih =>
    by_cases prior : A.Nonempty
    · have count : 0+(A.card-1)+1 ≤ (insert i A).card-1 := by
        rw [Finset.card_insert_of_notMem fresh]
        have positive := Finset.card_pos.mpr prior
        omega
      apply (((Cb.var i).or (ih prior)).mono count).congr
      intro x
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
      constructor
      · rintro (on | ⟨j, selected, on⟩)
        · exact ⟨i, Or.inl rfl, on⟩
        · exact ⟨j, Or.inr selected, on⟩
      · rintro ⟨j, rfl | selected, on⟩
        · exact Or.inl on
        · exact Or.inr ⟨j, selected, on⟩
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp prior
      simp only [Finset.insert_empty, Finset.card_singleton, Nat.sub_self]
      exact (Cb.var i).congr (fun x => Bool.eq_iff_iff.mpr (by simp))

def dataDisjunction (A : Finset α) (X : α ⊕ β → Bool) : Bool :=
  decide (∃ i ∈ A, X (.inl i) = true)

theorem cb_dataDisjunction {A : Finset α} (nonempty : A.Nonempty) :
    Cb (α ⊕ β) (A.card-1) (dataDisjunction A) :=
  Cmp.sel Sum.inl (cb_nonempty_or nonempty)

/-- The disjunction of the selected raw inputs is a separator. -/
theorem cb_separator_of_hitting_set (positive : 1 ≤ s) {A : Finset α}
    (hits : Hits V A) (cap : A.card ≤ s+1) :
    ∃ F, Cb (α ⊕ β) s F ∧ Separates V D F := by
  refine ⟨dataDisjunction A, ?_, ?_⟩
  · by_cases nonempty : A.Nonempty
    · exact (cb_dataDisjunction nonempty).mono (by omega)
    · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
      exact ((Cb.const false).mono positive).congr (fun X => by simp [dataDisjunction, empty])
  · refine ⟨by simp [dataDisjunction], ?_⟩
    intro X verified
    exact decide_eq_true (hits (X ∘ Sum.inl) (D (X ∘ Sum.inr)) verified)

theorem exists_cb_separator_iff_hitting_set [Fintype α] [Fintype β] (positive : 1 ≤ s)
    (masks : ∀ T : Finset β, T.card ≤ s+1 → ∀ w : γ → Bool,
      ∃ a : β → Bool, D a = w ∧ ∀ j ∈ T, a j = false) :
    (∃ F, Cb (α ⊕ β) s F ∧ Separates V D F) ↔
      ∃ A : Finset α, A.card ≤ s+1 ∧ Hits V A := by
  constructor
  · rintro ⟨F, source, zero, accepts⟩
    exact hitting_set_of_cb source masks zero accepts
  · rintro ⟨A, cap, hits⟩
    exact cb_separator_of_hitting_set positive hits cap

end PEqualNP.ResolutionCover.SliceComparator.WitnessMaskedSeparator
