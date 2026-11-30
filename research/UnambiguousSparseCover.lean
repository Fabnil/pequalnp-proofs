import ResolutionWidthTripleCover

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.SparseTriples

noncomputable def boardRows {α : Type*} (B : Finset α) : Fin B.card ≃ ↥B :=
  (finCongr (by simp)).trans (Fintype.equivFin ↥B).symm

private noncomputable def boardRowEmbedding {α : Type*} (B : Finset α) : Fin B.card ↪ α where
  toFun j := (boardRows B j).val
  inj' _ _ eq := (boardRows B).injective (Subtype.ext eq)

/-- The subset tagged by a bit for each row of the fixed board. -/
noncomputable def decodedSet {α : Type*} (B : Finset α) (word : Fin B.card → Bool) :
    Finset α :=
  (Finset.univ.filter fun j => word j = true).map (boardRowEmbedding B)

noncomputable def encodeSet {α : Type*} (B S : Finset α) : Fin B.card → Bool := by
  classical
  exact fun j => decide ((boardRows B j).val ∈ S)

theorem mem_decodedSet_iff {α : Type*} (B : Finset α) (word : Fin B.card → Bool) {t : α} :
    t ∈ decodedSet B word ↔ ∃ j : Fin B.card, word j = true ∧ (boardRows B j).val = t := by
  simp only [decodedSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem decodedSet_subset {α : Type*} (B : Finset α) (word : Fin B.card → Bool) :
    decodedSet B word ⊆ B := by
  intro t ht
  obtain ⟨j, _, rfl⟩ := (mem_decodedSet_iff B word).mp ht
  exact (boardRows B j).property

@[simp] theorem boardRows_mem_decodedSet {α : Type*} (B : Finset α)
    (word : Fin B.card → Bool) (j : Fin B.card) :
    (boardRows B j).val ∈ decodedSet B word ↔ word j = true := by
  rw [mem_decodedSet_iff]
  constructor
  · rintro ⟨i, hi, same⟩
    obtain rfl : i = j := (boardRows B).injective (Subtype.ext same)
    exact hi
  · exact fun hj => ⟨j, hj, rfl⟩

theorem decodedSet_card {α : Type*} (B : Finset α) (word : Fin B.card → Bool) :
    (decodedSet B word).card = (Finset.univ.filter fun j => word j = true).card := by
  simp [decodedSet]

theorem decodedSet_encodeSet {α : Type*} (B S : Finset α) (sub : S ⊆ B) :
    decodedSet B (encodeSet B S) = S := by
  ext t
  rw [mem_decodedSet_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa [encodeSet] using hj
  · intro ht
    let row : ↥B := ⟨t, sub ht⟩
    exact ⟨(boardRows B).symm row, by simp [encodeSet, row, ht], by simp [row]⟩

@[simp] theorem encodeSet_decodedSet {α : Type*} (B : Finset α)
    (word : Fin B.card → Bool) : encodeSet B (decodedSet B word) = word := by
  funext j
  cases bit : word j <;> simp [encodeSet, bit]

variable {v m : ℕ} {len : Fin m → ℕ}

noncomputable def sparseCoverVerifier (U : Finset (Fin v)) (F : Formula v m len)
    (X : Fin v → Bool) (word : Fin (Board U F).card → Bool) : Bool := by
  classical
  exact decide (Covers X (decodedSet (Board U F) word))

@[simp] theorem sparseCoverVerifier_accepts_iff (U : Finset (Fin v)) (F : Formula v m len)
    (X : Fin v → Bool) (word : Fin (Board U F).card → Bool) :
    sparseCoverVerifier U F X word = true ↔ Covers X (decodedSet (Board U F) word) := by
  simp [sparseCoverVerifier]

/-- A home-cycle row records each variable of the extension. -/
noncomputable def coverAssignment (F : Formula v m len) (S : Finset (Triple v len)) :
    Fin v → Bool := by
  classical
  exact fun i => decide (cycleTrip F (.inl i) true ∈ S)

noncomputable def homeCycleIndex (U : Finset (Fin v)) (F : Formula v m len)
    (i : Fin v) : Fin (Board U F).card :=
  (boardRows (Board U F)).symm
    ⟨cycleTrip F (.inl i) true, mem_board.mpr (Or.inl ⟨.inl i, true, rfl⟩)⟩

@[simp] theorem boardRows_homeCycleIndex (U : Finset (Fin v)) (F : Formula v m len)
    (i : Fin v) :
    (boardRows (Board U F) (homeCycleIndex U F i)).val = cycleTrip F (.inl i) true := by
  simp [homeCycleIndex]

/-- The original extension is read by wiring the home-cycle coordinates. -/
theorem coverAssignment_decodedSet (U : Finset (Fin v)) (F : Formula v m len)
    (word : Fin (Board U F).card → Bool) :
    coverAssignment F (decodedSet (Board U F) word) = fun i => word (homeCycleIndex U F i) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [coverAssignment, decide_eq_true_eq]
  rw [← boardRows_homeCycleIndex U F i, boardRows_mem_decodedSet]

theorem solves_coverAssignment {U : Finset (Fin v)} {F : Formula v m len}
    {X : Fin v → Bool} {S : Finset (Triple v len)}
    (sub : S ⊆ Board U F) (cover : Covers X S) : Solves U F X (coverAssignment F S) S := by
  exact ⟨sub, cover, fun i => by simp [coverAssignment]⟩

theorem coverAssignment_of_solves {U : Finset (Fin v)} {F : Formula v m len}
    {X Y : Fin v → Bool} {S : Finset (Triple v len)} (solves : Solves U F X Y S) :
    coverAssignment F S = Y := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [coverAssignment, solves.2.2 i]

theorem sparseCoverVerifier_solves {U : Finset (Fin v)} {F : Formula v m len}
    {X : Fin v → Bool} {word : Fin (Board U F).card → Bool}
    (accepted : sparseCoverVerifier U F X word = true) :
    Solves U F X (coverAssignment F (decodedSet (Board U F) word))
      (decodedSet (Board U F) word) :=
  solves_coverAssignment (decodedSet_subset (Board U F) word)
    ((sparseCoverVerifier_accepts_iff U F X word).mp accepted)

theorem sparseCoverVerifier_accepts_selected {U : Finset (Fin v)} {F : Formula v m len}
    {X Y : Fin v → Bool} (sat : Satisfies U F X Y) :
    sparseCoverVerifier U F X (encodeSet (Board U F) (selected F sat)) = true := by
  have solves := selected_solves F sat
  rw [sparseCoverVerifier_accepts_iff, decodedSet_encodeSet _ _ solves.1]
  exact solves.2.1

/-- Accepted board words and satisfying extensions have inverse witness maps. -/
noncomputable def sparseCoverVerifier_witnessEquiv (U : Finset (Fin v)) (F : Formula v m len)
    (X : Fin v → Bool) :
    {word // sparseCoverVerifier U F X word = true} ≃ {Y // Satisfies U F X Y} where
  toFun word :=
    ⟨coverAssignment F (decodedSet (Board U F) word.val),
      solves_requires_sat (sparseCoverVerifier_solves word.property)⟩
  invFun Y :=
    ⟨encodeSet (Board U F) (selected F Y.property), sparseCoverVerifier_accepts_selected Y.property⟩
  left_inv word := by
    apply Subtype.ext
    have solves := sparseCoverVerifier_solves word.property
    change encodeSet (Board U F) (selected F (solves_requires_sat solves)) = word.val
    rw [← (solves_iff_selected (solves_requires_sat solves) _).mp solves, encodeSet_decodedSet]
  right_inv Y := by
    apply Subtype.ext
    have solves := selected_solves F Y.property
    change coverAssignment F (decodedSet (Board U F) (encodeSet (Board U F)
      (selected F Y.property))) = Y.val
    rw [decodedSet_encodeSet _ _ solves.1]
    exact coverAssignment_of_solves solves

theorem sparseCoverVerifier_exists_iff (U : Finset (Fin v)) (F : Formula v m len)
    (X : Fin v → Bool) :
    (∃ word, sparseCoverVerifier U F X word = true) ↔ ∃ Y, Satisfies U F X Y := by
  let e := sparseCoverVerifier_witnessEquiv U F X
  exact ⟨fun ⟨word, accepted⟩ => ⟨_, (e ⟨word, accepted⟩).property⟩,
    fun ⟨Y, sat⟩ => ⟨_, (e.symm ⟨Y, sat⟩).property⟩⟩

private theorem atMostOne_map {α β : Type*} {P : α → Prop} {Q : β → Prop}
    (e : Subtype P ≃ Subtype Q) (unique : ∀ a b, P a → P b → a = b) :
    ∀ a b, Q a → Q b → a = b := by
  intro a b ha hb
  have same : e.symm ⟨a, ha⟩ = e.symm ⟨b, hb⟩ :=
    Subtype.ext (unique _ _ (e.symm ⟨a, ha⟩).property (e.symm ⟨b, hb⟩).property)
  exact congrArg Subtype.val (e.symm.injective same)

theorem sparseCoverVerifier_atMostOne_iff (U : Finset (Fin v)) (F : Formula v m len)
    (X : Fin v → Bool) :
    (∀ a b, sparseCoverVerifier U F X a = true → sparseCoverVerifier U F X b = true → a = b) ↔
      ∀ A B, Satisfies U F X A → Satisfies U F X B → A = B := by
  let e := sparseCoverVerifier_witnessEquiv U F X
  exact ⟨atMostOne_map e, atMostOne_map e.symm⟩

private theorem existsUnique_iff_exists_and_atMostOne {α : Type*} {P : α → Prop} :
    (∃! a, P a) ↔ (∃ a, P a) ∧ ∀ a b, P a → P b → a = b := by
  constructor
  · rintro ⟨a, ha, unique⟩
    exact ⟨⟨a, ha⟩, fun a' b ha' hb => (unique a' ha').trans (unique b hb).symm⟩
  · rintro ⟨⟨a, ha⟩, unique⟩
    exact ⟨a, ha, fun b hb => unique b a hb ha⟩

theorem sparseCoverVerifier_existsUnique_iff (U : Finset (Fin v)) (F : Formula v m len)
    (X : Fin v → Bool) :
    (∃! word, sparseCoverVerifier U F X word = true) ↔ ∃! Y, Satisfies U F X Y := by
  simp only [existsUnique_iff_exists_and_atMostOne, sparseCoverVerifier_exists_iff,
    sparseCoverVerifier_atMostOne_iff]

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
