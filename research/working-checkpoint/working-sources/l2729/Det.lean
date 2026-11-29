namespace PEqualNP.Outside.L_lib_2729.Det

def Good {α : Type*} (use : α → Prop) (adj : α → α → Prop) (π : Equiv.Perm α) : Prop :=
  ∀ i, (use i → adj i (π i)) ∧ (¬use i → π i = i)

theorem preserves {α : Type*} {use : α → Prop} {adj : α → α → Prop} {π : Equiv.Perm α}
    (h : Good use adj π) (i : α) : use (π i) ↔ use i := by
  classical
  constructor
  · intro hi
    by_contra hn
    exact hn (by simpa only [(h i).2 hn] using hi)
  · intro hi
    by_contra hn
    have eq : π i = i := π.injective ((h (π i)).2 hn)
    exact hn (by simpa only [eq] using hi)

theorem good_unique_of_successor {α : Type*} {use : α → Prop} {adj : α → α → Prop}
    (hOut : ∀ i, use i → ∃! j, use j ∧ adj i j)
    {π σ : Equiv.Perm α} (hp : Good use adj π) (hs : Good use adj σ) : π = σ := by
  classical
  apply Equiv.ext
  intro i
  by_cases hi : use i
  · obtain ⟨j, _, unique⟩ := hOut i hi
    exact (unique _ ⟨(preserves hp i).mpr hi, (hp i).1 hi⟩).trans
      (unique _ ⟨(preserves hs i).mpr hi, (hs i).1 hi⟩).symm
  · exact ((hp i).2 hi).trans ((hs i).2 hi).symm

theorem exists_good_of_unique {α : Type*} {use : α → Prop} {adj : α → α → Prop}
    (hOut : ∀ i, use i → ∃! j, use j ∧ adj i j)
    (hIn : ∀ j, use j → ∃! i, use i ∧ adj i j) : ∃ π : Equiv.Perm α, Good use adj π := by
  classical
  let next (i : α) := if hi : use i then Classical.choose ((hOut i hi).exists) else i
  have nextOf (i : α) (hi : use i) : use (next i) ∧ adj i (next i) := by
    simpa only [next, dite_eq_left hi] using Classical.choose_spec ((hOut i hi).exists)
  have nextOfNot (i : α) (hi : ¬use i) : next i = i := by
    simp only [next, dite_eq_right hi]
  have nextUses (i : α) : use (next i) ↔ use i := by
    constructor
    · intro h
      by_contra hi
      exact hi (by simpa only [nextOfNot i hi] using h)
    · exact fun hi => (nextOf i hi).1
  have next_injective : Function.Injective next := by
    intro i j eq
    by_cases hi : use i
    · have hj : use j := (nextUses j).mp (eq ▸ (nextOf i hi).1)
      obtain ⟨k, _, unique⟩ := hIn (next j) (nextOf j hj).1
      exact (unique i ⟨hi, eq ▸ (nextOf i hi).2⟩).trans
        (unique j ⟨hj, (nextOf j hj).2⟩).symm
    · have hj : ¬use j := fun h => hi ((nextUses i).mp (eq.symm ▸ (nextOf j h).1))
      simpa only [nextOfNot i hi, nextOfNot j hj] using eq
  have next_surjective : Function.Surjective next := by
    intro j
    by_cases hj : use j
    · obtain ⟨i, ⟨hi, edge⟩, _⟩ := hIn j hj
      obtain ⟨k, _, unique⟩ := hOut i hi
      exact ⟨i, (unique _ (nextOf i hi)).trans (unique _ ⟨hj, edge⟩).symm⟩
    · exact ⟨j, nextOfNot j hj⟩
  exact ⟨Equiv.ofBijective next ⟨next_injective, next_surjective⟩,
    fun i => ⟨fun hi => (nextOf i hi).2, nextOfNot i⟩⟩

theorem nonzero_iff {α : Type*} [Fintype α] {K : Type*} [Field K]
    (use : α → Prop) (adj : α → α → Prop)
    (unique : ∀ π σ, Good use adj π → Good use adj σ → π = σ) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     (Matrix.det fun i j : α => if use i then (if adj i j then (1 : K) else 0)
      else (if i = j then 1 else 0)) ≠ 0) ↔ ∃ π, Good use adj π := by
  classical
  let A : Matrix α α K := fun i j => if use i then (if adj i j then 1 else 0)
    else (if i = j then 1 else 0)
  let term (π : Equiv.Perm α) : K :=
    ((Equiv.Perm.sign π : ℤ) : K) * ∏ i, A i (π i)
  have expand : A.det = ∑ π : Equiv.Perm α, term π := calc
    A.det = A.transpose.det := (Matrix.det_transpose A).symm
    _ = _ := by simp only [Matrix.det_apply', Matrix.transpose_apply, term]
  have good_product (π : Equiv.Perm α) (hπ : Good use adj π) : ∏ i, A i (π i) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : use i
    · simp [A, hi, (hπ i).1 hi]
    · simp [A, hi, (hπ i).2 hi]
  have bad_term (π : Equiv.Perm α) (hπ : ¬Good use adj π) : term π = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hπ
    have zero : A i (π i) = 0 := by
      by_cases h : use i
      · have edge : ¬adj i (π i) := fun a => hi ⟨fun _ => a, fun hn => (hn h).elim⟩
        simp [A, h, edge]
      · have fix : ¬i = π i := fun eq => hi ⟨fun hu => (h hu).elim, fun _ => eq.symm⟩
        simp [A, h, fix]
    have zero_prod : ∏ j, A j (π j) = 0 :=
      Finset.prod_eq_zero (f := fun j => A j (π j)) (Finset.mem_univ i) zero
    simp only [term, zero_prod, mul_zero]
  change A.det ≠ 0 ↔ ∃ π, Good use adj π
  constructor
  · intro h
    by_contra none
    apply h
    rw [expand]
    exact Finset.sum_eq_zero fun π _ => bad_term π (fun hπ => none ⟨π, hπ⟩)
  · rintro ⟨π, hπ⟩
    rw [expand, Finset.sum_eq_single_of_mem π (Finset.mem_univ π)]
    · change ((Equiv.Perm.sign π : ℤ) : K) * (∏ i, A i (π i)) ≠ 0
      rw [good_product _ hπ, mul_one]
      exact (Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign π)).ne_zero
    · intro σ _ hσ
      exact bad_term σ (fun hg => hσ (unique σ π hg hπ))

end PEqualNP.Outside.L_lib_2729.Det
