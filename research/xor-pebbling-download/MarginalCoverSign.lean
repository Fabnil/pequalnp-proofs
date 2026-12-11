import Mathlib

open scoped BigOperators Classical

namespace MarginalCoverSign

private def sign (n : ℕ) : ℤ := (-1) ^ n

private theorem sum_sign_powerset {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ t ∈ s.powerset, sign t.card) = if s = ∅ then 1 else 0 := by
  classical
  have h := (Finset.prod_sub (fun _ : α => (1 : ℤ)) (fun _ => 1) s).symm
  by_cases hs : s = ∅
  · subst s
    simp [sign]
  · have hn : s.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    simpa [sign, hs, hn] using h

private theorem sum_sign_subsets {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    (∑ t : Finset α, if t ⊆ s then sign t.card else 0) =
    if s = ∅ then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  have h : (Finset.univ : Finset (Finset α)).filter (· ⊆ s) = s.powerset := by
    ext t
    simp
  rw [h, sum_sign_powerset]

private theorem prod_ite_all {ι : Type*} [Fintype ι] (P : ι → Prop) (f : ι → ℤ)
    [DecidablePred P] [Decidable (∀ i, P i)] :
    (∏ i, if P i then f i else 0) = if ∀ i, P i then ∏ i, f i else 0 := by
  classical
  by_cases h : ∀ i, P i
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : (∏ j, if P j then f j else 0) = 0 :=
      Finset.prod_eq_zero (f := fun j => if P j then f j else 0) (Finset.mem_univ i) (by simp [hi])
    rw [hz]
    simp [show ¬ (∀ j, P j) from fun h => hi (h i)]

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

private noncomputable def allowed (missing : ∀ i, Finset (β i)) : Finset ((i : ι) → β i) := by
  classical
  exact Finset.univ.filter (fun x => ∀ i, x i ∉ missing i)

def Covers (T : Finset ((i : ι) → β i)) : Prop :=
  ∀ i (a : β i), ∃ x ∈ T, x i = a

private theorem subset_allowed {T : Finset ((i : ι) → β i)} {s : ∀ i, Finset (β i)} :
    (T ⊆ allowed s) ↔ ∀ i, s i ⊆ Finset.univ \ T.image (fun x => x i) := by
  classical
  constructor
  · intro h i a ha
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and]
    rintro ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp (h hx)).2 i ha
  · intro h x hx
    simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    exact (Finset.mem_sdiff.mp (h i hi)).2 (Finset.mem_image_of_mem _ hx)

private theorem allowed_nonempty {s : ∀ i, Finset (β i)} :
    (allowed s).Nonempty ↔ ∀ i, s i ≠ Finset.univ := by
  classical
  constructor
  · rintro ⟨x, hx⟩ i hi
    exact (Finset.mem_filter.mp hx).2 i (hi ▸ Finset.mem_univ (x i))
  · intro h
    have hs (i : ι) : ∃ a : β i, a ∉ s i := by
      by_contra! hs
      exact h i (Finset.eq_univ_iff_forall.mpr hs)
    choose x hx using hs
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem covers_iff_sdiff_empty (T : Finset ((i : ι) → β i)) :
    Covers T ↔ ∀ i, Finset.univ \ T.image (fun x => x i) = ∅ := by
  classical
  constructor
  · intro h i
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨x, hx, he⟩ := h i a
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨x, hx, he⟩)
  · intro h i a
    apply Finset.mem_image.mp
    by_contra ha
    have hn : a ∈ Finset.univ \ T.image (fun x => x i) := by simp [ha]
    rw [h i] at hn
    exact Finset.notMem_empty a hn

private theorem sum_for_fixed (T : Finset ((i : ι) → β i)) :
    (∑ s : (i : ι) → Finset (β i),
      if T ⊆ allowed s then ∏ i, sign (s i).card else 0) =
    (if Covers T then 1 else 0 : ℤ) := by
  classical
  calc
    _ = ∑ s : (i : ι) → Finset (β i),
        ∏ i, if s i ⊆ Finset.univ \ T.image (fun x => x i) then sign (s i).card else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [subset_allowed]
      exact (prod_ite_all (fun i => s i ⊆ Finset.univ \ T.image (fun x => x i))
        (fun i => sign (s i).card)).symm
    _ = ∏ i, ∑ s : Finset (β i),
        if s ⊆ Finset.univ \ T.image (fun x => x i) then sign s.card else 0 := by
      let f (i : ι) (s : Finset (β i)) : ℤ :=
        if s ⊆ Finset.univ \ T.image (fun x => x i) then sign s.card else 0
      change (∑ s : (i : ι) → Finset (β i), ∏ i, f i (s i)) = ∏ i, ∑ s, f i s
      exact (Fintype.prod_sum f).symm
    _ = ∏ i, if Finset.univ \ T.image (fun x => x i) = ∅ then (1 : ℤ) else 0 := by
      exact Finset.prod_congr rfl (fun _ _ => sum_sign_subsets _)
    _ = _ := by rw [prod_ite_all, covers_iff_sdiff_empty]; simp

private theorem total_sign (α : Type*) [Fintype α] [Nonempty α] :
    (∑ s : Finset α, sign s.card) = 0 := by
  classical
  have h : (Finset.univ : Finset α) ≠ ∅ := Finset.univ_nonempty.ne_empty
  simpa [h] using (sum_sign_subsets (Finset.univ : Finset α))

private theorem nonfull_sign (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    (∑ s : Finset α, if s ≠ Finset.univ then sign s.card else 0) =
    -sign (Fintype.card α) := by
  classical
  have h := total_sign α
  rw [← Finset.sum_filter]
  have h' : (Finset.univ : Finset (Finset α)).filter (· ≠ Finset.univ) =
      Finset.univ.erase Finset.univ := by
    ext s
    simp
  rw [h']
  have he := Finset.sum_erase_add (Finset.univ : Finset (Finset α)) (fun s => sign s.card)
    (Finset.mem_univ (Finset.univ : Finset α))
  rw [h, Finset.card_univ] at he
  omega

theorem marginalCoverSign [Nonempty ι] [∀ i, Nonempty (β i)] :
    (∑ T : Finset ((i : ι) → β i), if Covers T then (-1 : ℤ) ^ T.card else 0) =
    -(∏ i, -((-1 : ℤ) ^ Fintype.card (β i))) := by
  classical
  have hall : (∑ s : (i : ι) → Finset (β i), ∏ i, sign (s i).card) = 0 := by
    rw [← Fintype.prod_sum (fun i (s : Finset (β i)) => sign s.card)]
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact Finset.prod_eq_zero (Finset.mem_univ i) (total_sign (β i))
  have hpart : (∑ s : (i : ι) → Finset (β i),
      if (allowed s).Nonempty then ∏ i, sign (s i).card else 0) =
      ∏ i, -sign (Fintype.card (β i)) := by
    calc
      _ = ∑ s : (i : ι) → Finset (β i),
          ∏ i, if s i ≠ Finset.univ then sign (s i).card else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [allowed_nonempty]
        exact (prod_ite_all (fun i => s i ≠ Finset.univ) (fun i => sign (s i).card)).symm
      _ = ∏ i, ∑ s : Finset (β i), if s ≠ Finset.univ then sign s.card else 0 :=
        (Fintype.prod_sum (fun i (s : Finset (β i)) =>
          if s ≠ Finset.univ then sign s.card else 0)).symm
      _ = _ := Finset.prod_congr rfl (fun i _ => nonfull_sign (β i))
  calc
    _ = ∑ T : Finset ((i : ι) → β i),
        ∑ s : (i : ι) → Finset (β i),
          if T ⊆ allowed s then sign T.card * ∏ i, sign (s i).card else 0 := by
      apply Finset.sum_congr rfl
      intro T _
      have he : (∑ s : (i : ι) → Finset (β i),
          if T ⊆ allowed s then sign T.card * ∏ i, sign (s i).card else 0) =
          sign T.card * (∑ s : (i : ι) → Finset (β i),
            if T ⊆ allowed s then ∏ i, sign (s i).card else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun s _ => by split <;> simp [*])
      rw [he, sum_for_fixed]
      by_cases ht : Covers T <;> simp [ht, sign]
    _ = ∑ s : (i : ι) → Finset (β i),
        (if allowed s = ∅ then 1 else 0) * ∏ i, sign (s i).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      have he : (∑ T : Finset ((i : ι) → β i),
          if T ⊆ allowed s then sign T.card * ∏ i, sign (s i).card else 0) =
          (∑ T : Finset ((i : ι) → β i), if T ⊆ allowed s then sign T.card else 0) *
            ∏ i, sign (s i).card := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun T _ => by split <;> simp [*])
      rw [he]
      congr 1
      exact sum_sign_subsets (allowed s)
    _ = (∑ s : (i : ι) → Finset (β i), ∏ i, sign (s i).card) -
        ∑ s : (i : ι) → Finset (β i),
          if (allowed s).Nonempty then ∏ i, sign (s i).card else 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : allowed s = ∅ <;> simp [hs, Finset.nonempty_iff_ne_empty]
    _ = _ := by rw [hall, hpart, zero_sub]; rfl

end

end MarginalCoverSign

#print axioms MarginalCoverSign.marginalCoverSign
