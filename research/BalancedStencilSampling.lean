import Mathlib

open Finset

namespace BalancedStencilSampling

variable {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]

def fibre (f : Ω → X) (a : X) : Finset Ω :=
  univ.filter fun w => f w = a

def joint (f g : Ω → X) (a b : X) : Finset Ω :=
  univ.filter fun w => f w = a ∧ g w = b

lemma sum_fibre_card (f : Ω → X) :
    ∑ a, (fibre f a).card = Fintype.card Ω := by
  simpa [fibre] using
    (sum_card_fiberwise_eq_card_filter (univ : Finset Ω) (univ : Finset X) f)

theorem collision_card_le (f g : Ω → X) (K : ℕ)
    (hΩ : 0 < Fintype.card Ω)
    (hf : ∀ a, (fibre f a).card ≤ K)
    (hind : ∀ a b, (joint f g a b).card * Fintype.card Ω =
      (fibre f a).card * (fibre g b).card) :
    (univ.filter fun w => f w = g w).card ≤ K := by
  let C := univ.filter fun w => f w = g w
  have hpart : C.card = ∑ a : X, (joint f g a a).card := by
    rw [card_eq_sum_card_fiberwise (t := (univ : Finset X)) (f := f)
      (fun _ _ => mem_univ _)]
    congr 1
    funext a
    congr 1
    ext w
    simp only [C, mem_filter, mem_univ, true_and, joint]
    constructor
    · rintro ⟨h, ha⟩
      exact ⟨ha, h.symm.trans ha⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨h₁.trans h₂.symm, h₁⟩
  change C.card ≤ K
  apply Nat.le_of_mul_le_mul_right (c := Fintype.card Ω) _ hΩ
  calc
    C.card * Fintype.card Ω =
        ∑ a : X, ((joint f g a a).card * Fintype.card Ω) := by
      rw [hpart, sum_mul]
    _ = ∑ a : X, (fibre f a).card * (fibre g a).card := by
      simp_rw [hind]
    _ ≤ ∑ a : X, K * (fibre g a).card := by
      exact sum_le_sum fun a _ => Nat.mul_le_mul_right _ (hf a)
    _ = K * Fintype.card Ω := by rw [← mul_sum, sum_fibre_card]

omit [Fintype X] in
theorem hit_card_le (f : Ω → X) (B : Finset X) (K : ℕ)
    (hf : ∀ a, (fibre f a).card ≤ K) :
    (univ.filter fun w => f w ∈ B).card ≤ B.card * K := by
  rw [← sum_card_fiberwise_eq_card_filter (univ : Finset Ω) B f]
  calc
    ∑ a ∈ B, (univ.filter fun w => f w = a).card
      ≤ ∑ _ ∈ B, K := sum_le_sum fun a _ => hf a
    _ = B.card * K := by simp

theorem exists_fresh_samples [DecidableEq Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Ω → X) (B : Finset X) (otherBad : Finset Ω) (K : ℕ)
    (hf : ∀ i a, (fibre (f i) a).card ≤ K)
    (hind : ∀ i j, i ≠ j → ∀ a b,
      (joint (f i) (f j) a b).card * Fintype.card Ω =
        (fibre (f i) a).card * (fibre (f j) b).card)
    (hsize : otherBad.card + (Fintype.card ι * B.card
      + Fintype.card ι ^ 2) * K < Fintype.card Ω) :
    ∃ w ∉ otherBad, (∀ i, f i w ∉ B) ∧ Function.Injective (fun i => f i w) := by
  classical
  have hΩ : 0 < Fintype.card Ω := by omega
  let hits := (univ : Finset ι).biUnion fun i =>
    univ.filter fun w => f i w ∈ B
  let pairs := (univ : Finset (ι × ι)).filter fun p => p.1 ≠ p.2
  let collisions := pairs.biUnion fun p =>
    univ.filter fun w => f p.1 w = f p.2 w
  have hhits : hits.card ≤ Fintype.card ι * (B.card * K) := by
    calc
      hits.card ≤ ∑ i : ι, (univ.filter fun w => f i w ∈ B).card := card_biUnion_le
      _ ≤ ∑ _ : ι, B.card * K := sum_le_sum fun i _ => hit_card_le _ _ _ (hf i)
      _ = _ := by simp
  have hpair : pairs.card ≤ Fintype.card ι ^ 2 := by
    simpa [pairs, pow_two] using card_filter_le (univ : Finset (ι × ι))
      (fun p => p.1 ≠ p.2)
  have hcoll : collisions.card ≤ Fintype.card ι ^ 2 * K := by
    calc
      collisions.card ≤ ∑ p ∈ pairs, (univ.filter fun w => f p.1 w = f p.2 w).card :=
        card_biUnion_le
      _ ≤ ∑ _ ∈ pairs, K := by
        apply sum_le_sum
        intro p hp
        exact collision_card_le _ _ K hΩ (hf p.1) (hind _ _ (mem_filter.mp hp).2)
      _ = pairs.card * K := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hpair
  let bad := otherBad ∪ hits ∪ collisions
  have hbad : bad.card ≤ otherBad.card + hits.card + collisions.card :=
    card_union_le _ _ |>.trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hsmall : bad.card < Fintype.card Ω := by
    calc
      bad.card ≤ otherBad.card + Fintype.card ι * (B.card * K)
          + Fintype.card ι ^ 2 * K := by omega
      _ = otherBad.card + (Fintype.card ι * B.card + Fintype.card ι ^ 2) * K := by ring
      _ < _ := hsize
  have hw : ∃ w : Ω, w ∉ bad := by
    by_contra! all
    have e : bad = univ := eq_univ_of_forall all
    simp [e] at hsmall
  obtain ⟨w, hw⟩ := hw
  have hside := not_or.mp (mem_union.not.mp hw)
  have hbase := not_or.mp (mem_union.not.mp hside.1)
  refine ⟨w, hbase.1, ?_, ?_⟩
  · intro i hi
    exact hbase.2 (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  · intro i j h
    by_contra hij
    exact hside.2 (mem_biUnion.mpr ⟨(i,j), mem_filter.mpr ⟨mem_univ _, hij⟩,
      mem_filter.mpr ⟨mem_univ _, h⟩⟩)

end BalancedStencilSampling
