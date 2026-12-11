import Mathlib

namespace ConicCoverCounting

open Finset

theorem common_hit_forces_cover_size {P L R : Type*} [Fintype P] [Fintype R] [DecidableEq P]
    (meet : P → L → Prop) (rows : R → Finset P) (cols : R → Set L) (k s : ℕ)
    (clean : ∀ i p l, p ∈ rows i → l ∈ cols i → ¬ meet p l)
    (covers : ∀ p l, ¬ meet p l → ∃ i, p ∈ rows i ∧ l ∈ cols i)
    (rowCap : ∀ i, (rows i).card ≤ s)
    (commonHit : ∀ p, (univ.filter (fun i : R => p ∈ rows i)).card ≤ k →
      ∃ l, ¬ meet p l ∧ ∀ i, p ∈ rows i → ∃ x, x ∈ rows i ∧ meet x l) :
    Fintype.card P * (k + 1) ≤ Fintype.card R * s := by
  have depth (p : P) : k + 1 ≤ (univ.filter (fun i : R => p ∈ rows i)).card := by
    by_contra! low
    obtain ⟨l, misses, hits⟩ := commonHit p (by omega)
    obtain ⟨i, hpi, hli⟩ := covers p l misses
    obtain ⟨x, hxi, hx⟩ := hits i hpi
    exact clean i x l hxi hli hx
  have countByPoints (p : P) :
      (univ.filter (fun i : R => p ∈ rows i)).card =
        ∑ i : R, if p ∈ rows i then 1 else 0 := by
    rw [← sum_filter]
    simp
  have countByRows (i : R) :
      (∑ p : P, if p ∈ rows i then 1 else 0) = (rows i).card := by
    rw [← sum_filter]
    simp
  calc
    Fintype.card P * (k + 1) = ∑ _p : P, (k + 1) := by simp
    _ ≤ ∑ p : P, (univ.filter (fun i : R => p ∈ rows i)).card :=
      sum_le_sum (fun p _ => depth p)
    _ = ∑ i : R, (rows i).card := by
      simp only [countByPoints]
      rw [sum_comm]
      simp only [countByRows]
    _ ≤ ∑ _i : R, s := sum_le_sum (fun i _ => rowCap i)
    _ = Fintype.card R * s := by simp

end ConicCoverCounting
