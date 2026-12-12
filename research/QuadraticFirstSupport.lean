import Mathlib

namespace PEqualNP.Research.QuadraticFirstSupport

variable {ι : Type*} [LinearOrder ι]

def eval (constant : ZMod 2) (linear : ι → ZMod 2) (pair : ι → ι → ZMod 2)
    (s : Finset ι) : ZMod 2 :=
  constant + s.sum linear + s.sum (fun i => (s.filter (i < ·)).sum (pair i))

/-- Every nonzero evaluation has a nonzero subevaluation on at most two bits. -/
theorem nonzero_subset_card_le_two
    (constant : ZMod 2) (linear : ι → ZMod 2) (pair : ι → ι → ZMod 2)
    (s : Finset ι) (hn : eval constant linear pair s ≠ 0) :
    ∃ t ⊆ s, t.card ≤ 2 ∧ eval constant linear pair t ≠ 0 := by
  by_contra! no
  have hc : constant = 0 := by
    simpa [eval] using no ∅ (Finset.empty_subset s) (by simp)
  have hl (i : ι) (hi : i ∈ s) : linear i = 0 := by
    simpa [eval, hc, Finset.filter_singleton] using
      no {i} (Finset.singleton_subset_iff.mpr hi) (by simp)
  have hp (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) :
      pair i j = 0 := by
    have hsub : {i, j} ⊆ s := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    have hcard : ({i, j} : Finset ι).card ≤ 2 := by simp [ne_of_lt hij]
    simpa [eval, hc, Finset.filter_insert, Finset.filter_singleton, hl i hi, hl j hj, ne_of_lt hij,
      hij, not_lt_of_ge hij.le] using
      no {i, j} hsub hcard
  apply hn
  have hlin : s.sum linear = 0 := Finset.sum_eq_zero hl
  have hpair : (s.sum (fun i => (s.filter (i < ·)).sum (pair i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    exact hp i j hi (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  simp [eval, hc, hlin, hpair]

/-- A first nonzero evaluation in any order extending inclusion uses at most two bits. -/
theorem first_support_card_le_two
    (constant : ZMod 2) (linear : ι → ZMod 2) (pair : ι → ι → ZMod 2)
    (address : Finset ι → ℕ) (strictAddress : StrictMono address) (s : Finset ι)
    (hn : eval constant linear pair s ≠ 0)
    (first : ∀ t, address t < address s → eval constant linear pair t = 0) :
    s.card ≤ 2 := by
  obtain ⟨t, hts, ht, nonzero⟩ := nonzero_subset_card_le_two constant linear pair s hn
  by_cases h : t = s
  · simpa [h] using ht
  · exact (nonzero (first t (strictAddress (lt_of_le_of_ne hts h)))).elim

#print axioms nonzero_subset_card_le_two
#print axioms first_support_card_le_two

end PEqualNP.Research.QuadraticFirstSupport
