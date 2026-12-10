import Mathlib

namespace PEqualNP.Research.OrderedColorCounting

def usableColors (palette : Finset (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun color => (palette.erase color).Nonempty

theorem usableColors_card_add_internal {k : ℕ} (hk : 2 ≤ k)
    (palette : Finset (Fin k)) (nonempty : palette.Nonempty) :
    (usableColors palette).card + (palette.card - 2) = palette.card + (k - 2) := by
  classical
  by_cases large : 2 ≤ palette.card
  · have all : usableColors palette = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro c _
      by_contra absent
      have included : palette ⊆ {c} := by
        intro x hx
        by_cases h : x = c
        · simpa using h
        · exact (absent ⟨x, Finset.mem_erase.mpr ⟨h, hx⟩⟩).elim
      have small : palette.card ≤ 1 := by
        simpa using Finset.card_le_card included
      omega
    rw [all, Finset.card_univ, Fintype.card_fin]
    omega
  · have one : palette.card = 1 := by
      have positive := Finset.card_pos.mpr nonempty
      omega
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp one
    have removable : usableColors ({c} : Finset (Fin k)) = Finset.univ.erase c := by
      ext color
      by_cases eq : color = c
      · subst color
        simp [usableColors]
      · simp [usableColors, eq]
    rw [removable, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
    omega

theorem mass_grows {ι : Type*} [Fintype ι] {k : ℕ} (hk : 2 ≤ k)
    (palette : ι → Finset (Fin k)) (nonempty : ∀ i, (palette i).Nonempty)
    (nextMass : ℕ)
    (capacity : (∑ i, ((usableColors (palette i)).card + ((palette i).card - 2))) ≤ nextMass) :
    (∑ i, (palette i).card) + (k - 2) * Fintype.card ι ≤ nextMass := by
  classical
  simpa [usableColors_card_add_internal hk _ (nonempty _), Finset.sum_add_distrib,
    Nat.mul_comm] using capacity

theorem images_separated {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (ordered : Monotone f) (live : β → Prop)
    {x y z : α} (left : x < y) (right : y < z)
    (live_left : live (f x)) (dead_middle : ¬ live (f y)) (live_right : live (f z)) :
    f x < f y ∧ f y < f z := by
  constructor
  · exact lt_of_le_of_ne (ordered left.le) (fun h => dead_middle (h ▸ live_left))
  · exact lt_of_le_of_ne (ordered right.le) (fun h => dead_middle (h.symm ▸ live_right))

theorem mass_power_bound {k steps : ℕ} (mass : ℕ → ℕ)
    (start : k ≤ mass 0)
    (growth : ∀ i < steps, (2 * k - 2) * mass i ≤ k * mass (i + 1)) :
    (2 * k - 2) ^ steps * k ≤ k ^ steps * mass steps := by
  induction steps with
  | zero => simpa using start
  | succ i ih =>
    have earlier := ih (fun j hj => growth j (Nat.lt_succ_of_lt hj))
    calc
      (2 * k - 2) ^ (i + 1) * k =
          (2 * k - 2) * ((2 * k - 2) ^ i * k) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (2 * k - 2) * (k ^ i * mass i) := Nat.mul_le_mul_left _ earlier
      _ = k ^ i * ((2 * k - 2) * mass i) := by ac_rfl
      _ ≤ k ^ i * (k * mass (i + 1)) := Nat.mul_le_mul_left _ (growth i (by omega))
      _ = k ^ (i + 1) * mass (i + 1) := by rw [Nat.pow_succ]; ac_rfl

end PEqualNP.Research.OrderedColorCounting

#print axioms PEqualNP.Research.OrderedColorCounting.usableColors_card_add_internal
#print axioms PEqualNP.Research.OrderedColorCounting.mass_grows
#print axioms PEqualNP.Research.OrderedColorCounting.images_separated
#print axioms PEqualNP.Research.OrderedColorCounting.mass_power_bound
