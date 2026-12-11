import Mathlib

namespace KT17ColorFiber

theorem largest_color_fiber {n k : ℕ} (u : Finset (Fin n))
    (c : Fin n → Fin k) (nonempty : u.Nonempty) :
    ∃ j : Fin k, (u.filter (fun i => c i = j)).Nonempty ∧
      u.card ≤ k * (u.filter (fun i => c i = j)).card := by
  let size (j : Fin k) := (u.filter (fun i => c i = j)).card
  obtain ⟨i, hi⟩ := nonempty
  have colors : (Finset.univ : Finset (Fin k)).Nonempty := ⟨c i, Finset.mem_univ _⟩
  obtain ⟨j, _, maxJ⟩ := Finset.exists_max_image Finset.univ size colors
  have fiberAtI : 0 < size (c i) :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  refine ⟨j, Finset.card_pos.mp (fiberAtI.trans_le (maxJ _ (Finset.mem_univ _))), ?_⟩
  calc
    u.card = ∑ col : Fin k, size col :=
      Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _col : Fin k, size j :=
      Finset.sum_le_sum (fun col hcol => maxJ col hcol)
    _ = k * size j := by simp

set_option exponentiation.threshold 1000 in
/-- A supplied coloring gives the independent-set and ratio guarantee of
the weaker KT17 parent by choosing one color class. -/
theorem independent_fiber_for_parent {n k D : ℕ}
    (u : Finset (Fin n)) (adj : Fin n → Fin n → Prop)
    (c : Fin n → Fin k) (proper : ∀ i j, adj i j → c i ≠ c j)
    (growth : n ^ 198 < u.card ^ 500) (bound : k ^ 1000 ≤ D * n ^ 198) :
    ∃ j : Fin k, let v := u.filter (fun i => c i = j)
      v.Nonempty ∧ (∀ i ∈ v, ∀ l ∈ v, ¬ adj i l) ∧
        (u.card / v.card) ^ 1000 ≤ D * n ^ 198 := by
  have nonempty : u.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! no
    have zero : u.card = 0 := by omega
    simp [zero] at growth
  obtain ⟨j, pos, size⟩ := largest_color_fiber u c nonempty
  refine ⟨j, pos, ?_, ?_⟩
  · intro i hi l hl edge
    exact proper i l edge
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hl).2.symm)
  · have ratio : u.card / (u.filter (fun i => c i = j)).card ≤ k := by
      have cp := Finset.card_pos.mpr pos
      apply (Nat.div_le_iff_le_mul cp).mpr
      omega
    exact (Nat.pow_le_pow_left ratio _).trans bound

end KT17ColorFiber

#print axioms KT17ColorFiber.independent_fiber_for_parent
