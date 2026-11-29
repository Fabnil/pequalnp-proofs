namespace PEqualNP.Outside.L_meta_61162.Modular

theorem avoid_zero (s : Nat) : Base.avoid s 0 = s.factorial := by
  let : ∀ P : Prop, Decidable P := Classical.propDecidable
  unfold Base.avoid
  rw [Finset.filter_true_of_mem (fun _ _ i hi => (Nat.not_lt_zero i.val hi).elim),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem vanish {M d s k : Nat} (hd : M ∣ d.factorial) (h : k + d ≤ s) :
    M ∣ Base.avoid s k := by
  induction k generalizing s with
  | zero =>
      rw [avoid_zero]
      exact hd.trans (Nat.factorial_dvd_factorial (by omega))
  | succ k ih =>
      cases s with
      | zero => omega
      | succ s =>
          have drop := ih (s := s) (by omega)
          apply (Nat.dvd_add_iff_left drop).mpr
          rw [Recurrence.step s k (by omega)]
          exact ih (s := s+1) (by omega)

theorem critical {M d s k : Nat} (hd : M ∣ d.factorial) (hpos : 0 < d)
    (hmin : ∀ j < d, ¬ M ∣ j.factorial) (h : k + d = s + 1) :
    ¬ M ∣ Base.avoid s k := by
  induction k generalizing s with
  | zero =>
      rw [avoid_zero]
      exact hmin s (by omega)
  | succ k ih =>
      cases s with
      | zero => omega
      | succ s =>
          intro hdiv
          have drop : M ∣ Base.avoid (s+1) k := vanish hd (by omega)
          rw [← Recurrence.step s k (by omega)] at drop
          exact ih (s := s) (by omega) ((Nat.dvd_add_iff_right hdiv).mpr drop)

theorem d_ge_two {M d : Nat} (hM : 2 ≤ M) (hd : M ∣ d.factorial) : 2 ≤ d := by
  by_contra hn
  have hd' : d = 0 ∨ d = 1 := by omega
  rcases hd' with rfl | rfl <;> simp [Nat.dvd_one] at hd <;> omega

end PEqualNP.Outside.L_meta_61162.Modular
