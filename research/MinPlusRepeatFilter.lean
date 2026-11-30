import MinPlusDegreeProbe

namespace PEqualNP.ResolutionCover.MinPlus

open scoped BigOperators

/-- The unit charge is waived on the guessed rows. Forbidden rows still
cost more than the entire threshold, including forbidden guessed rows. -/
noncomputable def repeatFilterCost {V : Type} (D : Finset V) (v : V) : ℕ := by
  classical
  exact if v ∈ D then 0 else 1

noncomputable def AffineForm.repeatedRows {V : Type} [Fintype V] (f : AffineForm V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => 1 < f.coeff v

@[simp] theorem AffineForm.mem_repeatedRows {V : Type} [Fintype V] (f : AffineForm V) (v : V) :
    v ∈ f.repeatedRows ↔ 1 < f.coeff v := by
  simp [AffineForm.repeatedRows]

noncomputable def AffineForm.repeatProbe {V : Type} [Fintype V] (f : AffineForm V)
    (D : Finset V) (q : ℕ) (allow : V → Bool) : ℕ :=
  (q+1)*f.bias + ∑ v, f.coeff v * (if allow v then repeatFilterCost D v else q+1)

theorem AffineForm.cast_repeatProbe {V : Type} [Fintype V] (f : AffineForm V)
    (D : Finset V) (q : ℕ) (allow : V → Bool) :
    (f.repeatProbe D q allow : ℝ) = f.evalScaled (q+1)
      (fun v => if allow v then (repeatFilterCost D v : ℝ) else ((q+1 : ℕ) : ℝ)) := by
  rw [AffineForm.repeatProbe, Nat.cast_add, Nat.cast_sum, AffineForm.evalScaled]
  congr 1
  exact Finset.sum_congr rfl (fun v _ => by cases allow v <;> simp)

/-- A passing branch uses at most `q` different rows and all its rows are
allowed. Each discounted row accounts for at most one member of its support. -/
theorem AffineForm.repeatProbe_sound {V : Type} [Fintype V] (f : AffineForm V)
    (D : Finset V) (q : ℕ) (allow : V → Bool) (room : D.card ≤ q)
    (small : f.repeatProbe D q allow ≤ q-D.card) :
    f.bias = 0 ∧ f.support.card ≤ q ∧ ∀ v ∈ f.support, allow v = true := by
  classical
  let charge (v : V) := f.coeff v * (if allow v then repeatFilterCost D v else q+1)
  change (q+1)*f.bias + ∑ v, charge v ≤ q-D.card at small
  have bias : f.bias = 0 := by
    by_contra nonzero
    have large := Nat.mul_le_mul_left (q+1) (Nat.succ_le_of_lt (Nat.pos_of_ne_zero nonzero))
    rw [Nat.mul_one] at large
    omega
  have allowed (v) (used : v ∈ f.support) : allow v = true := by
    cases b : allow v
    · have positive := Nat.succ_le_of_lt ((f.mem_support v).mp used)
      have large : q+1 ≤ charge v := by
        simpa [charge, b] using Nat.mul_le_mul_right (q+1) positive
      have summand := Finset.single_le_sum (f := charge) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega
    · rfl
  have outside : (f.support \ D).card ≤ ∑ v, charge v := calc
    _ = ∑ _v ∈ f.support \ D, (1 : ℕ) := by simp
    _ ≤ ∑ v ∈ f.support \ D, charge v := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨used, outside⟩ := Finset.mem_sdiff.mp hv
      have positive := Nat.succ_le_of_lt ((f.mem_support v).mp used)
      simpa [charge, allowed v used, repeatFilterCost, outside] using positive
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have split := Finset.card_sdiff_add_card_inter f.support D
  have shared : (f.support ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
  exact ⟨bias, by omega, allowed⟩

/-- Guessing a size-`k` subset of the `q` selected rows that contains all
repeated rows makes every other selected row cost at most one. -/
theorem AffineForm.repeatProbe_complete {V : Type} [Fintype V] (f : AffineForm V)
    (D S : Finset V) (q : ℕ) (allow : V → Bool) (bias : f.bias = 0)
    (contained : f.support ⊆ S) (permitted : ∀ v ∈ S, allow v = true)
    (guessed : D ⊆ S) (repeats : f.repeatedRows ⊆ D) (size : S.card = q) :
    f.repeatProbe D q allow ≤ q-D.card := by
  classical
  let charge (v : V) := f.coeff v * (if allow v then repeatFilterCost D v else q+1)
  change (q+1)*f.bias + ∑ v, charge v ≤ q-D.card
  have onlyOutside : ∑ v ∈ S \ D, charge v = ∑ v, charge v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ absent
    by_cases used : v ∈ f.support
    · have selected := contained used
      have discount : v ∈ D := by simpa [Finset.mem_sdiff, selected] using absent
      simp [charge, permitted v selected, repeatFilterCost, discount]
    · have zero := Nat.eq_zero_of_not_pos (fun positive => used ((f.mem_support v).mpr positive))
      simp [charge, zero]
  rw [bias, Nat.mul_zero, zero_add, ← onlyOutside]
  calc
    _ ≤ ∑ _v ∈ S \ D, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨selected, outside⟩ := Finset.mem_sdiff.mp hv
      have unit : f.coeff v ≤ 1 := le_of_not_gt (fun many => outside (repeats ((f.mem_repeatedRows v).mpr many)))
      simpa [charge, permitted v selected, repeatFilterCost, outside] using unit
    _ = (S \ D).card := by simp
    _ = _ := by rw [Finset.card_sdiff_of_subset guessed, size]

end PEqualNP.ResolutionCover.MinPlus
