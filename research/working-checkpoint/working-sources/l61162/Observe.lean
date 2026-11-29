namespace PEqualNP.Outside.L_meta_61162.Observe

open Donor.Co61155Model Donor.Co61155Cut Donor.Co61155Factor Donor.Co61155Probe Finset

noncomputable def count {N : ℕ} (A : Shore N) (M : ℕ) (D Y : Board N) : ℕ :=
  (entire (univ \ D) Y A A).card % M

noncomputable def minor {N : ℕ} (M : ℕ) (D : Board N) (U V : Shore N) : ℕ :=
  (pieces (univ \ D) U V).card % M

theorem observation_iff {N : ℕ} (A : Shore N) (M : ℕ) (D E : Board N) :
    (∀ Y, count A M D Y = count A M E Y) ↔
      ∀ U V, Admissible A A U V → minor M D U V = minor M E U V := by
  classical
  constructor
  · intro h U V good
    obtain ⟨Y,_,hy⟩ := probes A A U V good
    simpa only [count,minor,hy] using h Y
  · intro h Y
    let fd (p : Shore N × Shore N) := (pieces (univ \ D) p.1 p.2).card * (outerPieces Y A A p).card
    let fe (p : Shore N × Shore N) := (pieces (univ \ E) p.1 p.2).card * (outerPieces Y A A p).card
    have sumEq : ∑ p ∈ keySet A A, fd p % M = ∑ p ∈ keySet A A, fe p % M := by
      apply Finset.sum_congr rfl
      intro p hp
      exact Nat.ModEq.mul_right _ (h _ _ ((mem_keySet _ _ _).mp hp))
    calc
      count A M D Y = (∑ p ∈ keySet A A, fd p) % M :=
        congrArg (fun v => v % M) (factor (univ \ D) Y A A)
      _ = (∑ p ∈ keySet A A, fd p % M) % M := Finset.sum_nat_mod _ _ _
      _ = (∑ p ∈ keySet A A, fe p % M) % M := congrArg (fun v : ℕ => v % M) sumEq
      _ = (∑ p ∈ keySet A A, fe p) % M := (Finset.sum_nat_mod _ _ _).symm
      _ = count A M E Y := congrArg (fun v => v % M) (factor (univ \ E) Y A A).symm

theorem observation_zero {N : ℕ} {A : Shore N} {M : ℕ} {D : Board N}
    (h : ∀ U V, Admissible A A U V → minor M D U V = 0) (Y : Board N) :
    count A M D Y = 0 := by
  classical
  rw [count,factor]
  apply Nat.dvd_iff_mod_eq_zero.mp
  apply Finset.dvd_sum
  intro p hp
  exact dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.mpr (h _ _ ((mem_keySet _ _ _).mp hp))) _

end PEqualNP.Outside.L_meta_61162.Observe
