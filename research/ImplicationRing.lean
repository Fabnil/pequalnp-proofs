import Mathlib.Data.Fin.Basic

namespace ImplicationRing

theorem constant_of_cycle {n : ℕ} (a : Fin (n+2) → Bool)
    (h : ∀ i, a i = true → a (i+1) = true) (j : Fin (n+2)) :
    a j = a 0 := by
  have forward (l r : ℕ) (hr : r < n+2) (hlr : l ≤ r)
      (start : a ⟨l,by omega⟩ = true) : a ⟨r,hr⟩ = true := by
    induction r generalizing l with
    | zero =>
      have e : l = 0 := by omega
      subst l
      exact start
    | succ r ih =>
      by_cases he : l = r+1
      · subst l
        exact start
      · have hr' : r < n+2 := by omega
        have hs : a ⟨r,hr'⟩ = true := ih l hr' (by omega) start
        have hsucc : (⟨r,hr'⟩ : Fin (n+2))+1 = ⟨r+1,hr⟩ := by
          apply Fin.ext
          rw [Fin.val_add, Fin.val_one]
          exact Nat.mod_eq_of_lt hr
        exact hsucc ▸ h ⟨r,hr'⟩ hs
  let last : Fin (n+2) := ⟨n+1,by omega⟩
  have wrap : last+1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one]
    change (n+2) % (n+2) = 0
    exact Nat.mod_self _
  by_cases h0 : a 0 = true
  · exact (forward 0 j.val j.isLt (Nat.zero_le _) h0).trans h0.symm
  · have hnotj : a j ≠ true := by
      intro hj
      have hlast : a last = true := forward j.val last.val last.isLt (by
        dsimp [last]
        have := j.isLt
        omega) hj
      exact h0 (wrap ▸ h last hlast)
    simp only [Bool.not_eq_true] at h0 hnotj
    exact hnotj.trans h0.symm

theorem iff_constant {n : ℕ} (a : Fin (n+2) → Bool) :
    (∀ i, a i = true → a (i+1) = true) ↔ a = fun _ => a 0 := by
  constructor
  · intro h
    exact funext (constant_of_cycle a h)
  · intro he i hi
    exact ((congrFun he (i+1)).trans (congrFun he i).symm).trans hi

end ImplicationRing
