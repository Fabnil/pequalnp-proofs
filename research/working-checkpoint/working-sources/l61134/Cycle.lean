import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61134.Cycle

theorem constant_of_injective (m : Nat) (p : Fin (m+1) → Bool)
    (h : Function.Injective (fun j : Fin (m+1) =>
      if p j then j.val else (j.val+1)%(m+1))) : ∀ j, p j = p 0 := by
  let idx (a : Nat) : Fin (m+1) := ⟨a % (m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have atVal (j : Fin (m+1)) : idx j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have atZero : idx 0 = 0 := by
    apply Fin.ext
    simp [idx]
  have atPeriod : idx (m+1) = 0 := by
    apply Fin.ext
    simp [idx]
  have step (a : Nat) (ha : p (idx a) = false) : p (idx (a+1)) = false := by
    cases hb : p (idx (a+1)) with
    | false => rfl
    | true =>
        have same : idx a = idx (a+1) := h (by simp [ha, hb, idx, Nat.mod_add_mod])
        have impossible : (false : Bool) = true :=
          ha.symm.trans ((congrArg p same).trans hb)
        cases impossible
  have forward (a b : Nat) (ha : p (idx a) = false) : p (idx (a+b)) = false := by
    induction b with
    | zero => simpa using ha
    | succ b ih => exact step (a+b) ih
  intro j
  by_cases h0 : p 0 = false
  · have hj := forward 0 j.val (atZero.symm ▸ h0)
    simpa [atVal, h0] using hj
  · cases hj : p j with
    | false =>
        have endFalse := forward j.val (m+1-j.val) (atVal j |>.symm ▸ hj)
        have endIndex : j.val + (m+1-j.val) = m+1 := by have := j.isLt; omega
        rw [endIndex, atPeriod] at endFalse
        exact (h0 endFalse).elim
    | true => cases hz : p 0 <;> simp_all

theorem injective_choice (m : Nat) (b : Bool) : Function.Injective
    (fun j : Fin (m+1) => if b then j.val else (j.val+1)%(m+1)) := by
  cases b with
  | true =>
      intro j k same
      exact Fin.ext (by simpa using same)
  | false =>
      intro j k same
      change (j.val+1)%(m+1) = (k.val+1)%(m+1) at same
      have undo (i : Fin (m+1)) : (((i.val+1)%(m+1))+m)%(m+1) = i.val := by
        rw [Nat.mod_add_mod, show i.val+1+m = i.val+(m+1) by omega]
        simp [Nat.mod_eq_of_lt i.isLt]
      exact Fin.ext ((undo j).symm.trans
        ((congrArg (fun v : Nat => (v+m)%(m+1)) same).trans (undo k)))

end PEqualNP.Outside.L_meta_61134.Cycle
