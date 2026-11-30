import HighGirthResolutionTripleCover

namespace PEqualNP.SwitchSize

open PEqualNP.Outside.L_meta_61145 (Triple PortsFar)

def closeLabel (i : Fin 3) (j : Nat) : Nat :=
  if i = 0 ∧ j = 1 then 0 else j

def closeTriple (t : Triple) : Triple := fun i => closeLabel i (t i)

noncomputable def closedBoard (B : Finset Triple) : Finset Triple := by
  classical
  exact B.image closeTriple

theorem closeLabel_eq_or_ports {i : Fin 3} {a b : Nat}
    (eq : closeLabel i a = closeLabel i b) :
    a = b ∨ (i = 0 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) := by
  by_cases bank : i = 0
  · subst i
    by_cases left : a = 1
    · by_cases right : b = 1
      · exact Or.inl (left.trans right.symm)
      · exact Or.inr ⟨rfl, Or.inr ⟨left, by simpa [closeLabel, left, right] using eq.symm⟩⟩
    · by_cases right : b = 1
      · exact Or.inr ⟨rfl, Or.inl ⟨by simpa [closeLabel, left, right] using eq, right⟩⟩
      · exact Or.inl (by simpa [closeLabel, left, right] using eq)
  · exact Or.inl (by simpa [closeLabel, bank] using eq)

private theorem port_path_forbidden {h l : Nat} {B : Finset Triple} (far : PortsFar h B)
    (length : l+1 ≤ h) {e : Fin (l+1) → Triple} (rows : ∀ i, e i ∈ B)
    (steps : ∀ j : Fin l, ∃ i, e j.castSucc i = e j.succ i)
    (ends : (e 0 0 = 0 ∧ e (Fin.last l) 0 = 1) ∨
      (e 0 0 = 1 ∧ e (Fin.last l) 0 = 0)) : False := by
  rcases ends with ⟨start, finish⟩ | ⟨start, finish⟩
  · exact far l length ⟨e, rows, start, finish, steps⟩
  · refine far l length ⟨fun j => e j.rev, fun j => rows j.rev, ?_, ?_, ?_⟩
    · simpa only [Fin.rev_zero] using finish
    · simpa only [Fin.rev_last] using start
    · intro j
      obtain ⟨i, same⟩ := steps j.rev
      exact ⟨i, by simpa only [Fin.rev_castSucc, Fin.rev_succ] using same.symm⟩

theorem closeTriple_injOn {h : Nat} {B : Finset Triple} (h2 : 2 ≤ h)
    (far : PortsFar h B) : Set.InjOn closeTriple (B : Set Triple) := by
  intro u hu v hv eq
  funext i
  rcases closeLabel_eq_or_ports (congrFun eq i) with same | ⟨bank, ends⟩
  · exact same
  · subst i
    have shared : u 1 = v 1 := by
      simpa [closeTriple, closeLabel, show (1 : Fin 3) ≠ 0 by decide] using congrFun eq 1
    let e : Fin 2 → Triple := ![u, v]
    have rows (j : Fin 2) : e j ∈ B := by
      fin_cases j
      · exact hu
      · exact hv
    have steps (j : Fin 1) : ∃ i, e j.castSucc i = e j.succ i := by
      fin_cases j
      exact ⟨1, shared⟩
    exact (port_path_forbidden far h2 rows steps ends).elim

/-- Cut the cyclic sequence just after `bad` and keep all surviving links. -/
theorem opened_cycle_forbidden {h : Nat} {B : Finset Triple} (far : PortsFar h B)
    {l : Nat} (bound : l+2 ≤ h) (e : Fin (l+2) → Triple) (mem : ∀ j, e j ∈ B)
    (bad : Fin (l+2)) (adj : ∀ j, j ≠ bad → ∃ i, e j i = e (j+1) i)
    (ends : (e bad 0 = 0 ∧ e (bad+1) 0 = 1) ∨
      (e bad 0 = 1 ∧ e (bad+1) 0 = 0)) : False := by
  let order (j : Fin (l+2)) : Fin (l+2) := j + (bad + 1)
  have first : order 0 = bad + 1 := by simp [order]
  have last : order (Fin.last (l+1)) = bad := by
    change Fin.last (l+1) + (bad+1) = bad
    rw [add_left_comm, Fin.last_add_one, add_zero]
  have links (j : Fin (l+1)) : ∃ i, e (order j.castSucc) i = e (order j.succ) i := by
    have step : j.castSucc + 1 = j.succ := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one, Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt]
      omega
    have avoid : order j.castSucc ≠ bad := by
      intro eq
      have same : j.castSucc = Fin.last (l+1) := add_right_cancel (eq.trans last.symm)
      have eqVal := congrArg Fin.val same
      simp at eqVal
      omega
    obtain ⟨i, same⟩ := adj (order j.castSucc) avoid
    have next : order j.castSucc + 1 = order j.succ := by
      change (j.castSucc + (bad + 1)) + 1 = j.succ + (bad + 1)
      rw [← step]
      ac_rfl
    exact ⟨i, same.trans (congrArg (fun k => e k i) next)⟩
  refine port_path_forbidden far bound (e := fun j => e (order j)) (fun j => mem (order j)) links ?_
  simp only [first, last]
  rcases ends with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inr ⟨b, a⟩
  · exact Or.inl ⟨b, a⟩

end PEqualNP.SwitchSize
