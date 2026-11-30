import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {a b k : ℕ}

/-- Set the first `t` bits in order, keeping all later bits at their initial value. -/
def branchPrefix (D : Fin b → (Fin a → Bool) → (Fin b → Bool) → Bool) (x : Fin a → Bool) :
    ℕ → Fin b → Bool
  | 0 => fun _ => false
  | t+1 =>
      let prev := branchPrefix D x t
      if fit : t < b then
        let i : Fin b := ⟨t,fit⟩
        Function.update prev i (D i x prev)
      else prev

@[simp] theorem branchPrefix_zero (D : Fin b → (Fin a → Bool) → (Fin b → Bool) → Bool)
    (x : Fin a → Bool) : branchPrefix D x 0 = fun _ => false := rfl

@[simp] theorem branchPrefix_succ (D : Fin b → (Fin a → Bool) → (Fin b → Bool) → Bool)
    (x : Fin a → Bool) (i : Fin b) :
    branchPrefix D x (i.val+1) = Function.update (branchPrefix D x i.val) i
      (D i x (branchPrefix D x i.val)) := by
  simp [branchPrefix,i.isLt]

def branchSelector (D : Fin b → (Fin a → Bool) → (Fin b → Bool) → Bool) (x : Fin a → Bool) :
    Fin b → Bool := branchPrefix D x b

private theorem cmp_branch_update (D : Fin b → (Fin a → Bool) → (Fin b → Bool) → Bool)
    (i : Fin b) (compiled : Cb (Fin a ⊕ Fin b) k (fun w => D i (w ∘ Sum.inl) (w ∘ Sum.inr))) :
    Cmp (Fin a ⊕ Fin b) (Fin b) k (fun w =>
      Function.update (w ∘ Sum.inr) i (D i (w ∘ Sum.inl) (w ∘ Sum.inr))) := by
  let ports : Fin b → (Fin a ⊕ Fin b) ⊕ Unit :=
    fun j => if j = i then .inr () else .inl (.inr j)
  apply Cmp.congr ((Cmp.keep compiled).comp (Cmp.wire ports))
  intro w j
  by_cases updated : j = i
  · subst j
    simp [ports]
  · simp [ports,updated,Function.update_of_ne]

/-- Append each tested bit once and reuse all the previously computed wires. -/
theorem cmp_branchPrefix (D : Fin b → (Fin a → Bool) → (Fin b → Bool) → Bool)
    (compiled : ∀ i, Cb (Fin a ⊕ Fin b) k (fun w => D i (w ∘ Sum.inl) (w ∘ Sum.inr)))
    (t : ℕ) (within : t ≤ b) :
    Cmp (Fin a) (Fin b) (1+t*k) (fun x => branchPrefix D x t) := by
  induction t with
  | zero =>
    simpa only [Nat.zero_mul,branchPrefix_zero] using
      Cmp.comp (Cb.const (ι := Fin a) false) (Cmp.wire (fun _ : Fin b => ()))
  | succ t ih =>
    let i : Fin b := ⟨t,by omega⟩
    have prior := ih (by omega)
    have built := (Cmp.keep prior).comp (cmp_branch_update D i (compiled i))
    have cost : (1+t*k)+k ≤ 1+(t+1)*k := by
      simp [Nat.add_mul,Nat.add_assoc]
    apply Cmp.congr (built.mono cost)
    intro x j
    exact (congrFun (branchPrefix_succ D x i) j).symm

theorem cmp_branchSelector (D : Fin b → (Fin a → Bool) → (Fin b → Bool) → Bool)
    (compiled : ∀ i, Cb (Fin a ⊕ Fin b) k (fun w => D i (w ∘ Sum.inl) (w ∘ Sum.inr))) :
    Cmp (Fin a) (Fin b) (1+b*k) (branchSelector D) :=
  cmp_branchPrefix D compiled b le_rfl

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
