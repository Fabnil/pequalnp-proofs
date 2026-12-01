import ParityWitnessGraph

namespace PEqualNP.ResolutionCover.SliceComparator.ParityWitnessGraph

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {b : ℕ}

/-- The two data layers read even parity, with constant cuts on all other layers. -/
def explicitCut (i : Fin 7) (x : LayeredWord (width b)) : Bool :=
  if i.val ≤ 1 then true else if i.val = 2 ∨ i.val = 4 then even (readData false x) else false

theorem explicitCut_valid (b : ℕ) : LayeredGraphCut (graph b) (explicitCut (b:=b)) := by
  classical
  constructor
  · intro x _
    rfl
  · intro x _
    rfl
  · intro i x y accepted
    fin_cases i
    · simp [explicitCut]
    · have check := of_decide_eq_true accepted
      change Witness false (readData false x) (readWitness false x) ∧
        readData false x = readData false y at check
      have parity := check.1.even_eq
      rw [check.2,Bool.not_false] at parity
      simp [explicitCut,parity]
    · have check := of_decide_eq_true accepted
      change Witness true (readData false y) (readWitness false y) ∧
        readData false y = readData false x at check
      have parity := check.1.even_eq
      rw [check.2,Bool.not_true] at parity
      simp [explicitCut,parity]
    · simp [explicitCut]
    · have check := of_decide_eq_true accepted
      change Witness true (readData false y) (readWitness false y) ∧
        readData false y = readData false x at check
      have parity := check.1.even_eq
      rw [check.2,Bool.not_true] at parity
      simp [explicitCut,parity]
    · simp [explicitCut]

/-- A running XOR and one last negation compute even parity. -/
theorem cb_even (b : ℕ) : Cb (Fin b) (4*b+2) (even (b:=b)) := by
  have odd := Cb.bigXor (ι:=Fin b) (I:=Fin b) (s:=0)
    (φ:=fun j x => x j) (fun j => Cb.var j)
  rw [Fintype.card_fin] at odd
  apply (odd.not.mono (by omega)).congr
  intro x
  change (!(decide (hammingWeight x%2=1))) = even x
  rw [even_eq_weight]
  rcases Nat.mod_two_eq_zero_or_one (hammingWeight x) with parity | parity <;> simp [parity]

theorem cb_explicitCut (b : ℕ) (i : Fin 7) :
    Cb (Fin (width b)) (4*b+2) (explicitCut (b:=b) i) := by
  have constantBudget : (1 : ℕ) ≤ 4*b+2 := by omega
  by_cases early : i.val ≤ 1
  · exact ((Cb.const (ι:=Fin (width b)) true).mono constantBudget).congr
      (fun x => by simp [explicitCut,early])
  · by_cases dataLayer : i.val = 2 ∨ i.val = 4
    · have read : Cb (Fin (width b)) (4*b+2) (fun x => even (readData false x)) :=
        Cmp.sel (dataPort false) (cb_even b)
      exact read.congr (fun x => by simp [explicitCut,early,dataLayer])
    · exact ((Cb.const (ι:=Fin (width b)) false).mono constantBudget).congr
        (fun x => by simp [explicitCut,early,dataLayer])

end PEqualNP.ResolutionCover.SliceComparator.ParityWitnessGraph
