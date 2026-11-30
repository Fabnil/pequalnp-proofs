import CriticalPairLayout

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open scoped BigOperators

variable {m n : ℕ}

private def markedPort (p : ℕ) (z : Fin m → Bool) (i : Fin m) : Fin (6*m+p) :=
  dataPort i (if z i then 1 else 0)

private def unmarkedPort (p : ℕ) (z : Fin m → Bool) (i : Fin m) : Fin (6*m+p) :=
  dataPort i (if z i then 0 else 1)

/-- Clear the unique true rail of the selected data pair. -/
def pivotBelow (p : ℕ) (z : Fin m → Bool) (i : Fin m) : Fin (6*m+p) → Bool :=
  Function.update (pivotWord p z) (markedPort p z i) false

/-- Set the unique false rail of the selected data pair. -/
def pivotAbove (p : ℕ) (z : Fin m → Bool) (i : Fin m) : Fin (6*m+p) → Bool :=
  Function.update (pivotWord p z) (unmarkedPort p z i) true

private theorem same_data_port {p : ℕ} {i j : Fin m} {b c : Fin 2} :
    dataPort (p := p) i b = dataPort (p := p) j c ↔ i = j ∧ b = c := by
  simp [dataPort]

private theorem markedPort_true (p : ℕ) (z : Fin m → Bool) (i : Fin m) :
    pivotWord p z (markedPort p z i) = true := by
  cases bit : z i <;> simp [markedPort,pivotWord,bit]

private theorem unmarkedPort_false (p : ℕ) (z : Fin m → Bool) (i : Fin m) :
    pivotWord p z (unmarkedPort p z i) = false := by
  cases bit : z i <;> simp [unmarkedPort,pivotWord,bit]

@[simp] theorem pivotBelow_dataPort (p : ℕ) (z : Fin m → Bool) (i : Fin m) (b : Fin 2) :
    pivotBelow p z i (dataPort (p := p) i b) = false := by
  fin_cases b <;> cases bit : z i <;>
    simp [pivotBelow,markedPort,pivotWord,Function.update_apply,same_data_port,bit]

@[simp] theorem pivotAbove_dataPort (p : ℕ) (z : Fin m → Bool) (i : Fin m) (b : Fin 2) :
    pivotAbove p z i (dataPort (p := p) i b) = true := by
  fin_cases b <;> cases bit : z i <;>
    simp [pivotAbove,unmarkedPort,pivotWord,Function.update_apply,same_data_port,bit]

theorem pivotBelow_le_pivot (p : ℕ) (z : Fin m → Bool) (i : Fin m) :
    pivotBelow p z i ≤ pivotWord p z := by
  intro j
  by_cases same : j = markedPort p z i
  · subst j
    simp [pivotBelow]
  · simp [pivotBelow,Function.update_of_ne same]

theorem pivot_le_pivotAbove (p : ℕ) (z : Fin m → Bool) (i : Fin m) :
    pivotWord p z ≤ pivotAbove p z i := by
  intro j
  by_cases same : j = unmarkedPort p z i
  · subst j
    simp [pivotAbove]
  · simp [pivotAbove,Function.update_of_ne same]

private theorem hammingWeight_update (X : Fin n → Bool) (i : Fin n) (bit : Bool) :
    hammingWeight (Function.update X i bit)+(X i).toNat = hammingWeight X+bit.toNat := by
  have count (Y : Fin n → Bool) : hammingWeight Y = ∑ j, (Y j).toNat := calc
    _ = ∑ j, if Y j = true then (1 : ℕ) else 0 := by
      simpa only [hammingWeight,Nat.cast_id] using
        (Finset.sum_boole (R := ℕ) (fun j => Y j = true) Finset.univ).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      cases Y j <;> rfl
  have unchanged :
      (∑ j ∈ Finset.univ.erase i, (Function.update X i bit j).toNat) =
        ∑ j ∈ Finset.univ.erase i, (X j).toNat := by
    apply Finset.sum_congr rfl
    intro j inRest
    rw [Function.update_of_ne (Finset.mem_erase.mp inRest).1]
  have new := Finset.sum_erase_add Finset.univ (fun j => (Function.update X i bit j).toNat)
    (Finset.mem_univ i)
  have old := Finset.sum_erase_add Finset.univ (fun j => (X j).toNat) (Finset.mem_univ i)
  rw [Function.update_self,unchanged] at new
  rw [count,count,← new,← old]
  omega

theorem pivotBelow_weight (p : ℕ) (z : Fin m → Bool) (i : Fin m) :
    hammingWeight (pivotBelow p z i)+1 = 3*m := by
  simpa only [pivotBelow,markedPort_true,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,
    pivotWord_weight] using hammingWeight_update (pivotWord p z) (markedPort p z i) false

theorem pivotAbove_weight (p : ℕ) (z : Fin m → Bool) (i : Fin m) :
    hammingWeight (pivotAbove p z i) = 3*m+1 := by
  simpa only [pivotAbove,unmarkedPort_false,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,
    pivotWord_weight] using hammingWeight_update (pivotWord p z) (unmarkedPort p z i) true

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
