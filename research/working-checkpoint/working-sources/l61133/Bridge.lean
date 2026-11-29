import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker
import PEqualNP.Library.LRAT.PromiseN

namespace PEqualNP.Outside.L_meta_61133

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT

def rows : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24]

def target (r : Nat) : Bool := (197438 : Nat).testBit r

private theorem rowsBound : ∀ r ∈ rows, r < 2 ^ 5 := by
  have checked : rows.all (fun r => decide (r < 2 ^ 5)) = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp checked r hr)

private theorem rowPair (r : Nat) (hr : r ∈ rows) :
    ∃ i j : Fin 5,
      (List.ofFn fun k : Fin 5 => r.testBit k.val) =
        (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) ∧
      (17043551 : Nat).testBit (5 * min i.val j.val + max i.val j.val) = target r := by
  have checked : rows.all (fun q => decide (∃ i j : Fin 5,
      (List.ofFn fun k : Fin 5 => q.testBit k.val) =
        (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) ∧
      (17043551 : Nat).testBit (5 * min i.val j.val + max i.val j.val) = target q)) =
      true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r hr)

theorem finish (hU : ¬ FormulaSat (LinkN.enc2 5 7 target rows)) :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ 7 ∧ ∀ i j : Fin 5,
        C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) =
          (17043551 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, hFan, hCap, hEval⟩
  have ev (r : Nat) (hr : r ∈ rows) :
      C.eval (List.ofFn fun k : Fin 5 => r.testBit k.val) = target r := by
    rcases rowPair r hr with ⟨i, j, hrow, hout⟩
    rw [hrow, hEval i j, hout]
  have lower := PromiseN.promiseN_lower 5 7 target rows rowsBound hU C hFan ev
  exact (Nat.not_succ_le_self 7) (lower.trans hCap)

end PEqualNP.Outside.L_meta_61133
