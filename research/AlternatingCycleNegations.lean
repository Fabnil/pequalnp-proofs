import AlternatingCycleCut
import RankGuardReverse

namespace PEqualNP.ResolutionCover.SliceComparator.AlternatingCycleCut

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

variable {m s t : ℕ}

private theorem separator_notCount_ge (positive : 0 < m) (even : m % 2 = 0)
    (C : Circuit) (fit : Admissible m s C)
    (separator : Separates (m := m) (fun X => C.eval (input X))) :
    m / 2 + 1 ≤ 2 ^ notCount C := by
  let R := notTranscriptRank m C
  obtain ⟨mono, drops⟩ := notTranscriptRank_order C fit
  have prefix_mono : Monotone (prefixWord (m := m)) := by
    intro k l order i
    apply Bool.le_iff_imp.mpr
    intro on
    exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true on) order)
  have count (j : ℕ) (within : 2*j ≤ m) : j ≤ R (prefixWord (2*j)) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have earlier := ih (by omega : 2*j ≤ m)
      have yes : C.eval (input (prefixWord (m := m) (2*j))) = true :=
        (separator_on_prefix positive even separator (by omega : 2*j ≤ m)).trans
          (decide_eq_true (by omega))
      have no : C.eval (input (prefixWord (m := m) (2*j+1))) = false :=
        (separator_on_prefix positive even separator (by omega : 2*j+1 ≤ m)).trans
          (decide_eq_false (by omega))
      have rise := drops (prefix_mono (by omega : 2*j ≤ 2*j+1)) yes no
      have next := mono (prefix_mono (by omega : 2*j+1 ≤ 2*(j+1)))
      dsimp only [R] at earlier ⊢
      omega
  have lower := count (m/2) (by omega)
  have upper : R (prefixWord (2*(m/2))) < 2^notCount C := notTranscriptRank_lt C _
  omega

/-- A circuit for the middle cut has at least one rank increase per pair of cycle bits. -/
theorem cut_middle_notCount_ge (positive : 0 < m) (even : m % 2 = 0)
    {c : Fin 3 → LayeredWord m → Bool} (cut : LayeredGraphCut (graph m) c)
    (C : Circuit) (fit : Admissible m s C) (correct : ∀ X, C.eval (input X) = c 1 X) :
    m / 2 + 1 ≤ 2 ^ notCount C := by
  have separates := middle_separates cut
  exact separator_notCount_ge positive even C fit
    ⟨fun X yes => (correct X).trans (separates.1 X yes),
      fun X no => (correct X).trans (separates.2 X no)⟩

theorem cut_middle_negation_budget_ge (positive : 0 < m) (even : m % 2 = 0)
    {c : Fin 3 → LayeredWord m → Bool} (cut : LayeredGraphCut (graph m) c)
    (compiled : NegationComputes s t (c 1)) : m / 2 + 1 ≤ 2 ^ t := by
  obtain ⟨C, fit, limit, correct⟩ := compiled
  exact (cut_middle_notCount_ge positive even cut C fit correct).trans
    (Nat.pow_le_pow_right (by decide) limit)

end PEqualNP.ResolutionCover.SliceComparator.AlternatingCycleCut
