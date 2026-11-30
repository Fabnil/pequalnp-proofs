import DropRankCircuitBound
import DropRankKSAT
import NearFischerCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (SIZE)
open PEqualNP.Outside.L_lib_823 (Cb)
open PEqualNP.Search (KSAT)

variable {n g s s' r : ℕ}

theorem NegationComputes.mono {f : (Fin n → Bool) → Bool}
    (compiled : NegationComputes s r f) (gates : s ≤ s') : NegationComputes s' r f := by
  obtain ⟨C,⟨fan,back,out,size⟩,limit,correct⟩ := compiled
  exact ⟨C,⟨fan,back,out,size.trans gates⟩,limit,correct⟩

/-- A size bound for 3-SAT yields a size bound at one NOT below Fischer's
general budget, whenever any circuit at that NOT budget exists. -/
theorem negation_compiles_one_below_fischer_of_ksat {f : (Fin n → Bool) → Bool} {q : Polynomial ℕ}
    (small : KSAT 3 ∈ SIZE q.eval) (source : Cb (Fin n) g f)
    (feasible : ∃ s, NegationComputes s n.log2 f) :
    NegationComputes (nearFischerGateBudget n (2^n.log2) g +
      saturatedNegationGateBudget n (2^n.log2) g (2*q.eval (dropKSATWordBudget n g)+3)) n.log2 f := by
  cases bottom : f (fun _ => false)
  · exact (negation_compiles_one_below_fischer source (Or.inr (Or.inl bottom))).mono
      (Nat.le_add_right _ _)
  · let M : ℕ := 2^n.log2
    have positive : 0 < M := by dsimp [M]; positivity
    have room : n < 2*M := by
      simpa [M,pow_succ,Nat.mul_comm] using (Nat.lt_log2_self (n := n))
    have slots : M ≤ n+1 := by
      by_cases nz : n = 0
      · simp [M,nz]
      · exact (Nat.log2_self_le nz).trans (Nat.le_succ n)
    obtain ⟨_,witness⟩ := feasible
    have rankFits (X : Fin n → Bool) : dropCount f X < M :=
      dropCount_lt_of_negationComputes witness X
    have thresholds (j : Fin M) :
        Cb (Fin n) (2*q.eval (dropKSATWordBudget n g)+3) (fun X => decide (j.val ≤ dropCount f X)) :=
      cb_drop_count_threshold_of_ksat small source (Nat.le_of_lt_succ (j.isLt.trans_le slots))
    have result := negation_compiles_with_bounded_rank (dropCount f) bottom (dropCount_mono f)
      (by
        intro X Y ordered one zero
        exact dropCount_lt_of_drop f ordered one zero)
      (dropCount_le_nearFischerRank f) rankFits positive room le_rfl source thresholds
    exact result.mono (Nat.le_add_left _ _)

end PEqualNP.ResolutionCover.SliceComparator
