import CriticalPairTransfer
import PromisedDropChain
import CheckpointRankAverage

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open scoped BigOperators

variable {m p M : ℕ} {V W : PairVerifier m}

/-- A separator bounds all descent chains at arbitrary odd cube length. -/
theorem pairParity_total_drop_bound (positive : 0 < m) (shape : 6*m+p+1 = 2*M)
    {d : (Fin m → Bool) → Bool} (separates : Separates V W d) (q : ℕ)
    (chain : Nonempty (PromisedDrops (fun _ => True) (pairParity p V W) q (fun _ => true))) :
    q < M := by
  obtain ⟨D⟩ := chain
  let bot : Fin (6*m+p) → Bool := fun _ => false
  let top : Fin (6*m+p) → Bool := fun _ => true
  let f := pairParity p V W
  let c := separatorCut p d
  let R := criticalRankOfCut f c
  have cut : CriticalCut f c := pairParity_cut_of_separator positive separates
  have cap : R top < M := criticalRankOfCut_lt f c cut shape top
  have order (X : Fin (6*m+p) → Bool) : bot ≤ X := fun i => Bool.false_le (X i)
  have gap := intact_drops_le_rank_gap bot top (order top) D.left D.right
    (fun i => order (D.left i)) D.up D.before (fun _ _ earlier => D.ordered earlier)
    f R (criticalRankOfCut_mono f c cut)
    (fun _ _ step one zero => criticalRankOfCut_lt_of_drop f c cut step one zero)
  have left (i : Fin q) : f (D.left i) = true := D.left_true i
  have right (i : Fin q) : f (D.right i) = false := D.right_false i
  simp only [left,right,eq_self,true_and,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at gap
  have lo : 0 ≤ (R bot : ℝ) := Nat.cast_nonneg _
  have hi : (R top : ℝ) < (M : ℝ) := by exact_mod_cast cap
  have realCount : (q : ℝ) < (M : ℝ) := by linarith
  exact_mod_cast realCount

/-- For two verifiers that ignore the data, disjointness is exactly the
absence of accepting witnesses for both verifiers. -/
theorem constant_verifiers_disjoint_iff (L R : (Fin m → Bool) → Bool) :
    DisjointWitnesses (fun _ => L) (fun _ => R) ↔
      ¬ ((∃ u, L u = true) ∧ (∃ v, R v = true)) := by
  constructor
  · rintro disjoint ⟨⟨u,yes⟩,⟨v,right⟩⟩
    simpa [right] using disjoint (fun _ => false) u v yes
  · intro exclusive _ u v yes
    apply Bool.eq_false_of_not_eq_true
    intro right
    exact exclusive ⟨⟨u,yes⟩,⟨v,right⟩⟩

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
