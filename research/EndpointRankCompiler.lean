import EmpiricalRankCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {n l e D K a : ℕ}
variable {f : (Fin n → Bool) → Bool}

/-- The sum of each sample's rank and its output bit. -/
def empiricalVoteRankSum (F : Fin l → (Fin n → Bool) → Bool)
    (R : Fin l → (Fin n → Bool) → ℕ) (X : Fin n → Bool) : ℕ :=
  ∑ j, (R j X+(F j X).toNat)

theorem empiricalVoteRankSum_eq (F : Fin l → (Fin n → Bool) → Bool)
    (R : Fin l → (Fin n → Bool) → ℕ) (X : Fin n → Bool) :
    empiricalVoteRankSum F R X = (∑ j, R j X) + ∑ j, (F j X).toNat :=
  Finset.sum_add_distrib

theorem monotone_computes_empiricalVoteRankSum
    (F : Fin l → (Fin n → Bool) → Bool) (R : Fin l → (Fin n → Bool) → ℕ)
    (bounded : ∀ j X, R j X < K) (guards : ∀ j i, MonotoneComputes a (rankGuard (R j) (F j) i))
    (k : ℕ) : MonotoneComputes (l*K*a+(l*K)*(l*K-1))
      (fun X => decide (k ≤ empiricalVoteRankSum F R X)) := by
  let Q (j : Fin l) (X : Fin n → Bool) := R j X+(F j X).toNat
  change MonotoneComputes _ (fun X => decide (k ≤ ∑ j, Q j X))
  apply monotone_of_rank_sum Q
  · intro j X
    have cap := bounded j X
    cases bit : F j X <;> simp [Q,bit] <;> omega
  · intro j i
    exact (guards j i).congr (rankGuard_eq_threshold_with_bit (R j) (F j) i)

theorem empiricalVoteRankSum_mono
    (F : Fin l → (Fin n → Bool) → Bool) (R : Fin l → (Fin n → Bool) → ℕ)
    (bounded : ∀ j X, R j X < K) (guards : ∀ j i, MonotoneComputes a (rankGuard (R j) (F j) i)) :
    Monotone (empiricalVoteRankSum F R) := by
  intro X Y ordered
  have test := monotone_computes_empiricalVoteRankSum F R bounded guards (empiricalVoteRankSum F R X)
  exact of_decide_eq_true (Bool.le_iff_imp.mp (test.monotone ordered) (by simp))

private theorem shifted_rank_test {A α w D k : ℕ}
    (width : 0 < w) (positive : 0 < k) (room : k ≤ D) :
    k ≤ min D ((A-α)/w) ↔ α+k*w ≤ A := by
  rw [le_min_iff,Nat.le_div_iff_mul_le width]
  have product := Nat.mul_pos positive width
  omega

/-- A lower anchor in the vote-rank sum allows a shift of the rank bins.
The last bin is fixed to zero, giving an even cap on the parity score. -/
theorem empirical_endpoint_completion_score_of_vote_range (P : (Fin n → Bool) → Prop)
    (F : Fin l → (Fin n → Bool) → Bool) (R : Fin l → (Fin n → Bool) → ℕ)
    (bounded : ∀ j X, R j X < K)
    (thresholds : ∀ j i, MonotoneComputes a (rankThreshold (R j) i))
    (guards : ∀ j i, MonotoneComputes a (rankGuard (R j) (F j) i))
    (errors : ∀ X, P X → (Finset.univ.filter (fun j => F j X ≠ f X)).card ≤ e)
    (margin : 0 < l-2*e) (base : ℕ) (baseHigh : l-e ≤ base)
    (positiveRoom : ∀ X, P X → f X = true →
      base ≤ empiricalVoteRankSum F R X ∧ empiricalVoteRankSum F R X < base+D*(l-2*e)) :
    ∃ fStar : (Fin n → Bool) → Bool, (∀ X, P X → fStar X = f X) ∧
      ∃ S : (Fin n → Bool) → ℕ, Monotone S ∧ (∀ X, S X ≤ 2*D) ∧
        (∀ X, S X % 2 = (fStar X).toNat) ∧
        ∀ k, MonotoneComputes (empiricalRankFromGuardsBudget l K a) (fun X => decide (k ≤ S X)) := by
  let w := l-2*e
  let α := base-(l-e)
  let A (X : Fin n → Bool) : ℕ := ∑ j, R j X
  let B := empiricalVoteRankSum F R
  let E (X : Fin n → Bool) := min D ((A X-α)/w)
  let fStar (X : Fin n → Bool) : Bool :=
    if E X = D then false else decide (α+E X*w+(l-e) ≤ B X)
  let lowerCut (i : ℕ) := if i = 0 then 0 else α+i*w
  let cost := l*K*a+(l*K)*(l*K-1)
  have zeroCut : α+(l-e) = base := Nat.sub_add_cancel baseHigh
  have gap : w+e = l-e := by dsimp [w]; omega
  have E_cap (X : Fin n → Bool) : E X ≤ D := min_le_left _ _
  have E_test (X : Fin n → Bool) (k : ℕ) (positive : 0 < k) (room : k ≤ D) :
      k ≤ E X ↔ α+k*w ≤ A X := shifted_rank_test margin positive room
  have E_lower (X : Fin n → Bool) (i : ℕ) (room : i ≤ D) :
      i ≤ E X ↔ lowerCut i ≤ A X := by
    by_cases zero : i = 0
    · simp [lowerCut,zero]
    · simp only [lowerCut,ite_eq_right zero]
      exact E_test X i (Nat.pos_of_ne_zero zero) room
  have E_next (X : Fin n → Bool) (openBin : E X < D) : A X < α+(E X+1)*w :=
    Nat.lt_of_not_ge fun high => Nat.not_succ_le_self _ ((E_test X _ (by omega) openBin).mpr high)
  have correct (X : Fin n → Bool) (promised : P X) : fStar X = f X := by
    have votes := empirical_ones F X (errors X promised)
    have voteSum : B X = A X + ∑ j, (F j X).toNat := empiricalVoteRankSum_eq F R X
    cases bit : f X
    · by_cases tail : E X = D
      · simp [fStar,tail]
      · have inside : E X < D := lt_of_le_of_ne (E_cap X) tail
        have last := E_next X inside
        rw [Nat.add_mul,one_mul] at last
        have few := votes.1 bit
        have score : ¬ (α+E X*w+(l-e) ≤ B X) := by omega
        simp [fStar,tail,score]
    · obtain ⟨overBase,belowTop⟩ := positiveRoom X promised bit
      change base ≤ B X at overBase
      change B X < base+D*w at belowTop
      have many := votes.2 bit
      have Dpos : 0 < D := by
        by_contra! nonpos
        have vanish : D = 0 := by omega
        simp only [vanish,zero_mul,add_zero] at belowTop
        omega
      have notTail : E X ≠ D := by
        intro tail
        have leaves := (E_test X D Dpos le_rfl).mp tail.ge
        omega
      have yes : α+E X*w+(l-e) ≤ B X := by
        by_cases first : E X = 0
        · rwa [first,zero_mul,add_zero,zeroCut]
        · have floor := (E_test X _ (Nat.pos_of_ne_zero first) (E_cap X)).mp le_rfl
          omega
      simp [fStar,notTail,yes]
  have A_test (k : ℕ) : MonotoneComputes cost (fun X => decide (k ≤ A X)) :=
    monotone_of_rank_sum R (fun j X => (bounded j X).le) thresholds k
  have B_test (k : ℕ) : MonotoneComputes cost (fun X => decide (k ≤ B X)) :=
    monotone_computes_empiricalVoteRankSum F R bounded guards k
  have falseTest : MonotoneComputes cost (fun _ : Fin n → Bool => false) := by
    apply (A_test (l*K+1)).congr
    intro X
    have cap : A X ≤ l*K := calc
      _ ≤ ∑ _ : Fin l, K := Finset.sum_le_sum fun j _ => (bounded j X).le
      _ = _ := by simp
    simp [show ¬ l*K+1 ≤ A X by omega]
  have cost_le : cost ≤ empiricalRankFromGuardsBudget l K a := by
    change cost ≤ 3*cost+2
    omega
  have E_tests (i : ℕ) : MonotoneComputes (empiricalRankFromGuardsBudget l K a) (rankThreshold E i) := by
    by_cases live : i < D
    · apply ((A_test (α+(i+1)*w)).mono cost_le).congr
      intro X
      apply Bool.eq_iff_iff.mpr
      simp only [rankThreshold,decide_eq_true_eq]
      exact (E_test X (i+1) (by omega) live).symm
    · apply (falseTest.mono cost_le).congr
      intro X
      have cap := E_cap X
      simp [rankThreshold,show ¬ i+1 ≤ E X by omega]
  have E_guards (i : ℕ) :
      MonotoneComputes (empiricalRankFromGuardsBudget l K a) (rankGuard E fStar i) := by
    by_cases live : i < D
    · apply (monotone_guard_test (A_test (α+(i+1)*w))
        (A_test (lowerCut i)) (B_test (α+i*w+(l-e)))).congr
      intro X
      apply Bool.eq_iff_iff.mpr
      simp only [rankGuard,rankThreshold,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        ← E_test X (i+1) (by omega) live,← E_lower X i live.le]
      rcases lt_trichotomy i (E X) with above | atRank | below
      · simp [Nat.succ_le_of_lt above]
      · simp [fStar,← atRank,Nat.ne_of_lt live]
      · simp [not_le_of_gt below,show ¬ i+1 ≤ E X by omega]
    · apply (falseTest.mono cost_le).congr
      intro X
      have cap := E_cap X
      have high : ¬ i+1 ≤ E X := by omega
      by_cases tail : E X = D
      · have outside : ¬ i+1 ≤ D := by omega
        simp [rankGuard,rankThreshold,fStar,tail,outside]
      · simp [rankGuard,rankThreshold,high,show ¬ i ≤ E X by omega]
  obtain ⟨mono,_,parity,scoreTests⟩ := monotone_parity_score_of_rank_guards E E_cap E_tests E_guards
  refine ⟨fStar,correct,parityScoreOfRank E fStar,mono,?_,parity,scoreTests⟩
  intro X
  have cap := E_cap X
  by_cases tail : E X = D
  · simp [parityScoreOfRank,fStar,tail]
  · cases value : fStar X <;> simp [parityScoreOfRank,value] <;> omega

/-- Anchors can be any comparable bounds on the promised inputs. The upper
anchor is used only through the bound on the span of the vote-rank sum. -/
theorem empirical_endpoint_completion_score_of_rankGuards (P : (Fin n → Bool) → Prop)
    (F : Fin l → (Fin n → Bool) → Bool) (R : Fin l → (Fin n → Bool) → ℕ)
    (bounded : ∀ j X, R j X < K)
    (thresholds : ∀ j i, MonotoneComputes a (rankThreshold (R j) i))
    (guards : ∀ j i, MonotoneComputes a (rankGuard (R j) (F j) i))
    (errors : ∀ X, P X → (Finset.univ.filter (fun j => F j X ≠ f X)).card ≤ e)
    (margin : 0 < l-2*e) {lo hi : Fin n → Bool}
    (anchors : ∀ X, P X → lo ≤ X ∧ X ≤ hi)
    (loHigh : l-e ≤ empiricalVoteRankSum F R lo)
    (span : empiricalVoteRankSum F R hi - empiricalVoteRankSum F R lo < D*(l-2*e)) :
    ∃ fStar : (Fin n → Bool) → Bool, (∀ X, P X → fStar X = f X) ∧
      ∃ S : (Fin n → Bool) → ℕ, Monotone S ∧ (∀ X, S X ≤ 2*D) ∧
        (∀ X, S X % 2 = (fStar X).toNat) ∧
        ∀ k, MonotoneComputes (empiricalRankFromGuardsBudget l K a) (fun X => decide (k ≤ S X)) := by
  apply empirical_endpoint_completion_score_of_vote_range P F R bounded thresholds guards errors
    margin (empiricalVoteRankSum F R lo) loHigh
  intro X promised _
  have mono := empiricalVoteRankSum_mono F R bounded guards
  obtain ⟨low,high⟩ := anchors X promised
  exact ⟨mono low,(mono high).trans_lt (by omega)⟩

theorem empirical_endpoint_completion_score_of_promised_anchors (P : (Fin n → Bool) → Prop)
    (F : Fin l → (Fin n → Bool) → Bool) (R : Fin l → (Fin n → Bool) → ℕ)
    (bounded : ∀ j X, R j X < K)
    (thresholds : ∀ j i, MonotoneComputes a (rankThreshold (R j) i))
    (guards : ∀ j i, MonotoneComputes a (rankGuard (R j) (F j) i))
    (errors : ∀ X, P X → (Finset.univ.filter (fun j => F j X ≠ f X)).card ≤ e)
    (margin : 0 < l-2*e) {lo hi : Fin n → Bool}
    (anchors : ∀ X, P X → lo ≤ X ∧ X ≤ hi) (loPromised : P lo) (loTrue : f lo = true)
    (span : empiricalVoteRankSum F R hi - empiricalVoteRankSum F R lo < D*(l-2*e)) :
    ∃ fStar : (Fin n → Bool) → Bool, (∀ X, P X → fStar X = f X) ∧
      ∃ S : (Fin n → Bool) → ℕ, Monotone S ∧ (∀ X, S X ≤ 2*D) ∧
        (∀ X, S X % 2 = (fStar X).toNat) ∧
        ∀ k, MonotoneComputes (empiricalRankFromGuardsBudget l K a) (fun X => decide (k ≤ S X)) := by
  apply empirical_endpoint_completion_score_of_rankGuards P F R bounded thresholds guards errors
    margin anchors ?_ span
  rw [empiricalVoteRankSum_eq]
  exact ((empirical_ones F lo (errors lo loPromised)).2 loTrue).trans (Nat.le_add_left _ _)

end PEqualNP.ResolutionCover.SliceComparator
