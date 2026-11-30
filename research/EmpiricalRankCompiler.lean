import RankProbeRobust

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (Monotone2)
open scoped BigOperators

variable {n l e D K a s t : ℕ}
variable {f : (Fin n → Bool) → Bool}

def empiricalRankFromGuardsBudget (l K a : ℕ) : ℕ :=
  let N := l*K
  3*(N*a+N*(N-1))+2

def empiricalRankGateBudget (l s t : ℕ) : ℕ :=
  empiricalRankFromGuardsBudget l (2^t) (s+t)

private def guardCircuit : Circuit := ⟨[⟨.and,[0,1]⟩,⟨.or,[2,3]⟩],4⟩

private theorem guardCircuit_mono : Monotone2 guardCircuit := by
  intro g mem
  have forms : g = ⟨.and,[0,1]⟩ ∨ g = ⟨.or,[2,3]⟩ := by
    simpa [guardCircuit] using mem
  rcases forms with rfl | rfl <;> simp

private theorem guard_value (x y z : Bool) : guardCircuit.eval [x,y,z] = (z || (x && y)) := by
  cases x <;> cases y <;> cases z <;> rfl

private theorem monotone_guard_test {p q r : (Fin n → Bool) → Bool}
    (hp : MonotoneComputes a p) (hq : MonotoneComputes a q) (hr : MonotoneComputes a r) :
    MonotoneComputes (3*a+2) (fun X => p X || (q X && r X)) := by
  let tests : Fin 3 → (Fin n → Bool) → Bool := ![q,r,p]
  have fits (i : Fin 3) : MonotoneComputes a (tests i) := by
    fin_cases i
    · exact hq
    · exact hr
    · exact hp
  let source (i : Fin 3) : Bool ⊕ (Fin n ⊕ Fin 3) := .inr (.inr i)
  have built := MinPlus.monotone_decides_substitute tests fits source guardCircuit guardCircuit_mono
  change MonotoneComputes (3*a+2) _ at built
  apply built.congr
  intro X
  have feeds : (List.ofFn fun j => (source j).elim id (Sum.elim X (fun i => tests i X))) =
      [q X,r X,p X] := by
    simp [source,tests,List.ofFn_succ]
  rw [feeds,guard_value]

private theorem rankGuard_eq_threshold_with_bit (R : (Fin n → Bool) → ℕ)
    (f : (Fin n → Bool) → Bool) (i : ℕ) (X : Fin n → Bool) :
    rankGuard R f i X = rankThreshold (fun X => R X+(f X).toNat) i X := by
  apply Bool.eq_iff_iff.mpr
  simp only [rankGuard,rankThreshold,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  cases f X
  · simp
  · simp
    omega

private theorem empirical_ones (F : Fin l → (Fin n → Bool) → Bool) (X : Fin n → Bool)
    (errors : (Finset.univ.filter (fun j => F j X ≠ f X)).card ≤ e) :
    (f X = false → (∑ j, (F j X).toNat) ≤ e) ∧
    (f X = true → l-e ≤ ∑ j, (F j X).toNat) := by
  have count : (∑ j, (F j X).toNat) =
      (Finset.univ.filter (fun j => F j X = true)).card := calc
    _ = ∑ j, if F j X = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      cases F j X <;> rfl
    _ = _ := by simp
  constructor
  · intro zero
    rw [count]
    simpa only [zero,ne_eq,Bool.not_eq_false] using errors
  · intro one
    have partition := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin l))) (fun j => F j X = true)
    rw [Finset.card_univ,Fintype.card_fin] at partition
    simp only [one,ne_eq] at errors
    omega

private theorem quotient_guard (A B i : ℕ) (margin : 0 < l-2*e) :
    (decide ((i+1)*(l-2*e) ≤ A) ||
      (decide (i*(l-2*e) ≤ A) && decide (i*(l-2*e)+(l-e) ≤ B))) =
      (decide (i+1 ≤ A/(l-2*e)) || (decide (i ≤ A/(l-2*e)) &&
        decide ((A/(l-2*e))*(l-2*e)+(l-e) ≤ B))) := by
  let w := l-2*e
  have divide (k : ℕ) : k ≤ A/w ↔ k*w ≤ A := Nat.le_div_iff_mul_le margin
  change (decide ((i+1)*w ≤ A) ||
    (decide (i*w ≤ A) && decide (i*w+(l-e) ≤ B))) =
    (decide (i+1 ≤ A/w) || (decide (i ≤ A/w) && decide ((A/w)*w+(l-e) ≤ B)))
  by_cases upper : i+1 ≤ A/w
  · simp [upper, (divide _).mp upper]
  · have before := mt (divide (i+1)).mpr upper
    by_cases lower : i ≤ A/w
    · have current : A/w = i := by omega
      simp [before,(divide _).mp lower,current]
    · simp [upper,before,lower,mt (divide i).mpr lower]

private theorem quotient_vote (A H : ℕ) (value : Bool) (margin : 0 < l-2*e)
    (low : value = false → H ≤ e) (high : value = true → l-e ≤ H) :
    decide ((A/(l-2*e))*(l-2*e)+(l-e) ≤ A+H) = value := by
  let w := l-2*e
  let i := A/w
  have divide (k : ℕ) : k ≤ i ↔ k*w ≤ A := Nat.le_div_iff_mul_le margin
  change decide (i*w+(l-e) ≤ A+H) = value
  cases bit : value
  · have small := low bit
    have preceding : A < i*w+w := by
      simpa only [Nat.add_mul,one_mul] using Nat.lt_of_not_ge
        (mt (divide (i+1)).mpr (by omega))
    have gap : w+e = l-e := by dsimp [w]; omega
    simp [show ¬ i*w+(l-e) ≤ A+H by omega]
  · have hit : i*w+(l-e) ≤ A+H := Nat.add_le_add ((divide i).mp le_rfl) (high bit)
    simp [hit]

/-- Quantize the sum of the sample ranks. The sum of the ranks plus their
output bits distinguishes the two target outputs inside each quotient bin. -/
theorem empirical_completion_rank_of_rankGuards (P : (Fin n → Bool) → Prop)
    (F : Fin l → (Fin n → Bool) → Bool)
    (R : Fin l → (Fin n → Bool) → ℕ) (bounded : ∀ j X, R j X < K)
    (thresholds : ∀ j i, MonotoneComputes a (rankThreshold (R j) i))
    (guards : ∀ j i, MonotoneComputes a (rankGuard (R j) (F j) i))
    (errors : ∀ X, P X → (Finset.univ.filter (fun j => F j X ≠ f X)).card ≤ e)
    (margin : 0 < l-2*e) (range : l*(K-1) < (D+1)*(l-2*e)) :
    ∃ fStar : (Fin n → Bool) → Bool, (∀ X, P X → fStar X = f X) ∧
      ∃ E : (Fin n → Bool) → ℕ, Monotone E ∧ (∀ X, E X ≤ D) ∧
        (∀ i, MonotoneComputes (empiricalRankFromGuardsBudget l K a) (rankThreshold E i)) ∧
        ∀ i, MonotoneComputes (empiricalRankFromGuardsBudget l K a) (rankGuard E fStar i) := by
  let w := l-2*e
  let A (X : Fin n → Bool) : ℕ := ∑ j, R j X
  let Q (j : Fin l) (X : Fin n → Bool) := R j X+(F j X).toNat
  let B (X : Fin n → Bool) : ℕ := ∑ j, Q j X
  let E (X : Fin n → Bool) : ℕ := A X/w
  let fStar (X : Fin n → Bool) : Bool := decide (E X*w+(l-e) ≤ B X)
  let cost := (l*K)*a+(l*K)*(l*K-1)
  have correct (X : Fin n → Bool) (promised : P X) : fStar X = f X := by
    have bits := empirical_ones F X (errors X promised)
    have sum : B X = A X + ∑ j, (F j X).toNat := Finset.sum_add_distrib
    simpa only [fStar,sum,E] using
      quotient_vote (A X) (∑ j, (F j X).toNat) (f X) margin bits.1 bits.2
  have A_bound (X : Fin n → Bool) : A X ≤ l*(K-1) := by
    calc
      _ ≤ ∑ _ : Fin l, (K-1) := Finset.sum_le_sum fun j _ => by have hj := bounded j X; omega
      _ = _ := by simp
  have E_bound (X : Fin n → Bool) : E X ≤ D := by
    have strict : E X < D+1 := (Nat.div_lt_iff_lt_mul margin).mpr ((A_bound X).trans_lt range)
    omega
  have A_test (k : ℕ) : MonotoneComputes cost (fun X => decide (k ≤ A X)) :=
    monotone_of_rank_sum R (fun j X => (bounded j X).le) thresholds k
  have B_test (k : ℕ) : MonotoneComputes cost (fun X => decide (k ≤ B X)) := by
    apply monotone_of_rank_sum Q
    · intro j X
      have b := bounded j X
      cases bit : F j X <;> simp [Q,bit] <;> omega
    · intro j i
      exact (guards j i).congr (rankGuard_eq_threshold_with_bit (R j) (F j) i)
  have E_test (i : ℕ) : MonotoneComputes cost (rankThreshold E i) := by
    apply (A_test ((i+1)*w)).congr
    intro X
    apply Bool.eq_iff_iff.mpr
    simp only [rankThreshold,E,decide_eq_true_eq]
    exact (Nat.le_div_iff_mul_le (show 0 < w from margin)).symm
  have E_mono : Monotone E := by
    intro X Y order
    by_contra! falls
    have high : rankThreshold E (E Y) X = true := by
      simpa only [rankThreshold,decide_eq_true_eq] using Nat.succ_le_of_lt falls
    have still := Bool.le_iff_imp.mp ((E_test (E Y)).monotone order) high
    simp [rankThreshold] at still
  have cost_le : cost ≤ empiricalRankFromGuardsBudget l K a := by
    change cost ≤ 3*cost+2
    omega
  refine ⟨fStar,correct,E,E_mono,E_bound,fun i => (E_test i).mono cost_le,?_⟩
  intro i
  apply (monotone_guard_test (A_test ((i+1)*w)) (A_test (i*w)) (B_test (i*w+(l-e)))).congr
  intro X
  simpa only [rankGuard,rankThreshold,E,fStar] using quotient_guard (A X) (B X) i margin

theorem empirical_completion_rank_of_negationComputes (P : (Fin n → Bool) → Prop)
    (F : Fin l → (Fin n → Bool) → Bool)
    (compiled : ∀ j, NegationComputes s t (F j))
    (errors : ∀ X, P X → (Finset.univ.filter (fun j => F j X ≠ f X)).card ≤ e)
    (margin : 0 < l-2*e) (range : l*(2^t-1) < (D+1)*(l-2*e)) :
    ∃ fStar : (Fin n → Bool) → Bool, (∀ X, P X → fStar X = f X) ∧
      ∃ E : (Fin n → Bool) → ℕ, Monotone E ∧ (∀ X, E X ≤ D) ∧
        (∀ i, MonotoneComputes (empiricalRankGateBudget l s t) (rankThreshold E i)) ∧
        ∀ i, MonotoneComputes (empiricalRankGateBudget l s t) (rankGuard E fStar i) := by
  choose R _ _ bounded thresholds guards using fun j => monotone_rank_guards_of_negationComputes (compiled j)
  exact empirical_completion_rank_of_rankGuards P F R bounded thresholds guards errors margin range

theorem empirical_rank_of_negationComputes (F : Fin l → (Fin n → Bool) → Bool)
    (compiled : ∀ j, NegationComputes s t (F j))
    (errors : ∀ X, (Finset.univ.filter (fun j => F j X ≠ f X)).card ≤ e)
    (margin : 0 < l-2*e) (range : l*(2^t-1) < (D+1)*(l-2*e)) :
    ∃ E : (Fin n → Bool) → ℕ, Monotone E ∧ (∀ X, E X ≤ D) ∧
      (∀ i, MonotoneComputes (empiricalRankGateBudget l s t) (rankThreshold E i)) ∧
      ∀ i, MonotoneComputes (empiricalRankGateBudget l s t) (rankGuard E f i) := by
  obtain ⟨fStar,correct,E,mono,cap,thresholds,guards⟩ :=
    empirical_completion_rank_of_negationComputes (fun _ => True) F compiled
      (fun X _ => errors X) margin range
  have same : fStar = f := funext (fun X => correct X trivial)
  exact ⟨E,mono,cap,thresholds,same ▸ guards⟩

private theorem monotone_true : MonotoneComputes 0 (fun _ : Fin n → Bool => true) := by
  have built := MinPlus.monotone_decides_count_ge (n := n) (N := 0) (a := 0)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) 0
  obtain ⟨C,fit,basis,correct⟩ := built
  exact ⟨C,by simpa using fit,basis,fun X => by simpa using correct X⟩

def parityScoreOfRank (R : (Fin n → Bool) → ℕ) (f : (Fin n → Bool) → Bool)
    (X : Fin n → Bool) : ℕ := 2*R X+(f X).toNat

theorem monotone_parity_score_of_rank_guards (R : (Fin n → Bool) → ℕ) (cap : ∀ X, R X ≤ D)
    (thresholds : ∀ i, MonotoneComputes a (rankThreshold R i))
    (guards : ∀ i, MonotoneComputes a (rankGuard R f i)) :
    Monotone (parityScoreOfRank R f) ∧ (∀ X, parityScoreOfRank R f X ≤ 2*D+1) ∧
      (∀ X, parityScoreOfRank R f X % 2 = (f X).toNat) ∧
      ∀ k, MonotoneComputes a (fun X => decide (k ≤ parityScoreOfRank R f X)) := by
  let S := parityScoreOfRank R f
  have rangeScore (X : Fin n → Bool) : S X ≤ 2*D+1 := by
    have below := cap X
    cases bit : f X <;> simp [S,parityScoreOfRank,bit] <;> omega
  have parity (X : Fin n → Bool) : S X % 2 = (f X).toNat := by
    cases bit : f X <;> simp [S,parityScoreOfRank,bit]
  have scoreThresholds (k : ℕ) :
      MonotoneComputes a (fun X => decide (k ≤ S X)) := by
    by_cases zero : k = 0
    · simpa only [zero,Nat.zero_le,decide_true] using monotone_true.mono (Nat.zero_le a)
    · let j := k/2
      rcases Nat.mod_two_eq_zero_or_one k with even | odd
      · have eq : k = 2*(j-1+1) := by dsimp [j]; omega
        apply (thresholds (j-1)).congr
        intro X
        apply Bool.eq_iff_iff.mpr
        simp only [rankThreshold,S,parityScoreOfRank,decide_eq_true_eq]
        rw [eq]
        cases f X <;> (simp only [Bool.toNat_false,Bool.toNat_true]; omega)
      · have eq : k = 2*j+1 := by dsimp [j]; omega
        apply (guards j).congr
        intro X
        apply Bool.eq_iff_iff.mpr
        simp only [rankThreshold,rankGuard,S,parityScoreOfRank,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
        rw [eq]
        cases f X
        · simp
        · simp
          omega
  refine ⟨?_,rangeScore,parity,scoreThresholds⟩
  intro X Y order
  have high : decide (S X ≤ S X) = true := by simp
  have still := Bool.le_iff_imp.mp ((scoreThresholds (S X)).monotone order) high
  exact of_decide_eq_true still

/-- Pointwise empirical accuracy on a promise yields a completion with a
bounded parity score and small monotone circuits for its thresholds. -/
theorem empirical_completion_score_of_negationComputes (P : (Fin n → Bool) → Prop)
    (F : Fin l → (Fin n → Bool) → Bool) (compiled : ∀ j, NegationComputes s t (F j))
    (errors : ∀ X, P X → (Finset.univ.filter (fun j => F j X ≠ f X)).card ≤ e)
    (margin : 0 < l-2*e) (range : l*(2^t-1) < (D+1)*(l-2*e)) :
    ∃ fStar : (Fin n → Bool) → Bool, (∀ X, P X → fStar X = f X) ∧
      ∃ S : (Fin n → Bool) → ℕ, Monotone S ∧ (∀ X, S X ≤ 2*D+1) ∧
        (∀ X, S X % 2 = (fStar X).toNat) ∧
        ∀ k, MonotoneComputes (empiricalRankGateBudget l s t) (fun X => decide (k ≤ S X)) := by
  obtain ⟨fStar,correct,E,_,cap,thresholds,guards⟩ :=
    empirical_completion_rank_of_negationComputes P F compiled errors margin range
  exact ⟨fStar,correct,parityScoreOfRank E fStar,monotone_parity_score_of_rank_guards E cap thresholds guards⟩

theorem empirical_score_of_negationComputes (F : Fin l → (Fin n → Bool) → Bool)
    (compiled : ∀ j, NegationComputes s t (F j))
    (errors : ∀ X, (Finset.univ.filter (fun j => F j X ≠ f X)).card ≤ e)
    (margin : 0 < l-2*e) (range : l*(2^t-1) < (D+1)*(l-2*e)) :
    ∃ S : (Fin n → Bool) → ℕ, Monotone S ∧ (∀ X, S X ≤ 2*D+1) ∧
      (∀ X, S X % 2 = (f X).toNat) ∧
      ∀ k, MonotoneComputes (empiricalRankGateBudget l s t) (fun X => decide (k ≤ S X)) := by
  obtain ⟨E,_,cap,thresholds,guards⟩ := empirical_rank_of_negationComputes F compiled errors margin range
  exact ⟨parityScoreOfRank E f,monotone_parity_score_of_rank_guards E cap thresholds guards⟩

end PEqualNP.ResolutionCover.SliceComparator
