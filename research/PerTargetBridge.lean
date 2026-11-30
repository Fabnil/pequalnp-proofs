import CheckpointRankAverage
import RankGuardReverse

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators

variable {n a q s t K : ℕ} {I : Type*} [Fintype I]

/-- Ordered witnesses for drops between two comparable inputs. -/
def HasRankDropPairs (f : (Fin n → Bool) → Bool) (q : ℕ) (A B : Fin n → Bool) : Prop :=
  A ≤ B ∧ ∃ left right : Fin q → Fin n → Bool,
    (∀ i, A ≤ left i ∧ left i ≤ right i ∧ right i ≤ B ∧
      f (left i) = true ∧ f (right i) = false) ∧
    ∀ ⦃i j⦄, i < j → right i ≤ left j

/-- Fix input wires to constants or copy positive source variables. -/
def rankProbePivot (ports : Fin n → Bool ⊕ Fin a) (x : Fin a → Bool) : Fin n → Bool :=
  fun i => (ports i).elim id x

theorem MonotoneComputes.rankProbe {f : (Fin n → Bool) → Bool}
    (compiled : MonotoneComputes s f) (ports : Fin n → Bool ⊕ Fin a) :
    MonotoneComputes s (fun x => f (rankProbePivot ports x)) := by
  obtain ⟨C,fit,mono,sound⟩ := compiled
  let source : Fin (n+2) → Bool ⊕ (Fin a ⊕ Fin 0) :=
    Fin.addCases (fun i => (ports i).map id Sum.inl) (fun b => .inl (decide (b.val = 1)))
  let empty (i : Fin 0) : (Fin a → Bool) → Bool := Fin.elim0 i
  obtain ⟨D,fitD,monoD,correct⟩ :=
    MinPlus.monotone_decides_substitute (a := 0) empty (fun i => Fin.elim0 i) source C mono
  have preserves (x : Fin a → Bool) :
      (List.ofFn fun j => (source j).elim id (Sum.elim x (fun k => empty k x))) =
        input (rankProbePivot ports x) := by
    have wires (j : Fin (n+2)) :
        (source j).elim id (Sum.elim x (fun k => empty k x)) =
          Fin.addCases (rankProbePivot ports x) (fun b : Fin 2 => decide (b.val = 1)) j := by
      refine Fin.addCases (motive := fun j => (source j).elim id (Sum.elim x (fun k => empty k x)) =
        Fin.addCases (rankProbePivot ports x) (fun b : Fin 2 => decide (b.val = 1)) j) ?_ ?_ j
      · intro i
        cases port : ports i <;> simp [source, rankProbePivot, port]
      · intro b
        simp [source]
    rw [funext wires, ofFn_addCases, input]
    rfl
  refine ⟨D,⟨fitD.1,fitD.2.1,fitD.2.2.1,?_⟩,monoD,?_⟩
  · exact fitD.2.2.2.trans (by simpa using fit.2.2.2)
  · intro x
    refine (correct x).trans ?_
    change C.eval (List.ofFn fun j => (source j).elim id (Sum.elim x (fun k => empty k x))) = true ↔
      f (rankProbePivot ports x) = true
    rw [preserves x]
    exact sound (rankProbePivot ports x)

variable {f : (Fin n → Bool) → Bool} {h : (Fin a → Bool) → Bool}

theorem HasRankDropPairs.averaged_gap {A B : Fin n → Bool}
    (pairs : HasRankDropPairs f q A B)
    (F : I → (Fin n → Bool) → Bool) (R : I → (Fin n → Bool) → ℕ)
    (mono : ∀ j, Monotone (R j))
    (drops : ∀ j ⦃X Y⦄, X ≤ Y → F j X = true → F j Y = false → R j X < R j Y)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1) (ε : ℝ)
    (pointError : ∀ X, (∑ j, if F j X = f X then 0 else mass j) ≤ ε) :
    (q : ℝ)*(1-2*ε) ≤ ∑ j, mass j*((R j B : ℝ)-(R j A : ℝ)) := by
  obtain ⟨endpoints,left,right,inside,ordered⟩ := pairs
  refine averaged_rank_gap_of_disjoint_drops A B endpoints left right
    (fun i => (inside i).1) (fun i => (inside i).2.1) (fun i => (inside i).2.2.1)
    ordered F R mono drops mass nonneg total ε ?_ ?_
  · intro i
    simpa only [(inside i).2.2.2.1] using pointError (left i)
  · intro i
    simpa only [(inside i).2.2.2.2] using pointError (right i)

/-- A positive probe is preceded by drops, while a negative probe is followed by drops. -/
theorem expected_rank_probe_bounds (ports : Fin n → Bool ⊕ Fin a)
    (yes : ∀ x, h x = true → HasRankDropPairs f q (fun _ => false) (rankProbePivot ports x))
    (no : ∀ x, h x = false → HasRankDropPairs f q (rankProbePivot ports x) (fun _ => true))
    (F : I → (Fin n → Bool) → Bool) (R : I → (Fin n → Bool) → ℕ)
    (mono : ∀ j, Monotone (R j))
    (drops : ∀ j ⦃X Y⦄, X ≤ Y → F j X = true → F j Y = false → R j X < R j Y)
    (bounded : ∀ j X, R j X ≤ K)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1) (ε : ℝ)
    (pointError : ∀ X, (∑ j, if F j X = f X then 0 else mass j) ≤ ε) :
    (∀ x, h x = true → (q : ℝ)*(1-2*ε) ≤ ∑ j, mass j*(R j (rankProbePivot ports x) : ℝ)) ∧
    (∀ x, h x = false → (∑ j, mass j*(R j (rankProbePivot ports x) : ℝ)) ≤ (K : ℝ)-(q : ℝ)*(1-2*ε)) := by
  constructor
  · intro x good
    refine ((yes x good).averaged_gap F R mono drops mass nonneg total ε pointError).trans ?_
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (sub_le_self _ (Nat.cast_nonneg _)) (nonneg j))
  · intro x good
    have gap := (no x good).averaged_gap F R mono drops mass nonneg total ε pointError
    have upper : (∑ j, mass j*((R j (fun _ => true) : ℝ) -
        (R j (rankProbePivot ports x) : ℝ))) ≤
        ∑ j, mass j*((K : ℝ) - (R j (rankProbePivot ports x) : ℝ)) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
        (sub_le_sub_right (by exact_mod_cast bounded j (fun _ => true)) _) (nonneg j))
    rw [show (∑ j, mass j*((K : ℝ) - (R j (rankProbePivot ports x) : ℝ))) =
        (K : ℝ) - ∑ j, mass j*(R j (rankProbePivot ports x) : ℝ) by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul]] at upper
    linarith

/-- Saturation at the per-target error bound forces every live sample to
give maximal rank on positive probes and zero rank on negative probes. -/
theorem optimal_rank_probe_eq (ports : Fin n → Bool ⊕ Fin a)
    (yes : ∀ x, h x = true → HasRankDropPairs f q (fun _ => false) (rankProbePivot ports x))
    (no : ∀ x, h x = false → HasRankDropPairs f q (rankProbePivot ports x) (fun _ => true))
    (F : I → (Fin n → Bool) → Bool) (R : I → (Fin n → Bool) → ℕ)
    (mono : ∀ j, Monotone (R j))
    (drops : ∀ j ⦃X Y⦄, X ≤ Y → F j X = true → F j Y = false → R j X < R j Y)
    (bounded : ∀ j X, R j X ≤ K)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1) (ε : ℝ)
    (pointError : ∀ X, (∑ j, if F j X = f X then 0 else mass j) ≤ ε)
    (optimal : (K : ℝ) ≤ (q : ℝ)*(1-2*ε)) {i : I} (live : 0 < mass i) :
    (∀ x, h x = true → R i (rankProbePivot ports x) = K) ∧
    (∀ x, h x = false → R i (rankProbePivot ports x) = 0) := by
  classical
  obtain ⟨positiveMean,negativeMean⟩ :=
    expected_rank_probe_bounds ports yes no F R mono drops bounded mass nonneg total ε pointError
  have pinned (defect : I → ℝ) (defectNonneg : ∀ j, 0 ≤ defect j)
      (mean : (∑ j, mass j * defect j) ≤ 0) : defect i = 0 := by
    have single : mass i * defect i ≤ 0 :=
      (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_nonneg (nonneg j) (defectNonneg j))
        (Finset.mem_univ i)).trans mean
    have zero : defect i ≤ 0 := by
      by_contra! p
      exact (not_lt_of_ge single) (mul_pos live p)
    exact zero.antisymm (defectNonneg i)
  constructor
  · intro x good
    have lower := positiveMean x good
    have zero := pinned (fun j => (K : ℝ) - (R j (rankProbePivot ports x) : ℝ))
      (fun j => sub_nonneg.mpr (by exact_mod_cast bounded j (rankProbePivot ports x))) (by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul]
        linarith)
    exact_mod_cast (sub_eq_zero.mp zero).symm
  · intro x good
    have upper := negativeMean x good
    have zero := pinned (fun j => (R j (rankProbePivot ports x) : ℝ))
      (fun _ => Nat.cast_nonneg _) (by linarith)
    exact_mod_cast zero

/-- The actual NOT transcript of each positive-weight circuit saturates at the probes. -/
theorem optimal_actual_rank_probe_eq (ports : Fin n → Bool ⊕ Fin a)
    (yes : ∀ x, h x = true → HasRankDropPairs f q (fun _ => false) (rankProbePivot ports x))
    (no : ∀ x, h x = false → HasRankDropPairs f q (rankProbePivot ports x) (fun _ => true))
    (C : I → Circuit) (admissible : ∀ j, Admissible n s (C j)) (negations : ∀ j, notCount (C j) ≤ t)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1) (ε : ℝ)
    (pointError : ∀ X, (∑ j, if (C j).eval (input X) = f X then 0 else mass j) ≤ ε)
    (optimal : ((2^t-1 : ℕ) : ℝ) ≤ (q : ℝ)*(1-2*ε)) {i : I} (live : 0 < mass i) :
    (∀ x, h x = true → notTranscriptRank n (C i) (rankProbePivot ports x) = 2^t-1) ∧
    (∀ x, h x = false → notTranscriptRank n (C i) (rankProbePivot ports x) = 0) := by
  apply optimal_rank_probe_eq ports yes no (fun j X => (C j).eval (input X))
    (fun j => notTranscriptRank n (C j))
    (fun j => (notTranscriptRank_order (C j) (admissible j)).1)
    (fun j => (notTranscriptRank_order (C j) (admissible j)).2) _ mass nonneg total ε pointError optimal live
  intro j X
  have room := (notTranscriptRank_lt (C j) X).trans_le (Nat.pow_le_pow_right (by decide) (negations j))
  omega

/-- Each sample of positive mass must have enough gates to compute the
monotone function probed by the two kinds of drop witnesses. -/
theorem monotone_of_optimal_rank_probe_at_sample (ports : Fin n → Bool ⊕ Fin a)
    (yes : ∀ x, h x = true → HasRankDropPairs f q (fun _ => false) (rankProbePivot ports x))
    (no : ∀ x, h x = false → HasRankDropPairs f q (rankProbePivot ports x) (fun _ => true))
    (F : I → (Fin n → Bool) → Bool) (size : I → ℕ) (compiled : ∀ j, NegationComputes (size j) t (F j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1) (ε : ℝ)
    (pointError : ∀ X, (∑ j, if F j X = f X then 0 else mass j) ≤ ε)
    (optimal : ((2^t-1 : ℕ) : ℝ) ≤ (q : ℝ)*(1-2*ε)) (positive : 0 < t)
    {i : I} (live : 0 < mass i) : MonotoneComputes (size i+t) h := by
  classical
  choose R mono drops room thresholds guards using fun j => monotone_rank_guards_of_negationComputes (compiled j)
  have bounded (j : I) (X : Fin n → Bool) : R j X ≤ 2^t-1 := by
    have hi := room j X
    omega
  obtain ⟨hi,lo⟩ :=
    optimal_rank_probe_eq ports yes no F R mono (fun j => drops j) bounded mass nonneg total ε pointError optimal live
  have capPositive : 0 < 2^t-1 := by
    have two : (2:ℕ)^1 ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [pow_one] at two
    omega
  apply MonotoneComputes.congr ((thresholds i 0).rankProbe ports)
  intro x
  cases bit : h x
  · simp [rankThreshold,lo x bit]
  · have one : 1 ≤ 2^t-1 := capPositive
    simp [rankThreshold,hi x bit,one]

theorem monotone_of_optimal_rank_probe (ports : Fin n → Bool ⊕ Fin a)
    (yes : ∀ x, h x = true → HasRankDropPairs f q (fun _ => false) (rankProbePivot ports x))
    (no : ∀ x, h x = false → HasRankDropPairs f q (rankProbePivot ports x) (fun _ => true))
    (F : I → (Fin n → Bool) → Bool) (compiled : ∀ j, NegationComputes s t (F j))
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1) (ε : ℝ)
    (pointError : ∀ X, (∑ j, if F j X = f X then 0 else mass j) ≤ ε)
    (optimal : ((2^t-1 : ℕ) : ℝ) ≤ (q : ℝ)*(1-2*ε)) (positive : 0 < t) :
    MonotoneComputes (s+t) h := by
  have existsLive : ∃ i, 0 < mass i := by
    by_contra! dead
    have zero (j : I) : mass j = 0 := (dead j).antisymm (nonneg j)
    simp [zero] at total
  obtain ⟨i,live⟩ := existsLive
  exact monotone_of_optimal_rank_probe_at_sample ports yes no F (fun _ => s) compiled mass nonneg total
    ε pointError optimal positive live

end PEqualNP.ResolutionCover.SliceComparator
