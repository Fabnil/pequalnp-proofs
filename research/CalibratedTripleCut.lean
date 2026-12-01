import CriticalRankCut
import CriticalCutCircuit
import EmpiricalRankCompiler
import PaddedCircuitBridge

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open scoped BigOperators

variable {n s t : ℕ}

def tripleErrorCount (f : (Fin n → Bool) → Bool) (D : Fin 3 → Circuit)
    (X : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun j => (D j).eval (input X) ≠ f X)).card

def tripleTranscriptSum (D : Fin 3 → Circuit) (X : Fin n → Bool) : ℕ :=
  ∑ j, notTranscriptRank n (D j) X

def calibratedTripleRank (D : Fin 3 → Circuit) (X : Fin n → Bool) : ℕ :=
  tripleTranscriptSum D X-1

def calibratedTripleCut (f : (Fin n → Bool) → Bool) (D : Fin 3 → Circuit) :
    (Fin n → Bool) → Bool :=
  criticalCutOfRank f (calibratedTripleRank D)

private theorem transcriptRank_le_budget (C : Circuit) (limit : notCount C ≤ t)
    (X : Fin n → Bool) : notTranscriptRank n C X ≤ 2^t-1 := by
  have strict := (notTranscriptRank_lt C X).trans_le
    (Nat.pow_le_pow_right (by decide) limit)
  omega

private theorem tripleTranscriptSum_mono (D : Fin 3 → Circuit)
    (fit : ∀ j, Admissible n s (D j)) : Monotone (tripleTranscriptSum (n:=n) D) := by
  intro X Y ordered
  exact Finset.sum_le_sum fun j _ => (notTranscriptRank_order (D j) (fit j)).1 ordered

private theorem transcriptRank_add_output_mono (C : Circuit) (fit : Admissible n s C) :
    Monotone (fun X => notTranscriptRank n C X+(C.eval (input X)).toNat) := by
  intro X Y ordered
  obtain ⟨mono,drops⟩ := notTranscriptRank_order C fit
  have increasing := mono ordered
  cases bitX : C.eval (input X) <;> cases bitY : C.eval (input Y) <;>
    simp only [bitX,bitY,Bool.toNat_false,Bool.toNat_true] <;> try omega
  have rises := drops ordered bitX bitY
  omega

/-- The calibrated offset preserves strict growth whenever the target drops. -/
theorem calibratedTripleRank_spec (f : (Fin n → Bool) → Bool) (D : Fin 3 → Circuit)
    (fit : ∀ j, Admissible n s (D j)) (limit : ∀ j, notCount (D j) ≤ t)
    (shape : n+1 = 6*(2^t-1)) (errors : ∀ X, tripleErrorCount f D X ≤ 1)
    (perfect : ∀ j, (D j).eval (input (fun _ : Fin n => false)) = true) :
    Monotone (calibratedTripleRank (n:=n) D) ∧
      (∀ ⦃X Y⦄, X ≤ Y → f X = true → f Y = false →
        calibratedTripleRank D X < calibratedTripleRank D Y) ∧
      ∀ X : Fin n → Bool, calibratedTripleRank D X < 3*(2^t-1) := by
  let ones (X : Fin n → Bool) := ∑ j, ((D j).eval (input X)).toNat
  have votes (X : Fin n → Bool) :
      (f X = false → ones X ≤ 1) ∧ (f X = true → 2 ≤ ones X) :=
    empirical_ones (fun j Y => (D j).eval (input Y)) X (errors X)
  have totalMono : Monotone (fun X => tripleTranscriptSum D X+ones X) := by
    intro X Y ordered
    simp only [tripleTranscriptSum,ones,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => transcriptRank_add_output_mono (D j) (fit j) ordered
  have bottomOnes : ones (fun _ => false) = 3 := by
    simp [ones,perfect]
  refine ⟨fun _ _ ordered => Nat.sub_le_sub_right (tripleTranscriptSum_mono D fit ordered) 1,?_,?_⟩
  · intro X Y ordered one zero
    have next := totalMono ordered
    change tripleTranscriptSum D X+ones X ≤ tripleTranscriptSum D Y+ones Y at next
    have bottom : (fun _ : Fin n => false) ≤ Y := fun i => Bool.false_le _
    have fromBottom := totalMono bottom
    change tripleTranscriptSum D (fun _ => false)+ones (fun _ => false) ≤
      tripleTranscriptSum D Y+ones Y at fromBottom
    rw [bottomOnes] at fromBottom
    have high := (votes X).2 one
    have low := (votes Y).1 zero
    unfold calibratedTripleRank
    omega
  · intro X
    have cap : tripleTranscriptSum D X ≤ 3*(2^t-1) := calc
      _ ≤ ∑ _ : Fin 3, (2^t-1) :=
        Finset.sum_le_sum fun j _ => transcriptRank_le_budget (D j) (limit j) X
      _ = _ := by simp
    unfold calibratedTripleRank
    omega

theorem calibratedTripleCut_valid (f : (Fin n → Bool) → Bool) (D : Fin 3 → Circuit)
    (fit : ∀ j, Admissible n s (D j)) (limit : ∀ j, notCount (D j) ≤ t)
    (shape : n+1 = 6*(2^t-1)) (bottom : f (fun _ => false) = true)
    (top : f (fun _ => true) = false) (errors : ∀ X, tripleErrorCount f D X ≤ 1)
    (perfect : ∀ j, (D j).eval (input (fun _ : Fin n => false)) = true) :
    CriticalCut f (calibratedTripleCut f D) := by
  obtain ⟨mono,drops,cap⟩ := calibratedTripleRank_spec f D fit limit shape errors perfect
  exact criticalCutOfRank_valid f _ bottom top (by omega) mono drops cap

private def majority3 (bits : Fin 3 → Bool) : Bool :=
  (bits 0 && bits 1) || ((bits 0 || bits 1) && bits 2)

private theorem cb_majority3 : Cb (Fin 3) 4 majority3 :=
  ((Cb.var 0).and (Cb.var 1)).or (((Cb.var 0).or (Cb.var 1)).and (Cb.var 2))

private theorem cb_of_triple_error (f : (Fin n → Bool) → Bool) (D : Fin 3 → Circuit)
    (fit : ∀ j, Admissible n s (D j)) (errors : ∀ X, tripleErrorCount f D X ≤ 1) :
    Cb (Fin n) (3*(2*s+3)+4) f := by
  let F (X : Fin n → Bool) (j : Fin 3) := (D j).eval (input X)
  have bits : Cmp (Fin n) (Fin 3) (3*(2*s+3)) F := by
    simpa only [Fintype.card_fin] using Cmp.ofBits (F := F) (fun j => cb_of_admissible (fit j))
  apply (Cb.comp bits cb_majority3).congr
  intro X
  have votes : (f X = false → (∑ j, (F X j).toNat) ≤ 1) ∧
      (f X = true → 2 ≤ ∑ j, (F X j).toNat) :=
    empirical_ones (fun j Y => F Y j) X (errors X)
  rw [Fin.sum_univ_three] at votes
  cases hx : f X <;> cases h₀ : F X 0 <;> cases h₁ : F X 1 <;>
    cases h₂ : F X 2 <;> simp [majority3,hx,h₀,h₁,h₂] at votes ⊢

private def calibratedTripleThresholdBudget (n s : ℕ) : ℕ :=
  2*(3*(n+1)*(2*s)+(3*(n+1))^2)+3

def calibratedTripleCutBudget (n s : ℕ) : ℕ :=
  criticalCutCircuitBudget n (2*calibratedTripleThresholdBudget n s+(3*(2*s+3)+4)+2)

private theorem cb_calibratedTripleRank_threshold (D : Fin 3 → Circuit)
    (fit : ∀ j, Admissible n s (D j)) (limit : ∀ j, notCount (D j) ≤ t)
    (shape : n+1 = 6*(2^t-1)) (i : ℕ) :
    Cb (Fin n) (calibratedTripleThresholdBudget n s)
      (fun X => decide (i ≤ calibratedTripleRank D X)) := by
  by_cases zero : i = 0
  · apply ((Cb.const (ι := Fin n) true).mono (by unfold calibratedTripleThresholdBudget; omega)).congr
    intro X
    simp [zero]
  · let L := 3*(n+1)
    let R := fun j : Fin 3 => notTranscriptRank n (D j)
    have bounded (j : Fin 3) (X : Fin n → Bool) : R j X ≤ n+1 :=
      (transcriptRank_le_budget (D j) (limit j) X).trans (by omega)
    have tests (j : Fin 3) (k : ℕ) : MonotoneComputes (2*s) (rankThreshold (R j) k) := by
      have count : notCount (D j) ≤ s :=
        (show notCount (D j) ≤ (D j).size from List.length_filter_le ..).trans (fit j).2.2.2
      exact ((rank_tests (D j) (fit j) k).1).mono (by omega)
    have threshold := (monotone_of_rank_sum R bounded tests (i+1)).toCb
    have budget :
        2*(L*(2*s)+L*(L-1))+3 ≤ calibratedTripleThresholdBudget n s := by
      unfold calibratedTripleThresholdBudget
      change 2*(L*(2*s)+L*(L-1))+3 ≤ 2*(L*(2*s)+L^2)+3
      have product := Nat.mul_le_mul_left L (Nat.sub_le L 1)
      rw [pow_two]
      omega
    apply (threshold.mono budget).congr
    intro X
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change i+1 ≤ tripleTranscriptSum D X ↔ i ≤ tripleTranscriptSum D X-1
    omega

theorem cb_calibratedTripleCut (f : (Fin n → Bool) → Bool) (D : Fin 3 → Circuit)
    (fit : ∀ j, Admissible n s (D j)) (limit : ∀ j, notCount (D j) ≤ t)
    (shape : n+1 = 6*(2^t-1)) (errors : ∀ X, tripleErrorCount f D X ≤ 1) :
    Cb (Fin n) (calibratedTripleCutBudget n s) (calibratedTripleCut f D) := by
  let cost := calibratedTripleThresholdBudget n s
  let branchCost := 2*cost+(3*(2*s+3)+4)+2
  have threshold (i : ℕ) : Cb (Fin n) cost (rankThreshold (calibratedTripleRank D) i) :=
    cb_calibratedTripleRank_threshold D fit limit shape (i+1)
  have guard (i : ℕ) : Cb (Fin n) branchCost (rankGuard (calibratedTripleRank D) f i) := by
    have built := (threshold i).or
      ((cb_calibratedTripleRank_threshold D fit limit shape i).and (cb_of_triple_error f D fit errors))
    exact built.mono (by dsimp [branchCost,cost]; omega)
  change Cb (Fin n) (criticalCutCircuitBudget n branchCost)
    (fun X => decide (hammingWeight X+1 ≤ 2*calibratedTripleRank D X+(f X).toNat))
  exact cb_criticalCutOfRank _ _ (fun i => (threshold i).mono (by dsimp [branchCost]; omega)) guard

private theorem triple_error_mass (f : (Fin n → Bool) → Bool) (D : Fin 3 → Circuit)
    (X : Fin n → Bool) :
    (∑ j, if (D j).eval (input X) = f X then 0 else (1/3 : ℝ)) =
      (tripleErrorCount f D X : ℝ)/3 := by
  calc
    _ = ∑ j, if (D j).eval (input X) ≠ f X then (1/3 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases same : (D j).eval (input X) = f X <;> simp [same]
    _ = _ := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,tripleErrorCount]
      ring

/-- An equally weighted calibrated triple gives a small ordinary critical-cut circuit. -/
theorem calibratedTripleCut_of_uniform_third (f : (Fin n → Bool) → Bool) (D : Fin 3 → Circuit)
    (fit : ∀ j, Admissible n s (D j)) (limit : ∀ j, notCount (D j) ≤ t)
    (shape : n+1 = 6*(2^t-1)) (bottom : f (fun _ => false) = true)
    (top : f (fun _ => true) = false)
    (error : ∀ X, (∑ j, if (D j).eval (input X) = f X then 0 else (1/3 : ℝ)) ≤ 1/3)
    (perfect : (∑ j, if (D j).eval (input (fun _ : Fin n => false)) =
      f (fun _ => false) then 0 else (1/3 : ℝ)) = 0) :
    CriticalCut f (calibratedTripleCut f D) ∧
      Cb (Fin n) (calibratedTripleCutBudget n s) (calibratedTripleCut f D) := by
  have errors (X : Fin n → Bool) : tripleErrorCount f D X ≤ 1 := by
    have bound := error X
    rw [triple_error_mass] at bound
    exact_mod_cast (show (tripleErrorCount f D X : ℝ) ≤ 1 by linarith)
  have exactBottom (j : Fin 3) : (D j).eval (input (fun _ : Fin n => false)) = true := by
    rw [triple_error_mass] at perfect
    have zero : tripleErrorCount f D (fun _ => false) = 0 := by
      exact_mod_cast (show (tripleErrorCount f D (fun _ => false) : ℝ) = 0 by linarith)
    have empty := Finset.card_eq_zero.mp zero
    by_contra different
    have wrong : j ∈ Finset.univ.filter
        (fun k => (D k).eval (input (fun _ : Fin n => false)) ≠ f (fun _ => false)) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rwa [bottom]⟩
    rw [empty] at wrong
    exact Finset.notMem_empty j wrong
  exact ⟨calibratedTripleCut_valid f D fit limit shape bottom top errors exactBottom,
    cb_calibratedTripleCut f D fit limit shape errors⟩

/-- At odd arity, a true-labelled top lies outside the parity graph. -/
theorem criticalCut_of_odd_true_top (f : (Fin n → Bool) → Bool) (odd : n%2 = 1)
    (top : f (fun _ => true) = true) :
    CriticalCut f (fun X => decide (hammingWeight X < n)) ∧
      Cb (Fin n) (hammingWeightThresholdBudget n+1) (fun X => decide (hammingWeight X < n)) := by
  refine ⟨?_,?_⟩
  · constructor
    · simp [hammingWeight,show 0 < n by omega]
    · simp [hammingWeight]
    · intro X Y _ _ _ agrees
      have cap : hammingWeight Y ≤ n := by
        simpa [hammingWeight] using Finset.card_le_univ (Finset.univ.filter fun i : Fin n => Y i = true)
      have below : hammingWeight Y < n := by
        by_contra! full
        have weight : hammingWeight Y = n := cap.antisymm full
        have equal : Y = (fun _ => true) := eq_of_le_of_hammingWeight_eq
          (fun i => Bool.le_true _) (by simpa [hammingWeight] using weight)
        have label : f Y = true := (congrArg f equal).trans top
        simp [OnParity,weight,odd,label] at agrees
      rw [decide_eq_true below]
      exact Bool.le_true _
  · apply (cb_hammingWeight_threshold n n).not.congr
    intro X
    apply Bool.eq_iff_iff.mpr
    simp [not_le]

theorem exists_criticalCut_of_calibrated_uniform_third (f : (Fin n → Bool) → Bool)
    (D : Fin 3 → Circuit) (fit : ∀ j, Admissible n s (D j)) (limit : ∀ j, notCount (D j) ≤ t)
    (shape : n+1 = 6*(2^t-1)) (bottom : f (fun _ => false) = true)
    (error : ∀ X, (∑ j, if (D j).eval (input X) = f X then 0 else (1/3 : ℝ)) ≤ 1/3)
    (perfect : (∑ j, if (D j).eval (input (fun _ : Fin n => false)) =
      f (fun _ => false) then 0 else (1/3 : ℝ)) = 0) :
    ∃ c, CriticalCut f c ∧ Cb (Fin n) (calibratedTripleCutBudget n s+hammingWeightThresholdBudget n+1) c := by
  cases top : f (fun _ => true)
  · obtain ⟨valid,compiled⟩ := calibratedTripleCut_of_uniform_third f D fit limit shape bottom top error perfect
    exact ⟨_,valid,compiled.mono (by omega)⟩
  · obtain ⟨valid,compiled⟩ := criticalCut_of_odd_true_top f (by omega) top
    exact ⟨_,valid,compiled.mono (by omega)⟩

end PEqualNP.ResolutionCover.SliceComparator
