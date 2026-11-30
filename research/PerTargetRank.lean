import CyclicLevelCompression
import CompressedHeightCompiler
import DropRankSemantics

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n d t a : ℕ}
variable {f : (Fin n → Bool) → Bool}

/-- The descent number is the largest chain certificate on the whole cube. -/
noncomputable def maximumDrops (f : (Fin n → Bool) → Bool) : ℕ :=
  dropCount f (fun _ => true)

noncomputable def dropScore (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) : ℕ :=
  2*dropCount f X+(f X).toNat

theorem dropScore_mono (f : (Fin n → Bool) → Bool) : Monotone (dropScore f) := by
  intro X Y ordered
  have ranks := dropCount_mono f ordered
  by_cases falls : f X = true ∧ f Y = false
  · have rise := dropCount_lt_of_drop f ordered falls.1 falls.2
    simp only [dropScore,falls.1,falls.2,Bool.toNat_true,Bool.toNat_false]
    omega
  · have bits : (f X).toNat ≤ (f Y).toNat := by
      cases hx : f X <;> cases hy : f Y <;> simp_all
    unfold dropScore
    omega

theorem dropScore_parity (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) :
    dropScore f X % 2 = (f X).toNat := by
  cases fx : f X <;> simp [dropScore,fx]

theorem dropScore_le (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) :
    dropScore f X ≤ 2*maximumDrops f+1 := by
  have order : X ≤ fun _ => true := fun i => Bool.le_true (X i)
  have cap : dropCount f X ≤ maximumDrops f := dropCount_mono f order
  cases fx : f X <;> simp only [dropScore,fx,Bool.toNat_false,Bool.toNat_true] <;> omega

/-- Keep the seed type nonempty at descent number zero. -/
abbrev PerTargetSeed (d : ℕ) := Fin ((2*d-1)+1) × Bool

def retainedDropPairs (d t : ℕ) : ℕ := min d (2^t-1)

private theorem retainedDropPairs_sub (d t : ℕ) :
    d - retainedDropPairs d t = d - (2^t-1) := by
  rcases le_total d (2^t-1) with smaller | larger
  · rw [retainedDropPairs,min_eq_left smaller,Nat.sub_self,Nat.sub_eq_zero_of_le smaller]
  · rw [retainedDropPairs,min_eq_right larger]

theorem perTargetSeed_card (d : ℕ) :
    Fintype.card (PerTargetSeed d) = 2*((2*d-1)+1) := by
  simp [PerTargetSeed,Fintype.card_prod,Nat.mul_comm]

theorem perTargetSeed_card_of_pos {d : ℕ} (positive : 0 < d) :
    Fintype.card (PerTargetSeed d) = 4*d := by
  rw [perTargetSeed_card]
  omega

/-- Compress the interior scores cyclically, fixing each extreme to the
corresponding end of the new range with its original parity. -/
def compressedDropScore (d t : ℕ) (seed : PerTargetSeed d) (s : ℕ) : ℕ :=
  if s = 0 then 0
  else if 2*d < s then 2*(retainedDropPairs d t+1)-1
  else cyclicLevelScore ((2*d-1)+1) (2*retainedDropPairs d t) seed.1.val seed.2
      (decide ((s-1) % 2 = 0)) (s-1)

@[simp] theorem compressedDropScore_zero (d t : ℕ) (seed : PerTargetSeed d) :
    compressedDropScore d t seed 0 = 0 := by simp [compressedDropScore]

theorem compressedDropScore_top (seed : PerTargetSeed d) {s : ℕ} (above : 2*d < s) :
    compressedDropScore d t seed s = 2*(retainedDropPairs d t+1)-1 := by
  have nonzero : s ≠ 0 := by omega
  simp [compressedDropScore,nonzero,above]

theorem compressedDropScore_lt (d t : ℕ) (seed : PerTargetSeed d) (s : ℕ) :
    compressedDropScore d t seed s < 2*(retainedDropPairs d t+1) := by
  by_cases zero : s = 0
  · rw [zero,compressedDropScore_zero]
    omega
  · by_cases high : 2*d < s
    · rw [compressedDropScore_top seed high]
      omega
    · have live : s-1 < (2*d-1)+1 := by omega
      simpa only [compressedDropScore,ite_eq_right zero,ite_eq_right high] using
        cyclicLevelScore_lt seed.2 (decide ((s-1) % 2 = 0)) seed.1.isLt live

theorem compressedDropScore_mono (d t : ℕ) (seed : PerTargetSeed d) :
    Monotone (compressedDropScore d t seed) := by
  intro u v ordered
  by_cases zeroU : u = 0
  · simp [zeroU]
  · by_cases highV : 2*d < v
    · rw [compressedDropScore_top seed highV]
      have := compressedDropScore_lt d t seed u
      omega
    · have zeroV : v ≠ 0 := by omega
      have highU : ¬ 2*d < u := by omega
      have inU : u-1 < (2*d-1)+1 := by omega
      have inV : v-1 < (2*d-1)+1 := by omega
      simp only [compressedDropScore,ite_eq_right zeroU,ite_eq_right zeroV,
        ite_eq_right highU,ite_eq_right highV]
      exact cyclicLevelScore_le_of_le inU inV (Nat.sub_le_sub_right ordered 1)
        (fun same => by rw [same])

def perTargetApprox (S : (Fin n → Bool) → ℕ) (d t : ℕ) (seed : PerTargetSeed d)
    (X : Fin n → Bool) : Bool :=
  decide (compressedDropScore d t seed (S X) % 2 = 1)

private theorem level_parity_of_positive (s : ℕ) (b : Bool) (positive : 0 < s)
    (parity : s % 2 = b.toNat) : decide ((s-1) % 2 = 0) = b := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  cases b <;> simp at parity ⊢ <;> omega

private theorem perTargetApprox_inside (S : (Fin n → Bool) → ℕ) (d t : ℕ)
    (seed : PerTargetSeed d) (X : Fin n → Bool) (positive : 0 < S X) (inside : S X ≤ 2*d)
    (parity : S X % 2 = (f X).toNat) :
    perTargetApprox S d t seed X = overwriteCyclicLevel ((2*d-1)+1) (2*retainedDropPairs d t)
      seed.1.val seed.2 (f X) (S X-1) := by
  unfold perTargetApprox
  have original := level_parity_of_positive (S X) (f X) positive parity
  simp only [compressedDropScore,ite_eq_right (Nat.ne_of_gt positive),ite_eq_right (not_lt_of_ge inside), original]
  rw [cyclicLevelScore_parity]
  cases overwriteCyclicLevel ((2*d-1)+1) (2*retainedDropPairs d t) seed.1.val seed.2 (f X) (S X-1) <;> rfl

/-- Exact errors on every interior score, with zero errors at the two extremes. -/
theorem perTargetApprox_error_card (S : (Fin n → Bool) → ℕ) (d t : ℕ)
    (scoreParity : ∀ X, S X % 2 = (f X).toNat) (scoreRange : ∀ X, S X ≤ 2*d+1)
    (X : Fin n → Bool) :
    (Finset.univ.filter (fun seed : PerTargetSeed d => perTargetApprox S d t seed X ≠ f X)).card =
      if 0 < S X ∧ S X ≤ 2*d then 2*(d-(2^t-1)) else 0 := by
  have parity := scoreParity X
  by_cases zero : S X = 0
  · have out : f X = false := by cases fx : f X <;> simp_all
    simp [perTargetApprox,zero,out]
  · by_cases high : 2*d < S X
    · have top : S X = 2*d+1 := by have := scoreRange X; omega
      have out : f X = true := by
        cases fx : f X <;> simp_all
      have approx (seed : PerTargetSeed d) : perTargetApprox S d t seed X = true := by
        rw [perTargetApprox,compressedDropScore_top seed high]
        have odd : (2*(retainedDropPairs d t+1)-1) % 2 = 1 := by omega
        simp [odd]
      simp [out,approx,not_le_of_gt high]
    · have inside : 0 < S X ∧ S X ≤ 2*d := by omega
      let w : Fin ((2*d-1)+1) := ⟨S X-1,by omega⟩
      have room : 2*retainedDropPairs d t ≤ (2*d-1)+1 := by
        have bound := min_le_left d (2^t-1)
        unfold retainedDropPairs
        omega
      rw [ite_eq_left inside]
      calc
        _ = (2*d-1)+1-2*retainedDropPairs d t := by
          simpa only [perTargetApprox_inside S d t _ X inside.1 inside.2 parity] using
            cyclicOverwrite_error_card room w (f X)
        _ = _ := by
          rw [show (2*d-1)+1 = 2*d by omega,← Nat.mul_sub,retainedDropPairs_sub]

theorem perTargetApprox_error_card_le (S : (Fin n → Bool) → ℕ) (d t : ℕ)
    (scoreParity : ∀ X, S X % 2 = (f X).toNat) (scoreRange : ∀ X, S X ≤ 2*d+1)
    (X : Fin n → Bool) :
    (Finset.univ.filter (fun seed : PerTargetSeed d => perTargetApprox S d t seed X ≠ f X)).card ≤
      2*(d-(2^t-1)) := by
  rw [perTargetApprox_error_card S d t scoreParity scoreRange X]
  split <;> omega

def perTargetApproxGateBudget (d a : ℕ) : ℕ := (2*d+1)*a+6*d+2

/-- If the original score threshold circuits are small, the compressed
function has the corresponding size bound at the lower NOT budget. -/
theorem negation_compiles_perTargetApprox (S : (Fin n → Bool) → ℕ) (d t : ℕ)
    (thresholds : ∀ j : ℕ, 0 < j → j ≤ 2*d+1 → MonotoneComputes a (fun X => decide (j ≤ S X)))
    (seed : PerTargetSeed d) :
    NegationComputes (perTargetApproxGateBudget d a) t (perTargetApprox S d t seed) := by
  classical
  let K := retainedDropPairs d t
  let score (X : Fin n → Bool) := compressedDropScore d t seed (S X)
  have K_le : K ≤ d := min_le_left _ _
  have powerPos : 0 < (2 : ℕ)^t := pow_pos (by decide) _
  have limit : K+1 ≤ 2^t := by
    have bound : K ≤ 2^t-1 := min_le_right _ _
    omega
  have parity (X : Fin n → Bool) : score X % 2 = (perTargetApprox S d t seed X).toNat := by
    change score X % 2 = (decide (score X % 2 = 1)).toNat
    rcases Nat.mod_two_eq_zero_or_one (score X) with even | odd
    · simp [even]
    · simp [odd]
  have range (X : Fin n → Bool) : score X < 2*(K+1) := compressedDropScore_lt d t seed (S X)
  have compressedThresholds (j : ℕ) (positive : 0 < j) (cap : j < 2*(K+1)) :
      MonotoneComputes a (fun X => decide (j ≤ score X)) := by
    have top : j ≤ compressedDropScore d t seed (2*d+1) := by
      rw [compressedDropScore_top seed (by omega)]
      change j ≤ 2*(K+1)-1
      omega
    let reach : ∃ s : ℕ, j ≤ compressedDropScore d t seed s := ⟨2*d+1,top⟩
    let first := Nat.find reach
    have there : j ≤ compressedDropScore d t seed first := Nat.find_spec reach
    have firstPos : 0 < first := by
      by_contra! none
      have empty : first = 0 := by omega
      simp [empty] at there
      omega
    have firstLe : first ≤ 2*d+1 := Nat.find_min' reach top
    apply (thresholds first firstPos firstLe).congr
    intro X
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun order => there.trans (compressedDropScore_mono d t seed order),
      fun hit => Nat.find_min' reach hit⟩
  obtain ⟨C,fit,nots,correct⟩ := negation_compiles_of_score_thresholds (M := K+1) (r := t)
    score parity range (by omega) limit compressedThresholds
  have count : ((K+1)-1)+(K+1) ≤ 2*d+1 := by omega
  have wiring : 4*((K+1)-1)+2*(K+1) ≤ 6*d+2 := by omega
  have fitCost : ((K+1)-1)*a+(K+1)*a+4*((K+1)-1)+2*(K+1) ≤ perTargetApproxGateBudget d a := by
    have gates : ((K+1)-1)*a+(K+1)*a ≤ (2*d+1)*a := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right a count
    unfold perTargetApproxGateBudget
    omega
  exact ⟨C,⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.trans fitCost⟩,nots,correct⟩

noncomputable def dropApprox (f : (Fin n → Bool) → Bool) (t : ℕ)
    (seed : PerTargetSeed (maximumDrops f)) : (Fin n → Bool) → Bool :=
  perTargetApprox (dropScore f) (maximumDrops f) t seed

theorem dropApprox_error_card (f : (Fin n → Bool) → Bool) (t : ℕ) (X : Fin n → Bool) :
    (Finset.univ.filter (fun seed : PerTargetSeed (maximumDrops f) => dropApprox f t seed X ≠ f X)).card =
      if 0 < dropScore f X ∧ dropScore f X ≤ 2*maximumDrops f then
        2*(maximumDrops f-(2^t-1)) else 0 :=
  perTargetApprox_error_card (dropScore f) (maximumDrops f) t (dropScore_parity f) (dropScore_le f) X

theorem negation_compiles_dropApprox (f : (Fin n → Bool) → Bool) (t : ℕ)
    (thresholds : ∀ j : ℕ, 0 < j → j ≤ 2*maximumDrops f+1 →
      MonotoneComputes a (fun X => decide (j ≤ dropScore f X)))
    (seed : PerTargetSeed (maximumDrops f)) :
    NegationComputes (perTargetApproxGateBudget (maximumDrops f) a) t (dropApprox f t seed) :=
  negation_compiles_perTargetApprox (dropScore f) (maximumDrops f) t thresholds seed

end PEqualNP.ResolutionCover.SliceComparator
