import NearFischerSaturatedRank
import HammingBandMonotoneCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb cmp_counter cnt)

variable {n : ℕ}

def hammingWeightThresholdBudget (n : ℕ) : ℕ :=
  (n+1)*((n+1)*6)+((n+1)*2+1)

private theorem counter_at_end (X : Fin n → Bool) : cnt X n = hammingWeight X := by
  unfold cnt hammingWeight
  congr 1
  ext i
  simp

/-- Read the complete counter and disjoin all admissible weight levels. -/
theorem cb_hammingWeight_threshold (n t : ℕ) :
    Cb (Fin n) (hammingWeightThresholdBudget n) (fun X => decide (t ≤ hammingWeight X)) := by
  let pick (j : Fin (n+1)) (word : (Fin (n+1) × Fin (n+1)) → Bool) : Bool :=
    if t ≤ j.val then word (Fin.last n,j) else false
  have bits (j : Fin (n+1)) : Cb (Fin (n+1) × Fin (n+1)) 1 (pick j) := by
    by_cases selected : t ≤ j.val
    · simpa only [pick,ite_eq_left selected] using
        (Cb.var (Fin.last n,j)).mono (by decide : (0 : ℕ) ≤ 1)
    · simpa only [pick,ite_eq_right selected] using
        (Cb.const (ι := Fin (n+1) × Fin (n+1)) false)
  have joined : Cb (Fin (n+1) × Fin (n+1)) ((n+1)*2+1)
      (fun word => decide (∃ j, pick j word = true)) := by
    have built := Cb.bigOr bits
    rw [Fintype.card_fin] at built
    exact Cb.congr built (fun _ => Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]))
  apply Cb.congr (Cb.comp (cmp_counter n n) joined)
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j,mark⟩
    by_cases enough : t ≤ j.val
    · have eq : hammingWeight X = j.val := by
        simpa only [pick,ite_eq_left enough,decide_eq_true_eq,Fin.val_last,counter_at_end] using mark
      simpa only [eq] using enough
    · simp only [pick,ite_eq_right enough,Bool.false_eq_true] at mark
  · intro enough
    have cap : hammingWeight X ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
    let j : Fin (n+1) := ⟨hammingWeight X,by omega⟩
    exact ⟨j,by simp [pick,j,enough,counter_at_end]⟩

def nearFischerThresholdBudget (n g : ℕ) : ℕ := 2*hammingWeightThresholdBudget n+g+3

/-- A rank threshold uses two weight comparisons and the original bit. -/
theorem cb_nearFischer_threshold {g : ℕ} {f : (Fin n → Bool) → Bool}
    (compiled : Cb (Fin n) g f) (t : ℕ) :
    Cb (Fin n) (nearFischerThresholdBudget n g) (nearFischerThreshold f t) := by
  by_cases zero : t = 0
  · subst t
    refine Cb.congr ((Cb.const true).mono (by unfold nearFischerThresholdBudget; omega)) ?_
    intro X
    simp [nearFischerThreshold]
  · let q := 2*t-nearFischerOffset f
    have high := cb_hammingWeight_threshold n (q+1)
    have low := cb_hammingWeight_threshold n q
    apply Cb.congr ((high.or (low.and compiled.not)).mono (by unfold nearFischerThresholdBudget; omega))
    intro X
    apply Bool.eq_iff_iff.mpr
    rw [nearFischerThreshold_true_iff]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    have offset := nearFischerOffset_le f
    have split : q+nearFischerOffset f = 2*t :=
      Nat.sub_add_cancel (by omega)
    cases f X <;> simp [Bool.toNat] <;> omega

def nearFischerSaturatedThresholdBudget (n g h : ℕ) : ℕ := nearFischerThresholdBudget n g+h+1

def nearFischerSaturatedGuardBudget (n g h : ℕ) : ℕ := 2*nearFischerSaturatedThresholdBudget n g h+g+2

/-- Saturation disjoins the rank threshold with the supplied auxiliary threshold. -/
theorem cb_nearFischer_saturated_threshold {M g h : ℕ}
    {f : (Fin n → Bool) → Bool} {δ : (Fin n → Bool) → ℕ} (compiled : Cb (Fin n) g f)
    (auxiliary : ∀ j : Fin M, Cb (Fin n) h (fun X => decide (j.val ≤ δ X)))
    (range : ∀ X, nearFischerSaturatedRank f δ X < M) (t : ℕ) :
    Cb (Fin n) (nearFischerSaturatedThresholdBudget n g h) (nearFischerSaturatedThreshold f δ t) := by
  by_cases zero : t = 0
  · subst t
    refine Cb.congr ((Cb.const true).mono (by unfold nearFischerSaturatedThresholdBudget; omega)) ?_
    intro X
    simp [nearFischerSaturatedThreshold]
  by_cases inside : t < M
  · apply Cb.congr ((cb_nearFischer_threshold compiled (t+1)).or (auxiliary ⟨t,inside⟩))
    intro X
    apply Bool.eq_iff_iff.mpr
    rw [nearFischerSaturatedThreshold_true_iff f δ t (Nat.zero_lt_of_ne_zero zero)]
    simp only [Bool.or_eq_true,nearFischerThreshold,decide_eq_true_eq]
  · refine Cb.congr ((Cb.const false).mono (by unfold nearFischerSaturatedThresholdBudget; omega)) ?_
    intro X
    have outside : ¬ t ≤ nearFischerSaturatedRank f δ X := by have := range X; omega
    simp [nearFischerSaturatedThreshold,outside]

/-- A saturated guard combines two consecutive thresholds and one copy of f. -/
theorem cb_nearFischer_saturated_guard {M g h : ℕ}
    {f : (Fin n → Bool) → Bool} {δ : (Fin n → Bool) → ℕ} (compiled : Cb (Fin n) g f)
    (auxiliary : ∀ j : Fin M, Cb (Fin n) h (fun X => decide (j.val ≤ δ X)))
    (range : ∀ X, nearFischerSaturatedRank f δ X < M) (t : ℕ) :
    Cb (Fin n) (nearFischerSaturatedGuardBudget n g h) (nearFischerSaturatedGuard f δ t) := by
  have high := cb_nearFischer_saturated_threshold compiled auxiliary range (t+1)
  have low := cb_nearFischer_saturated_threshold compiled auxiliary range t
  apply Cb.congr ((high.or (low.and compiled)).mono (by unfold nearFischerSaturatedGuardBudget; omega))
  intro X
  rfl

end PEqualNP.ResolutionCover.SliceComparator
