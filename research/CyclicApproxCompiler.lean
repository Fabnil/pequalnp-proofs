import CyclicLevelCompression
import CompressedHeightCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

variable {n t g : ℕ}
variable {f : (Fin n → Bool) → Bool}

private theorem weight_lt_levels (X : Fin n → Bool) : hammingWeight X < n+1 :=
  Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))

def cyclicOverwrite (len : ℕ) (start : Fin (n+1)) (fill : Bool)
    (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) : Bool :=
  overwriteCyclicLevel (n+1) len start.val fill (f X) (hammingWeight X)

def cyclicOverwriteGateBudget (n g : ℕ) : ℕ :=
  g+3*hammingWeightThresholdBudget n+6

theorem cb_cyclicOverwrite (source : Cb (Fin n) g f)
    (len : ℕ) (start : Fin (n+1)) (fill : Bool) :
    Cb (Fin n) (cyclicOverwriteGateBudget n g) (cyclicOverwrite len start fill f) := by
  let lower := cb_hammingWeight_threshold n start.val
  let upper := cb_hammingWeight_threshold n (start.val+len)
  let head := cb_hammingWeight_threshold n (start.val+len-(n+1))
  have keeps : Cb (Fin n) (3*hammingWeightThresholdBudget n+4)
      (fun X => decide (keepsCyclicLevel (n+1) len start.val (hammingWeight X))) := by
    apply Cb.congr (((lower.and upper.not).or head.not).mono (by omega))
    intro X
    apply Bool.eq_iff_iff.mpr
    simp [keepsCyclicLevel, not_le]
    omega
  cases fill
  · apply Cb.congr ((keeps.and source).mono (by unfold cyclicOverwriteGateBudget; omega))
    intro X
    by_cases retained : keepsCyclicLevel (n+1) len start.val (hammingWeight X) <;>
      simp [cyclicOverwrite, overwriteCyclicLevel, retained]
  · apply Cb.congr ((keeps.not.or source).mono (by unfold cyclicOverwriteGateBudget; omega))
    intro X
    by_cases retained : keepsCyclicLevel (n+1) len start.val (hammingWeight X) <;>
      simp [cyclicOverwrite, overwriteCyclicLevel, retained]

private theorem cyclicOverwrite_fibers {len : ℕ}
    (start : Fin (n+1)) (fill : Bool) (f : (Fin n → Bool) → Bool) (h : ℕ) :
    let H := cyclicLevelHeight (n+1) len start.val fill
    (∀ X Y, H (hammingWeight X) = h → H (hammingWeight Y) = h →
      cyclicOverwrite len start fill f X = cyclicOverwrite len start fill f Y) ∨
    ∃ k, ∀ X : Fin n → Bool, H (hammingWeight X) = h → hammingWeight X = k := by
  classical
  let H := cyclicLevelHeight (n+1) len start.val fill
  dsimp only
  by_cases live : ∃ X : Fin n → Bool, H (hammingWeight X) = h ∧
      keepsCyclicLevel (n+1) len start.val (hammingWeight X)
  · obtain ⟨X, height, kept⟩ := live
    exact Or.inr ⟨hammingWeight X, fun Y same =>
      (cyclicLevelHeight_fiber_of_kept (weight_lt_levels Y)
        kept (height.trans same.symm)).symm⟩
  · have filled (X : Fin n → Bool) (height : H (hammingWeight X) = h) :
        cyclicOverwrite len start fill f X = fill := by
      have erased : ¬ keepsCyclicLevel (n+1) len start.val (hammingWeight X) :=
        fun kept => live ⟨X,height,kept⟩
      simp [cyclicOverwrite, overwriteCyclicLevel, erased]
    exact Or.inl (fun X Y xHeight yHeight => (filled X xHeight).trans (filled Y yHeight).symm)

def cyclicApproxGateBudget (n t g : ℕ) : ℕ :=
  compressedHeightGateBudget n (2^t) (cyclicOverwriteGateBudget n g)

/-- Every deterministic sample uses at most t negations. The kept block
has exactly twice the allowed number of drops. -/
theorem negation_compiles_cyclicOverwrite (source : Cb (Fin n) g f)
    (start : Fin (n+1)) (fill : Bool) :
    NegationComputes (cyclicApproxGateBudget n t g) t
      (cyclicOverwrite (2*(2^t-1)) start fill f) := by
  let len := 2*(2^t-1)
  let H := cyclicLevelHeight (n+1) len start.val fill
  let F := cyclicOverwrite len start fill f
  have heightMono : Monotone H := cyclicLevelHeight_mono _ _ _ _
  have scoreMono : Monotone (parityScore F H) := by
    intro X Y order
    exact cyclicLevelScore_le_of_le (weight_lt_levels X) (weight_lt_levels Y)
      (hammingWeight_mono order) (fun same => congrArg f (eq_of_le_of_hammingWeight_eq order same))
  have parity (X : Fin n → Bool) : parityScore F H X % 2 = (F X).toNat :=
    cyclicLevelScore_parity _ _ _ _ _ _
  have pos : 0 < (2 : ℕ)^t := by positivity
  have range (X : Fin n → Bool) : parityScore F H X < 2*2^t := by
    have bound := cyclicLevelScore_lt (K := 2^t-1) fill (f X) start.isLt (weight_lt_levels X)
    change parityScore F H X < _ at bound
    omega
  exact negation_compiles_parityScore (cb_cyclicOverwrite source len start fill) H heightMono
    scoreMono parity range (cyclicOverwrite_fibers start fill f) pos le_rfl

/-- The error has exact numerator `N+1 - 2*(2^t-1)` and denominator
`2*(N+1)`. All `2*(N+1)` seeds have a common gate bound. -/
theorem cyclic_approximation_error (source : Cb (Fin n) g f)
    (room : 2*(2^t-1) ≤ n+1) :
    (∀ s : Fin (n+1) × Bool, NegationComputes (cyclicApproxGateBudget n t g) t
      (cyclicOverwrite (2*(2^t-1)) s.1 s.2 f)) ∧
    ∀ X, (Finset.univ.filter (fun s : Fin (n+1) × Bool =>
      cyclicOverwrite (2*(2^t-1)) s.1 s.2 f X ≠ f X)).card = n+1-2*(2^t-1) :=
  ⟨fun s => negation_compiles_cyclicOverwrite source s.1 s.2,
    fun X => cyclicOverwrite_error_card room ⟨hammingWeight X,weight_lt_levels X⟩ (f X)⟩

end PEqualNP.ResolutionCover.SliceComparator
