import NearFischerRank
import NearFischerSaturatedOrdinary
import NearFischerCanonicalBarrier
import RankGuardCircuit

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (Cb)
open MinPlus (MonotoneDecides)

variable {n M r g a b q d : ℕ}

private theorem weight_le (X : Fin n → Bool) : hammingWeight X ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

private theorem bandBudget_width (n g : ℕ) {d e : ℕ} (within : d ≤ e) :
    bandGateBudget n d g ≤ bandGateBudget n e g := by
  unfold bandGateBudget
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) within)
  omega

/-- Compile a monotone function presented on a band, clipping the upper
edge if the specified band extends past the last available layer. -/
theorem monotone_compiles_padded_band {F f : (Fin n → Bool) → Bool}
    (source : Cb (Fin n) g f) (monotone : Monotone F) (known : F = bandExtension q d f) :
    MonotoneComputes (bandGateBudget n d g) F := by
  by_cases lower : q ≤ n
  · let e := min d (n-q)
    have capped : e ≤ d := min_le_left _ _
    have room : q+e ≤ n := by
      have := min_le_right d (n-q)
      omega
    have agrees (X : Fin n → Bool) :
        bandExtension q e f X = F X := by
      rw [known]
      have top : hammingWeight X ≤ q+e ↔ hammingWeight X ≤ q+d := by
        by_cases within : d ≤ n-q
        · simp only [e,min_eq_left within]
        · have weight := weight_le X
          have eq : q+e = n := by
            dsimp [e]
            rw [min_eq_right (by omega)]
            omega
          simp only [eq]
          omega
      simp only [bandExtension, top]
    have localMono : HammingBandMonotone q e f := by
      intro X Y insideX insideY ordered
      have valueX : f X = F X := (bandExtension_eq_of_inside insideX).symm.trans (agrees X)
      have valueY : f Y = F Y := (bandExtension_eq_of_inside insideY).symm.trans (agrees Y)
      rw [valueX, valueY]
      exact monotone ordered
    exact ((monotone_compiles_hamming_band room source localMono).congr agrees).mono
      (bandBudget_width n g capped)
  · let C : Circuit := ⟨[],n⟩
    have falseOutput (X : Fin n → Bool) : F X = false :=
      congrFun known X |>.trans (bandExtension_eq_of_below ((weight_le X).trans_lt (Nat.lt_of_not_ge lower)))
    refine ⟨C,⟨by simp [C,FanInTwo],by simp [C,ReadsBack],by simp [C,Circuit.size],
      by simp [C,Circuit.size]⟩,by simp [C,Monotone2],?_⟩
    intro X
    change (input X).getD n false = true ↔ F X = true
    rw [falseOutput X,input,List.getD_append_right _ _ _ _ (by simp)]
    simp

/-- Explicit total gate budget for one-slice guards and one unary inverter. -/
def nearFischerGateBudget (n M g : ℕ) : ℕ :=
  (M-1)*bandGateBudget n 0 (g+1)+M*bandGateBudget n 0 g+4*(M-1)+2*M

/-- An ordinary circuit can be compiled near Fischer's bound whenever the
simple Hamming rank fits in the available range. -/
theorem negation_compiles_near_fischer_rank {f : (Fin n → Bool) → Bool}
    (source : Cb (Fin n) g f) (positive : 0 < M) (limit : M ≤ 2^r)
    (range : ∀ X, nearFischerRank f X < M) :
    NegationComputes (nearFischerGateBudget n M g) r f := by
  have thresholds (i : Fin (M-1)) :
      MonotoneComputes (bandGateBudget n 0 (g+1)) (nearFischerThreshold f (i.val+1)) :=
    monotone_compiles_padded_band (Cb.not source) (nearFischerThreshold_mono f _)
      (nearFischerThreshold_band f _ (by omega))
  have guards (i : Fin M) :
      MonotoneComputes (bandGateBudget n 0 g) (nearFischerGuard f i.val) :=
    monotone_compiles_padded_band source (nearFischerGuard_mono f _) (nearFischerGuard_band f _)
  exact negation_compiles_rank_guards (nearFischerRank f) f positive range limit thresholds guards

/-- One fewer NOT than Fischer's general bound is available outside the
saturated endpoint case. No circuit assumption is used beyond the given
ordinary circuit for the original single-output function. -/
theorem negation_compiles_one_below_fischer {f : (Fin n → Bool) → Bool}
    (source : Cb (Fin n) g f)
    (room : n+1 < 2*2^n.log2 ∨ f (fun _ => false) = false ∨ f (fun _ => true) = true) :
    NegationComputes (nearFischerGateBudget n (2^n.log2) g) n.log2 f :=
  negation_compiles_near_fischer_rank source (by positivity) le_rfl
    ((nearFischerRank_fits_log2_iff f).mpr room)

/-- In the saturated case the rank thresholds and its guards occupy at
most three layers each. The supplied ordinary circuits for these tests
are compiled separately before the shared inversion. -/
theorem negation_compiles_saturated_rank {f : (Fin n → Bool) → Bool}
    (δ : (Fin n → Bool) → ℕ) (bottom : f (fun _ => false) = true)
    (δMono : Monotone δ) (increases : ∀ ⦃X Y⦄, X ≤ Y → f X = true → f Y = false → δ X < δ Y)
    (dominated : ∀ X, δ X ≤ nearFischerRank f X) (δCap : ∀ X, δ X < M)
    (positive : 0 < M) (room : n < 2*M) (limit : M ≤ 2^r)
    (thresholds : ∀ j : Fin (M-1), Cb (Fin n) a (nearFischerSaturatedThreshold f δ (j.val+1)))
    (guards : ∀ i : Fin M, Cb (Fin n) b (nearFischerSaturatedGuard f δ i.val)) :
    NegationComputes ((M-1)*bandGateBudget n 2 a+M*bandGateBudget n 2 b+4*(M-1)+2*M) r f := by
  have T (j : Fin (M-1)) :
      MonotoneComputes (bandGateBudget n 2 a) (nearFischerSaturatedThreshold f δ (j.val+1)) :=
    monotone_compiles_padded_band (thresholds j) (nearFischerSaturatedThreshold_mono f δ δMono _)
      (nearFischerSaturatedThreshold_band f δ bottom dominated _ (by omega))
  have G (i : Fin M) :
      MonotoneComputes (bandGateBudget n 2 b) (nearFischerSaturatedGuard f δ i.val) :=
    monotone_compiles_padded_band (guards i) (nearFischerSaturatedGuard_mono f δ δMono increases _)
      (nearFischerSaturatedGuard_band f δ bottom dominated _)
  exact negation_compiles_rank_guards (nearFischerSaturatedRank f δ) f positive
    (nearFischerSaturatedRank_lt f δ room δCap) limit T G

/-- The affected rank threshold and guard budgets can be expressed using
only the original circuit and the ordinary threshold budget for δ. -/
def saturatedNegationGateBudget (n M g h : ℕ) : ℕ :=
  (M-1)*bandGateBudget n 2 (nearFischerSaturatedThresholdBudget n g h)+
      M*bandGateBudget n 2 (nearFischerSaturatedGuardBudget n g h)+4*(M-1)+2*M

theorem negation_compiles_with_bounded_rank {f : (Fin n → Bool) → Bool} {h : ℕ}
    (δ : (Fin n → Bool) → ℕ) (bottom : f (fun _ => false) = true)
    (δMono : Monotone δ) (increases : ∀ ⦃X Y⦄, X ≤ Y → f X = true → f Y = false → δ X < δ Y)
    (dominated : ∀ X, δ X ≤ nearFischerRank f X) (δCap : ∀ X, δ X < M)
    (positive : 0 < M) (room : n < 2*M) (limit : M ≤ 2^r)
    (source : Cb (Fin n) g f)
    (auxiliary : ∀ j : Fin M, Cb (Fin n) h (fun X => decide (j.val ≤ δ X))) :
    NegationComputes (saturatedNegationGateBudget n M g h) r f := by
  have range := nearFischerSaturatedRank_lt f δ room δCap
  exact negation_compiles_saturated_rank δ bottom δMono increases dominated δCap positive room limit
    (fun j => cb_nearFischer_saturated_threshold source auxiliary range (j.val+1))
    (fun i => cb_nearFischer_saturated_guard source auxiliary range i.val)

/-- If the next rank class is wholly accepting, merging it with the
previous one gives a small circuit even at the saturated input length. -/
theorem negation_compiles_after_rank_merge {f : (Fin n → Bool) → Bool} {cut : ℕ}
    (source : Cb (Fin n) g f) (bottom : f (fun _ => false) = true)
    (cutRoom : cut < M) (room : n < 2*M) (limit : M ≤ 2^r)
    (upperTrue : ∀ X, nearFischerRank f X = cut+1 → f X = true) :
    NegationComputes (saturatedNegationGateBudget n M g (nearFischerThresholdBudget n g)) r f := by
  let δ := nearFischerMergedRank f cut
  have rankCap (X : Fin n → Bool) : nearFischerRank f X ≤ M := by
    have weight := weight_le X
    have offset := nearFischerOffset_le f
    unfold nearFischerRank
    omega
  have auxiliary (j : Fin M) :
      Cb (Fin n) (nearFischerThresholdBudget n g) (fun X => decide (j.val ≤ δ X)) := by
    let index := if j.val ≤ cut then j.val else j.val+1
    apply Cb.congr (cb_nearFischer_threshold source index)
    intro X
    apply Bool.eq_iff_iff.mpr
    simp only [nearFischerThreshold,decide_eq_true_eq]
    change index ≤ nearFischerRank f X ↔ j.val ≤ nearFischerMergedRank f cut X
    dsimp only [index,nearFischerMergedRank]
    split <;> split <;> omega
  exact negation_compiles_with_bounded_rank δ bottom (nearFischerMergedRank_mono f cut)
    (by
      intro X Y order one zero
      exact nearFischerMergedRank_lt_of_drop f cut upperTrue order one zero)
    (fun X => (nearFischerMergedRank_bounds f cut X).2) (nearFischerMergedRank_lt f cutRoom rankCap)
    (Nat.zero_lt_of_lt cutRoom) room limit source auxiliary

end PEqualNP.ResolutionCover.SliceComparator
