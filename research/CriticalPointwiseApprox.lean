import SingleLayerApprox
import CriticalCutEquivalence
import DropRankCircuitBound
import ParityReachInterval

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)
open scoped BigOperators NNReal

variable {n r s g : ℕ} {I : Type*} [Fintype I]
variable {f : (Fin n → Bool) → Bool}

/-- Mass of samples whose output differs from the target at this word.
The weights need not be normalized. -/
noncomputable def pointwiseErrorMass (weight : I → ℝ≥0)
    (family : I → (Fin n → Bool) → Bool) (f : (Fin n → Bool) → Bool)
    (X : Fin n → Bool) : ℝ≥0 :=
  ∑ i, if family i X = f X then 0 else weight i

/-- A bad sample must be wrong at some point of the finite test set. -/
theorem sampleMass_le_sum_pointwiseErrorMass (weight : I → ℝ≥0)
    (family : I → (Fin n → Bool) → Bool) (f : (Fin n → Bool) → Bool)
    (tests : Finset (Fin n → Bool)) (bad : I → Prop) [DecidablePred bad]
    (findError : ∀ i, bad i → ∃ X ∈ tests, family i X ≠ f X) :
    (∑ i, if bad i then weight i else 0) ≤ ∑ X ∈ tests, pointwiseErrorMass weight family f X := by
  unfold pointwiseErrorMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  by_cases fails : bad i
  · obtain ⟨X, mem, mismatch⟩ := findError i fails
    simpa only [ite_eq_left fails, ite_eq_right mismatch] using
      (Finset.single_le_sum
        (f := fun Y => if family i Y = f Y then (0 : ℝ≥0) else weight i)
        (fun _ _ => zero_le) mem)
  · simp [fails]

/-- Every critical circuit misses a word of any fully alternating chain. -/
theorem misses_fullParityChain {source : (Fin n → Bool) → Bool}
    {C : ℕ → Fin n → Bool} (shape : n+1 = 2*2^r)
    (chain : HammingSaturatedChain (fun _ : Fin n => true) C)
    (parity : ∀ j ≤ n, f (C j) = decide (j % 2 = 0))
    (compiled : NegationComputes s r source) :
    ∃ j : Fin (n+1), source (C j.val) ≠ f (C j.val) := by
  by_contra! agrees
  let W : Fin (2*2^r) → Fin n → Bool := fun j => C j.val
  have labels (j : Fin (2*2^r)) : source (W j) = decide (j.val % 2 = 0) := by
    have room : j.val < n+1 := (congrArg (fun t => j.val < t) shape).mpr j.isLt
    exact (agrees ⟨j.val,room⟩).trans (parity _ (Nat.le_of_lt_succ room))
  have drops : DropCertificate source (fun _ : Fin n => true) W := by
    refine ⟨fun _ _ order => chain.1 order, fun _ i => Bool.le_true _, fun i => ?_⟩
    have even : (2*i.val) % 2 = 0 := by omega
    have odd : (2*i.val+1) % 2 ≠ 0 := by omega
    exact ⟨by simpa only [dropBefore, even, decide_true] using labels (dropBefore i),
      by simpa only [dropAfter, odd, decide_false] using labels (dropAfter i)⟩
  have enough := (exists_dropCertificate_iff_le_dropCount _ _ _).mp ⟨W,drops⟩
  exact (not_lt_of_ge enough) (dropCount_lt_of_negationComputes compiled (fun _ => true))

/-- The alternating chain certifies a pointwise error at least 1/(n+1)
for every distribution supported on circuits using the critical budget. -/
theorem critical_pointwise_error_of_fullParityChain
    (shape : n+1 = 2*2^r) (chain : HasFullParityChain f (fun _ : Fin n => true))
    (weight : I → ℝ≥0) (family : I → (Fin n → Bool) → Bool)
    (compiled : ∀ i, NegationComputes s r (family i)) :
    ∃ X, (∑ i, weight i) ≤ (n+1 : ℝ≥0)*pointwiseErrorMass weight family f X := by
  classical
  obtain ⟨C,saturated,values⟩ := chain
  let tests := (Finset.univ : Finset (Fin (n+1))).image (fun i => C i.val)
  have parity (j : ℕ) (within : j ≤ n) : f (C j) = decide (j % 2 = 0) :=
    values j (by simpa [hammingWeight] using within)
  have every : (∑ i, weight i) ≤ ∑ X ∈ tests, pointwiseErrorMass weight family f X := by
    simpa only [ite_eq_left trivial] using
      sampleMass_le_sum_pointwiseErrorMass weight family f tests (fun _ => True) (fun i _ => by
        obtain ⟨j, mismatch⟩ := misses_fullParityChain shape saturated parity (compiled i)
        exact ⟨C j.val, Finset.mem_image_of_mem _ (Finset.mem_univ j), mismatch⟩)
  have nonempty : tests.Nonempty := ⟨C 0, Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin (n+1)))⟩
  obtain ⟨X, _, maxError⟩ := Finset.exists_max_image tests (pointwiseErrorMass weight family f) nonempty
  have tested : tests.card ≤ n+1 := Finset.card_image_le.trans_eq (by simp)
  refine ⟨X, every.trans ?_⟩
  calc
    _ ≤ ∑ Y ∈ tests, pointwiseErrorMass weight family f X :=
      Finset.sum_le_sum (fun Y member => maxError Y member)
    _ = (tests.card : ℝ≥0)*pointwiseErrorMass weight family f X := by simp [nsmul_eq_mul]
    _ ≤ (n+1 : ℝ≥0)*pointwiseErrorMass weight family f X := by
      gcongr
      exact_mod_cast tested

theorem evenParity_hasFullParityChain (n : ℕ) :
    HasFullParityChain (fun X : Fin n → Bool => decide (hammingWeight X % 2 = 0))
      (fun _ => true) := by
  obtain ⟨C, chain, _⟩ := exists_hammingSaturatedChain_through
    (Y := fun _ : Fin n => false) (X := fun _ => true) (fun _ => Bool.false_le true)
  refine ⟨C, chain, fun k within => ?_⟩
  change decide (hammingWeight (C k) % 2 = 0) = _
  rw [chain.2.2 k within]

theorem critical_parity_pointwise_error (shape : n+1 = 2*2^r)
    (weight : I → ℝ≥0) (family : I → (Fin n → Bool) → Bool)
    (compiled : ∀ i, NegationComputes s r (family i)) :
    ∃ X, (∑ i, weight i) ≤ (n+1 : ℝ≥0)*
      pointwiseErrorMass weight family (fun X => decide (hammingWeight X % 2 = 0)) X :=
  critical_pointwise_error_of_fullParityChain shape (evenParity_hasFullParityChain n)
    weight family compiled

theorem criticalInfeasible_hasFullParityChain (shape : n+1 = 2*2^r)
    (source : Cb (Fin n) g f) (infeasible : ¬ ∃ s, NegationComputes s r f) :
    HasFullParityChain f (fun _ => true) := by
  classical
  have keepsOffLayer (k : Fin (n+1))
      (off : ∀ X, hammingWeight X = k.val → ¬ OnParity f X) : False := by
    have same : eraseParityLayer f k = f := by
      funext X
      by_contra mismatch
      obtain ⟨layer, parity⟩ := (eraseParityLayer_ne_iff f k X).mp mismatch
      exact off X layer parity
    have fit := negation_compiles_eraseParityLayer shape source k
    rw [same] at fit
    exact infeasible ⟨_,fit⟩
  have bottomOn : OnParity f (fun _ => false) := by
    by_contra off
    apply keepsOffLayer 0
    intro X layer
    have bottom : (fun _ : Fin n => false) = X :=
      eq_of_le_of_hammingWeight_eq (fun _ => Bool.false_le _) (by simpa [hammingWeight] using layer.symm)
    simpa only [← bottom] using off
  have topOn : OnParity f (fun _ => true) := by
    by_contra off
    apply keepsOffLayer (Fin.last n)
    intro X layer
    have top : X = (fun _ : Fin n => true) :=
      eq_of_le_of_hammingWeight_eq (fun _ => Bool.le_true _) (by simpa [hammingWeight] using layer)
    simpa only [top] using off
  have odd : n % 2 ≠ 0 := by omega
  have bottom : f (fun _ => false) = true := by simpa [OnParity,hammingWeight] using bottomOn
  have top : f (fun _ => true) = false := by simpa [OnParity,hammingWeight,odd] using topOn
  by_cases path : ParityReach f (fun _ => false) (fun _ => true)
  · exact fullParityChain_of_parityReach bottom path
  · exact (infeasible ((exists_negationComputes_iff_no_parity_path shape bottom top).mpr path)).elim

/-- Infeasible total targets have the same error threshold as parity. -/
theorem critical_infeasible_pointwise_error (shape : n+1 = 2*2^r)
    (source : Cb (Fin n) g f) (infeasible : ¬ ∃ s, NegationComputes s r f)
    (weight : I → ℝ≥0) (family : I → (Fin n → Bool) → Bool)
    (compiled : ∀ i, NegationComputes s r (family i)) :
    ∃ X, (∑ i, weight i) ≤ (n+1 : ℝ≥0)*pointwiseErrorMass weight family f X :=
  critical_pointwise_error_of_fullParityChain shape
    (criticalInfeasible_hasFullParityChain shape source infeasible) weight family compiled

/-- With equal sample weights the total mass is n+1 and every point has
error mass at most one. -/
theorem critical_uniform_layer_error (shape : n+1 = 2*2^r) (source : Cb (Fin n) g f) :
    (∀ k, NegationComputes (singleLayerApproxGateBudget n g) r (eraseParityLayer f k)) ∧
    ∀ X, pointwiseErrorMass (fun _ : Fin (n+1) => 1) (eraseParityLayer f) f X ≤ 1 := by
  refine ⟨negation_compiles_eraseParityLayer shape source, fun X => ?_⟩
  let bad := (Finset.univ : Finset (Fin (n+1))).filter (fun k => eraseParityLayer f k X ≠ f X)
  have sum : pointwiseErrorMass (fun _ : Fin (n+1) => 1) (eraseParityLayer f) f X =
      (bad.card : ℝ≥0) := by
    calc
      _ = ∑ k ∈ bad, (1 : ℝ≥0) := by
        simp only [pointwiseErrorMass, bad, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases agrees : eraseParityLayer f k X = f X <;> simp [agrees]
      _ = _ := by simp [nsmul_eq_mul]
  rw [sum, show bad.card = _ from eraseParityLayer_error_card f X]
  split <;> norm_num

end PEqualNP.ResolutionCover.SliceComparator
