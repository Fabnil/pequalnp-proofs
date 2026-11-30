import PerTargetRank
import CheckpointRankAverage
import DropRankCircuitBound
import MonotoneFiniteDisjunction

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_1196.DervishBuild1196 (Build)
open PEqualNP.Outside.L_lib_1196.DervishBuild1196.Build (Read)
open scoped BigOperators

variable {n t d g : ℕ}

private theorem monotoneComputes_of_empty_read {j : ℕ} {b : (Fin n → Bool) → Bool}
    (reads : Read input (Build.empty (n+2)) j b) : MonotoneComputes 0 b := by
  let C : Circuit := ⟨[],j⟩
  refine ⟨C,⟨by simp [C,FanInTwo],by simp [C,PEqualNP.MetaComplexity.NestedCover.ReadsBack],
    reads.1,by simp [C,Circuit.size]⟩,by simp [C,Monotone2],?_⟩
  intro X
  have value : C.eval (input X) = b X := reads.2 X
  rw [value]

def monotoneTruthTableBudget (n : ℕ) : ℕ := 2^n*(n*(n-1)+1)

/-- The disjunction of all accepted principal filters computes a monotone
Boolean function with an explicit finite size bound. -/
theorem monotone_compiles_truthTable {b : (Fin n → Bool) → Bool} (mono : Monotone b) :
    MonotoneComputes (monotoneTruthTableBudget n) b := by
  classical
  let Accepted := {z : Fin n → Bool // b z = true}
  have conjunction (z : Accepted) :
      MinPlus.MonotoneDecides (n*(n-1)) (fun X => z.val ≤ X) := by
    let reads (i : Fin n) (X : Fin n → Bool) : Bool := if z.val i then X i else true
    have each (i : Fin n) : MonotoneComputes 0 (reads i) := by
      cases value : z.val i with
      | false =>
        exact (monotoneComputes_of_empty_read
          (MinPlus.shared_read_constant (Build.empty (n+2)) true)).congr
          (fun X => by simp [reads,value])
      | true =>
        exact (monotoneComputes_of_empty_read
          (MinPlus.shared_read_variable (Build.empty (n+2)) i)).congr
          (fun X => by simp [reads,value])
    obtain ⟨C,fit,positive,exactCount⟩ := MinPlus.monotone_decides_count_ge reads each n
    refine ⟨C,by simpa using fit,positive,fun X => (exactCount X).trans ?_⟩
    let S := Finset.univ.filter (fun i => reads i X = true)
    change n ≤ S.card ↔ z.val ≤ X
    constructor
    · intro full
      have all : S = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using full)
      intro i
      have member : i ∈ S := by simp [all]
      have here := (Finset.mem_filter.mp member).2
      apply Bool.le_iff_imp.mpr
      intro high
      simpa [reads,high] using here
    · intro order
      have all : S = Finset.univ := Finset.eq_univ_of_forall fun i => by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        cases value : z.val i with
        | false => simp [reads,value]
        | true => simpa [reads,value] using (Bool.le_iff_imp.mp (order i) value)
      simp [all]
  obtain ⟨C,fit,positive,exactExists⟩ :=
    MinPlus.monotone_decides_exists (fun (z : Accepted) X => z.val ≤ X) conjunction
  have number : Fintype.card Accepted ≤ 2^n := by
    have sub := Fintype.card_le_of_injective (Subtype.val : Accepted → Fin n → Bool) Subtype.val_injective
    simpa [Fintype.card_fun] using sub
  have bound : Fintype.card Accepted*(n*(n-1)+1) ≤ monotoneTruthTableBudget n :=
    Nat.mul_le_mul_right _ number
  refine ⟨C,⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.trans bound⟩,positive,
    fun X => (exactExists X).trans ?_⟩
  exact ⟨fun ⟨z,order⟩ => Bool.le_iff_imp.mp (mono order) z.property,
    fun accepted => ⟨⟨X,accepted⟩,le_rfl⟩⟩

theorem negation_compiles_dropApprox_unconditional (f : (Fin n → Bool) → Bool)
    (t : ℕ) (seed : PerTargetSeed (maximumDrops f)) :
    NegationComputes (perTargetApproxGateBudget (maximumDrops f) (monotoneTruthTableBudget n))
      t (dropApprox f t seed) := by
  apply negation_compiles_dropApprox f t _ seed
  intro j _ _
  apply monotone_compiles_truthTable
  intro X Y order
  apply Bool.le_iff_imp.mpr
  simp only [decide_eq_true_eq]
  exact fun threshold => threshold.trans (dropScore_mono f order)

noncomputable def exactPointwiseNotError (f : (Fin n → Bool) → Bool) (t : ℕ) : ℝ :=
  ((maximumDrops f-(2^t-1) : ℕ) : ℝ)/(2*(maximumDrops f : ℝ))

noncomputable def perTargetUniformMass (d : ℕ) : ℝ :=
  1/(Fintype.card (PerTargetSeed d) : ℝ)

theorem perTargetUniformMass_nonneg (d : ℕ) : 0 ≤ perTargetUniformMass d := by
  unfold perTargetUniformMass
  positivity

theorem perTargetUniformMass_total (d : ℕ) :
    (∑ _ : PerTargetSeed d, perTargetUniformMass d) = 1 := by
  have positive : 0 < (Fintype.card (PerTargetSeed d) : ℝ) := by
    rw [perTargetSeed_card]
    positivity
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,perTargetUniformMass,mul_one_div,
    div_self (ne_of_gt positive)]

/-- The uniform probability bound for any parity score, with zero error at
the two endpoints. The case d = 0 also has zero error. -/
theorem perTargetApprox_pointwise_error_le (S : (Fin n → Bool) → ℕ) (d t : ℕ)
    {f : (Fin n → Bool) → Bool} (scoreParity : ∀ X, S X % 2 = (f X).toNat)
    (scoreRange : ∀ X, S X ≤ 2*d+1) (X : Fin n → Bool) :
    (∑ seed : PerTargetSeed d,
      if perTargetApprox S d t seed X = f X then 0 else perTargetUniformMass d) ≤
        ((d-(2^t-1) : ℕ) : ℝ)/(2*(d : ℝ)) := by
  classical
  let wrong := Finset.univ.filter (fun seed : PerTargetSeed d => perTargetApprox S d t seed X ≠ f X)
  have size : wrong.card ≤ 2*(d-(2^t-1)) :=
    perTargetApprox_error_card_le S d t scoreParity scoreRange X
  have count :
      (∑ seed : PerTargetSeed d, if perTargetApprox S d t seed X = f X then 0 else perTargetUniformMass d) =
        (wrong.card : ℝ)*perTargetUniformMass d := calc
    _ = ∑ _ ∈ wrong, perTargetUniformMass d := by
      rw [show wrong = Finset.univ.filter _ from rfl,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro seed _
      by_cases agree : perTargetApprox S d t seed X = f X <;> simp [agree]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  rw [count]
  by_cases zero : d = 0
  · have noError : wrong.card = 0 := by simpa [zero] using size
    simp [zero,noError]
  · have pos : 0 < d := Nat.pos_of_ne_zero zero
    have sizeReal : (wrong.card : ℝ) ≤ 2*((d-(2^t-1) : ℕ) : ℝ) := by exact_mod_cast size
    calc
      _ ≤ (2*((d-(2^t-1) : ℕ) : ℝ)) * perTargetUniformMass d :=
        mul_le_mul_of_nonneg_right sizeReal (perTargetUniformMass_nonneg d)
      _ = _ := by
        rw [perTargetUniformMass,perTargetSeed_card_of_pos pos]
        push_cast
        ring

theorem dropApprox_pointwise_error_le (f : (Fin n → Bool) → Bool) (t : ℕ) (X : Fin n → Bool) :
    (∑ seed : PerTargetSeed (maximumDrops f),
      if dropApprox f t seed X = f X then 0 else perTargetUniformMass (maximumDrops f)) ≤
        exactPointwiseNotError f t :=
  perTargetApprox_pointwise_error_le (dropScore f) (maximumDrops f) t
    (dropScore_parity f) (dropScore_le f) X

/-- Every finite distribution over t-NOT circuits obeys the descent-number
lower bound, with no size restriction and no assumption on how seeds are weighted. -/
theorem pointwise_not_error_ge {I : Type*} [Fintype I]
    (f : (Fin n → Bool) → Bool) (approx : I → (Fin n → Bool) → Bool)
    (compiled : ∀ i, NegationComputes g t (approx i)) (mass : I → ℝ)
    (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1) (ε : ℝ)
    (pointError : ∀ X, (∑ i, if approx i X = f X then 0 else mass i) ≤ ε) :
    exactPointwiseNotError f t ≤ ε := by
  classical
  let A : Fin n → Bool := fun _ => false
  let B : Fin n → Bool := fun _ => true
  let d := maximumDrops f
  let R (i : I) := dropCount (approx i)
  have positiveError : 0 ≤ ε := (Finset.sum_nonneg fun i _ => by
    by_cases matchBit : approx i A = f A <;> simp [matchBit,nonneg i]).trans (pointError A)
  obtain ⟨W,hw⟩ := dropCount_certificate f B
  let left (i : Fin d) := W (dropBefore i)
  let right (i : Fin d) := W (dropAfter i)
  have order : A ≤ B := fun _ => Bool.false_le true
  have initial (i : Fin d) : A ≤ left i := fun _ => Bool.false_le _
  have up (i : Fin d) : left i ≤ right i := hw.1 (by change 2*i.val ≤ 2*i.val+1; omega)
  have final (i : Fin d) : right i ≤ B := hw.2.1 _
  have ordered ⦃i j : Fin d⦄ (lt : i < j) : right i ≤ left j :=
    hw.1 (by change 2*i.val+1 ≤ 2*j.val; change i.val < j.val at lt; omega)
  have leftError (i : Fin d) : (∑ j, if approx j (left i) = true then 0 else mass j) ≤ ε := by
    have yes : f (left i) = true := (hw.2.2 i).1
    simpa [yes] using pointError (left i)
  have rightError (i : Fin d) : (∑ j, if approx j (right i) = false then 0 else mass j) ≤ ε := by
    have no : f (right i) = false := (hw.2.2 i).2
    simpa [no] using pointError (right i)
  have counted := averaged_rank_gap_of_disjoint_drops A B order left right initial up final ordered
    approx R (fun i => dropCount_mono (approx i))
    (fun i X Y le yes no => dropCount_lt_of_drop (approx i) le yes no)
    mass nonneg total ε leftError rightError
  have capped : (∑ i, mass i*((R i B : ℝ)-(R i A : ℝ))) ≤ ((2^t-1 : ℕ) : ℝ) := calc
    _ ≤ ∑ i, mass i*((2^t-1 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have upper : R i B ≤ 2^t-1 := by
        have strict := dropCount_lt_of_negationComputes (compiled i) B
        dsimp [R]
        omega
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast upper)) (nonneg i)
    _ = _ := by rw [← Finset.sum_mul,total,one_mul]
  change ((d-(2^t-1) : ℕ) : ℝ)/(2*(d : ℝ)) ≤ ε
  by_cases enough : d ≤ 2^t-1
  · simpa [Nat.sub_eq_zero_of_le enough] using positiveError
  · have room : 2^t-1 ≤ d := by omega
    have denominator : 0 < 2*(d : ℝ) := by exact_mod_cast (show 0 < 2*d by omega)
    apply (div_le_iff₀ denominator).mpr
    rw [Nat.cast_sub room]
    have bound := counted.trans capped
    linarith

/-- Optimal pointwise error among finite distributions over circuits with
at most t NOT gates, allowing arbitrary finite size. -/
theorem pointwise_not_error_iff (f : (Fin n → Bool) → Bool) (t : ℕ) (ε : ℝ) :
    (∃ (I : Type) (finite : Fintype I) (g : ℕ)
      (approx : I → (Fin n → Bool) → Bool) (mass : I → ℝ),
      (∀ i, NegationComputes g t (approx i)) ∧ (∀ i, 0 ≤ mass i) ∧
      (@Finset.univ I finite).sum mass = 1 ∧
      ∀ X, (@Finset.univ I finite).sum (fun i => if approx i X = f X then 0 else mass i) ≤ ε)
      ↔ exactPointwiseNotError f t ≤ ε := by
  constructor
  · rintro ⟨I,finite,g,approx,mass,compiled,nonneg,total,pointError⟩
    exact pointwise_not_error_ge f approx compiled mass nonneg total ε pointError
  · intro room
    refine ⟨PerTargetSeed (maximumDrops f),inferInstance,_,dropApprox f t,
      fun _ => perTargetUniformMass (maximumDrops f),negation_compiles_dropApprox_unconditional f t,
      fun _ => perTargetUniformMass_nonneg _,perTargetUniformMass_total _,?_⟩
    exact fun X => (dropApprox_pointwise_error_le f t X).trans room

end PEqualNP.ResolutionCover.SliceComparator
