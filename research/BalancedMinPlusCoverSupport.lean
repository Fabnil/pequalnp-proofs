import MinPlusRepairBranchCount
import DegreeFiberHittingCover
import BalancedMinPlusAnyFactor

namespace PEqualNP.ResolutionCover.MinPlus

open RationalSimulation (unitCostRows)
open scoped BigOperators

theorem AffineForm.eval_zeroCosts_eq_zero_iff {V : Type} [Fintype V] (f : AffineForm V) (allow : V → Bool) :
    f.eval (zeroCosts allow) = 0 ↔ f.bias = 0 ∧ ∀ t ∈ f.support, allow t = true := by
  classical
  rw [f.eval_zeroCosts, Nat.cast_eq_zero, Nat.add_eq_zero_iff]
  refine and_congr_right fun _ => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro zero t hit
    cases bit : allow t with
    | true => rfl
    | false =>
      have empty := zero t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bit⟩)
      exact (Nat.ne_of_gt ((f.mem_support t).mp hit) empty).elim
  · intro permitted t hit
    by_contra nonzero
    have h := permitted t ((f.mem_support t).mpr (Nat.pos_of_ne_zero nonzero))
    exact Bool.noConfusion (h.symm.trans (Finset.mem_filter.mp hit).2)

theorem AffineForm.card_support_le_total {V : Type} [Fintype V] (f : AffineForm V) :
    f.support.card ≤ ∑ t, f.coeff t := by
  classical
  calc
    _ = ∑ _t ∈ f.support, (1 : ℕ) := by simp
    _ ≤ ∑ t ∈ f.support, f.coeff t := Finset.sum_le_sum fun t mem =>
      Nat.succ_le_of_lt ((f.mem_support t).mp mem)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end PEqualNP.ResolutionCover.MinPlus

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF perfect_iff_unique incident satisfies_of_hit_fibers_of_card_le)
open Polytope (selectedCoordinates)
open MinPlus (AffineForm Branch zeroCosts)
open MatchingStarCNF (DetectsBinaryZero)
open scoped BigOperators

theorem balanced_zeroCosts_of_allowed_card {B : Finset Triple} {q : ℕ} (half : B.card = 2*q)
    {allow : ↥B → Bool} (size : (selectedCoordinates allow).card = q) : BalancedBinaryCost B (zeroCosts allow) := by
  classical
  have partition : unitCostRows allow = Finset.univ \ selectedCoordinates allow := by
    ext t
    cases bit : allow t <;> simp [unitCostRows, selectedCoordinates, bit]
  have tHalf : B.card/2 = q := by omega
  refine ⟨fun t => ?_, ?_⟩
  · cases bit : allow t <;> simp [zeroCosts, bit]
  · rw [sum_zeroCosts_eq_card_unitCostRows, partition, Finset.card_sdiff_of_subset
      (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe, size, tHalf, half]
    congr 1
    omega

private theorem capped_degreeFiber_row_card {B : Finset Triple} (i : Fin 3) (j : ℕ) :
    (Finset.univ.filter (fun t : ↥B => t.val i = j)).card = (degreeFiber B i j).card := by
  let emb : ↥B ↪ Triple := Function.Embedding.subtype (· ∈ B)
  have same : (Finset.univ.filter (fun t : ↥B => t.val i = j)).map emb = degreeFiber B i j := by
    ext u
    rw [Finset.mem_map, mem_degreeFiber]
    constructor
    · rintro ⟨t,mem,eq⟩
      have same : t.val = u := eq
      exact ⟨same ▸ t.property, same ▸ (Finset.mem_filter.mp mem).2⟩
    · rintro ⟨member,label⟩
      exact ⟨⟨u,member⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,label⟩,rfl⟩
  rw [← same, Finset.card_map]

/-- An affine branch of zero bias with at most one cover's worth of distinct
rows must itself specify a perfect cover. An unhit label provides a direct
balanced input on which the branch would falsely give zero. -/
theorem satisfies_of_balanced_zero_branch_support {B : Finset Triple} {q s : ℕ}
    (C : MinPlus.Circuit ↥B s) (big : 3 ≤ q) (half : B.card = 2*q)
    (shores : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (zeroTest : ∀ allow, BalancedBinaryCost B (zeroCosts allow) →
      (C.eval (zeroCosts allow) C.output = 0 ↔ CoverInAllowed B allow))
    (b : Branch C) (bias : (C.branchForm b C.output).bias = 0)
    (cap : (C.branchForm b C.output).support.card ≤ q) :
    Satisfies (fun t => decide (t ∈ (C.branchForm b C.output).support)) (perfectCNF B) := by
  classical
  let f := C.branchForm b C.output
  apply satisfies_of_hit_fibers_of_card_le f.support shores cap
  intro i j occurs
  by_contra missing
  let F : Finset ↥B := Finset.univ.filter (fun t => t.val i = j)
  have sizeF : F.card ≤ 3 := by
    rw [show F.card = (degreeFiber B i j).card from capped_degreeFiber_row_card i j]
    exact degree i j
  let avail : Finset ↥B := Finset.univ \ F
  have good : f.support ⊆ avail := by
    intro t hit
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun no => missing ⟨t,hit,(Finset.mem_filter.mp no).2⟩⟩
  have room : q ≤ avail.card := by
    dsimp only [avail]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, Fintype.card_coe]
    omega
  obtain ⟨Z,has,within,sizeZ⟩ := Finset.exists_subsuperset_card_eq good cap room
  let allow (t : ↥B) := decide (t ∈ Z)
  have selected : selectedCoordinates allow = Z := by
    ext t
    simp [selectedCoordinates, allow]
  have legal := balanced_zeroCosts_of_allowed_card half ((congrArg Finset.card selected).trans sizeZ)
  have branchZero : f.eval (zeroCosts allow) = 0 :=
    (f.eval_zeroCosts_eq_zero_iff allow).mpr ⟨bias,fun t hit => decide_eq_true (has hit)⟩
  have evalZero : C.eval (zeroCosts allow) C.output = 0 := by
    apply le_antisymm ((C.eval_le_branchForm b (zeroCosts allow) C.output).trans_eq branchZero)
    exact C.eval_nonneg _ (fun t => by cases h : allow t <;> simp [zeroCosts,h]) _
  obtain ⟨flags,fit,permitted⟩ := (zeroTest allow legal).mp evalZero
  obtain ⟨t,⟨label,picked⟩,_⟩ := (perfect_iff_unique B flags).mp fit i j occurs
  have available : t ∈ avail := within (of_decide_eq_true (permitted t picked))
  exact (Finset.mem_sdiff.mp available).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,label⟩)

/-- If all zero-bias branches have cover-size support, the usual zero test
is correct on the entire Boolean cube. -/
theorem binary_zero_of_balanced_support_cap {B : Finset Triple} {q s : ℕ}
    (C : MinPlus.Circuit ↥B s) (big : 3 ≤ q) (half : B.card = 2*q)
    (shores : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (zeroTest : ∀ allow, BalancedBinaryCost B (zeroCosts allow) →
      (C.eval (zeroCosts allow) C.output = 0 ↔ CoverInAllowed B allow))
    (cap : ∀ b : Branch C, (C.branchForm b C.output).bias = 0 →
      (C.branchForm b C.output).support.card ≤ q) : DetectsBinaryZero B (fun x => C.eval x C.output) := by
  classical
  intro allow
  constructor
  · intro zero
    obtain ⟨b,he⟩ := C.exists_attaining_branch (zeroCosts allow)
    let f := C.branchForm b C.output
    obtain ⟨bias,accepts⟩ := (f.eval_zeroCosts_eq_zero_iff allow).mp ((he C.output).trans zero)
    exact ⟨fun t => decide (t ∈ f.support),
      satisfies_of_balanced_zero_branch_support C big half shores degree zeroTest b bias (cap b bias),
      fun t yes => accepts t (of_decide_eq_true yes)⟩
  · rintro ⟨b,fit,accepts⟩
    have size : (selectedCoordinates b).card = q := (card_selected_eq_of_perfect B b fit).trans (shores 0)
    have balanced := balanced_zeroCosts_of_allowed_card half size
    have zero := (zeroTest b balanced).mpr ⟨b,fit,fun _ h => h⟩
    have mono := C.eval_mono (x := zeroCosts allow) (y := zeroCosts b) (fun t => by
      cases bit : b t
      · cases had : allow t <;> simp [zeroCosts, bit, had]
      · simp [zeroCosts, bit, accepts t bit]) C.output
    exact (mono.trans_eq zero).antisymm (C.eval_nonneg _ (fun t => by cases h : allow t <;> simp [zeroCosts,h]) _)

end PEqualNP.ResolutionCover.RationalSimulation
