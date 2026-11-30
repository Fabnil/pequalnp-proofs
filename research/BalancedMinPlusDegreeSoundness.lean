import MinPlusDegreeProbe

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple incident perfectCNF perfect_iff_unique satisfies_of_hit_fibers_of_card_le)
open Polytope (point selectedCoordinates weightedScore)
open MinPlus (AffineForm Branch zeroCosts)
open scoped BigOperators

theorem weightedScore_zeroCosts_eq_card_sdiff {B : Finset Triple} (allow flags : ↥B → Bool) :
    weightedScore (zeroCosts allow) (point flags) =
      (((selectedCoordinates flags \ selectedCoordinates allow).card : ℕ) : ℝ) := by
  classical
  let charged := selectedCoordinates flags \ selectedCoordinates allow
  have term (t : ↥B) : zeroCosts allow t * point flags t =
      if t ∈ charged then (1 : ℝ) else 0 := by
    cases allowed : allow t <;> cases picked : flags t <;>
      simp [charged, zeroCosts, point, selectedCoordinates, allowed, picked]
  have filter : (Finset.univ.filter (· ∈ charged)) = charged := by ext t; simp
  change (∑ t, zeroCosts allow t * point flags t) = (charged.card : ℝ)
  simp_rw [term]
  rw [← Finset.sum_filter, filter]
  simp

private theorem selectedCoordinates_decide_mem {B : Finset Triple} (S : Finset ↥B) :
    selectedCoordinates (fun t => decide (t ∈ S)) = S := by
  ext t
  simp [selectedCoordinates]

private theorem balanced_for_rows {B : Finset Triple} {q : ℕ} (half : B.card = 2*q)
    {S : Finset ↥B} (size : S.card = q) :
    BalancedBinaryCost B (zeroCosts (fun t => decide (t ∈ S))) := by
  apply balanced_zeroCosts_of_allowed_card half
  simpa only [selectedCoordinates_decide_mem] using size

private theorem cover_of_small_degree_branch {B : Finset Triple} {q s : ℕ}
    (C : MinPlus.Circuit ↥B s) (big : 3 ≤ q) (half : B.card = 2*q)
    (shores : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (lower : ∀ allow, BalancedBinaryCost B (zeroCosts allow) →
      ∃ flags, Satisfies flags (perfectCNF B) ∧
        weightedScore (zeroCosts allow) (point flags) ≤ C.eval (zeroCosts allow) C.output)
    (b : Branch C) (bias : (C.branchForm b C.output).bias = 0)
    (cap : (C.branchForm b C.output).support.card ≤ q) :
    Satisfies (fun t => decide (t ∈ (C.branchForm b C.output).support)) (perfectCNF B) := by
  classical
  let f := C.branchForm b C.output
  apply satisfies_of_hit_fibers_of_card_le f.support shores cap
  intro i j present
  by_contra missing
  let fiber := Finset.univ.filter (fun t : ↥B => t.val i = j)
  let embedding : ↥B ↪ Triple := Function.Embedding.subtype (· ∈ B)
  have fiberCard : fiber.card ≤ 3 := calc
    _ = (fiber.map embedding).card := (Finset.card_map _).symm
    _ ≤ (degreeFiber B i j).card := Finset.card_le_card (by
      intro t ht
      obtain ⟨u, mem, rfl⟩ := Finset.mem_map.mp ht
      exact mem_degreeFiber.mpr ⟨u.property, (Finset.mem_filter.mp mem).2⟩)
    _ ≤ 3 := degree i j
  let available := Finset.univ \ fiber
  have within : f.support ⊆ available := by
    intro t ht
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      missing ⟨t, ht, (Finset.mem_filter.mp h).2⟩⟩
  have room : q ≤ available.card := by
    dsimp only [available]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe]
    omega
  obtain ⟨Z, includes, excludes, size⟩ := Finset.exists_subsuperset_card_eq within cap room
  let allow (t : ↥B) : Bool := decide (t ∈ Z)
  have branchZero : f.eval (zeroCosts allow) = 0 :=
    (f.eval_zeroCosts_eq_zero_iff allow).mpr ⟨bias, fun t mem => decide_eq_true (includes mem)⟩
  obtain ⟨flags, fit, cost⟩ := lower allow (balanced_for_rows half size)
  have visits : (selectedCoordinates flags \ Z).card = 0 := by
    have nonpos := (cost.trans (C.eval_le_branchForm b (zeroCosts allow) C.output)).trans_eq branchZero
    rw [weightedScore_zeroCosts_eq_card_sdiff, selectedCoordinates_decide_mem] at nonpos
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast nonpos)
  have subset : selectedCoordinates flags ⊆ Z :=
    Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp visits)
  obtain ⟨t, ⟨label, picked⟩, _⟩ := (perfect_iff_unique B flags).mp fit i j present
  have member : t ∈ available := excludes (subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, picked⟩))
  exact (Finset.mem_sdiff.mp member).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, label⟩)

private theorem enough_unit_coefficients {V : Type} [Fintype V] (f : AffineForm V) {q E : ℕ}
    (small : E ≤ q) (cap : (∑ t, f.coeff t) ≤ q+E) :
    f.support.card-q ≤ (f.support.filter (fun t => f.coeff t = 1)).card := by
  classical
  have charge : f.support.card + (f.support.filter (fun t => ¬ (f.coeff t = 1))).card ≤
      ∑ t, f.coeff t := calc
    _ = ∑ t ∈ f.support, (1 + if ¬ (f.coeff t = 1) then 1 else 0) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    _ ≤ ∑ t ∈ f.support, f.coeff t := Finset.sum_le_sum fun t mem => by
      have pos := (f.mem_support t).mp mem
      by_cases eq : f.coeff t = 1
      · simp [eq]
      · simp [eq]
        omega
    _ = _ := f.total_eq_support_sum.symm
  have split := Finset.card_filter_add_card_filter_not (s := f.support) (fun t => f.coeff t = 1)
  omega

/-- One-sided numerical soundness on balanced inputs forces a low-degree
branch to come within its excess support size of a genuine cover. -/
theorem exists_cover_near_balanced_branch {B : Finset Triple} {q s E : ℕ}
    (C : MinPlus.Circuit ↥B s) (big : 3 ≤ q) (half : B.card = 2*q)
    (shores : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (small : E ≤ q)
    (lower : ∀ allow, BalancedBinaryCost B (zeroCosts allow) →
      ∃ flags, Satisfies flags (perfectCNF B) ∧
        weightedScore (zeroCosts allow) (point flags) ≤ C.eval (zeroCosts allow) C.output)
    (b : Branch C) (bias : (C.branchForm b C.output).bias = 0)
    (cap : (∑ t, (C.branchForm b C.output).coeff t) ≤ q+E) :
    ∃ flags, Satisfies flags (perfectCNF B) ∧
      (selectedCoordinates flags \ (C.branchForm b C.output).support).card ≤
        (C.branchForm b C.output).support.card-q := by
  classical
  let f := C.branchForm b C.output
  change ∃ flags, Satisfies flags (perfectCNF B) ∧ (selectedCoordinates flags \ f.support).card ≤ f.support.card-q
  by_cases earlier : f.support.card ≤ q
  · have fit := cover_of_small_degree_branch C big half shores degree lower b bias earlier
    refine ⟨(fun t => decide (t ∈ f.support)), fit, ?_⟩
    simp only [selectedCoordinates_decide_mem, Finset.sdiff_self, Finset.card_empty, Nat.zero_le]
  · have enough := enough_unit_coefficients f small cap
    obtain ⟨R, allowedR, sizeR⟩ := Finset.exists_subset_card_eq enough
    have inSupport : R ⊆ f.support := allowedR.trans (Finset.filter_subset _ _)
    let Z := f.support \ R
    have sizeZ : Z.card = q := by
      dsimp only [Z]
      rw [Finset.card_sdiff_of_subset inSupport, sizeR]
      omega
    let allow (t : ↥B) : Bool := decide (t ∈ Z)
    have atUnit (t : ↥B) (mem : t ∈ R) : f.coeff t = 1 := (Finset.mem_filter.mp (allowedR mem)).2
    have onlyR : (∑ t ∈ unitCostRows allow, f.coeff t) = ∑ t ∈ R, f.coeff t := by
      symm
      apply Finset.sum_subset
      · intro t mem
        have gone : t ∉ Z := fun h => (Finset.mem_sdiff.mp h).2 mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [allow, gone]⟩
      · intro t charged outside
        by_contra nonzero
        have hit : t ∈ f.support := (f.mem_support t).mpr (Nat.pos_of_ne_zero nonzero)
        have inZ : t ∈ Z := Finset.mem_sdiff.mpr ⟨hit, outside⟩
        simpa [allow, inZ] using (Finset.mem_filter.mp charged).2
    have charge : (∑ t ∈ R, f.coeff t) = R.card := calc
      _ = ∑ _t ∈ R, (1:ℕ) := Finset.sum_congr rfl (fun t mem => atUnit t mem)
      _ = _ := by simp
    have value : f.eval (zeroCosts allow) = (R.card : ℝ) := by
      rw [AffineForm.eval_zeroCosts, bias, zero_add, onlyR, charge]
    obtain ⟨flags, fit, cost⟩ := lower allow (balanced_for_rows half sizeZ)
    have upper := (cost.trans (C.eval_le_branchForm b (zeroCosts allow) C.output)).trans_eq value
    rw [weightedScore_zeroCosts_eq_card_sdiff, selectedCoordinates_decide_mem] at upper
    have misses : (selectedCoordinates flags \ Z).card ≤ R.card := by exact_mod_cast upper
    have subset : selectedCoordinates flags \ f.support ⊆ selectedCoordinates flags \ Z :=
      Finset.sdiff_subset_sdiff_right (u := selectedCoordinates flags) (Finset.sdiff_subset : Z ⊆ f.support)
    exact ⟨flags, fit, (Finset.card_le_card subset).trans (misses.trans_eq sizeR)⟩

theorem exists_cover_near_balanced_degree_branch {B : Finset Triple} {q s E : ℕ}
    (C : MinPlus.Circuit ↥B s) (big : 3 ≤ q) (half : B.card = 2*q)
    (shores : ∀ i : Fin 3, (B.image (fun t => t i)).card = q)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (small : E ≤ q)
    (lower : ∀ allow, BalancedBinaryCost B (zeroCosts allow) →
      ∃ flags, Satisfies flags (perfectCNF B) ∧
        weightedScore (zeroCosts allow) (point flags) ≤ C.eval (zeroCosts allow) C.output)
    (b : Branch C) (bias : (C.branchForm b C.output).bias = 0)
    (cap : (∑ t, (C.branchForm b C.output).coeff t) ≤ q+E) :
    ∃ flags, Satisfies flags (perfectCNF B) ∧
      (selectedCoordinates flags \ (C.branchForm b C.output).support).card ≤ E := by
  obtain ⟨flags, fit, near⟩ := exists_cover_near_balanced_branch C big half shores degree small lower b bias cap
  have size := (AffineForm.card_support_le_total (C.branchForm b C.output)).trans cap
  exact ⟨flags, fit, near.trans (by omega)⟩

end PEqualNP.ResolutionCover.RationalSimulation
