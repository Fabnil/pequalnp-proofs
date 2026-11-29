import ScaledMaxPlusTernaryMatching

/-!
# Additive approximation on ternary perfect 3DM costs

For a flow attaining the circuit value on a perfect matching mask, the bounds
on every submask control the aggregate slope deficit. The slope is within
8 times the error of the indicator in l1 distance. Keep affine forms whose
value at all ones reaches the lowered target, project to correlation
coordinates, and take an l1 expansion. The resulting linear relaxation has
2a+2n²+2 inequalities, contains the correlation polytope, and violates none of
the correlation inequalities by more than 10 times the additive error.

The circuit lower bound takes the shifted correlation formulation bound as
a hypothesis. For a fixed error this is supplied by Theorem 6 of Braun,
Fiorini, Pokutta and Steurer, Approximation Limits of Linear Programs.
-/
namespace PEqualNP.ResolutionCover.Polytope

open scoped BigOperators

variable {V : Type} [Fintype V]

/-- The sum of absolute coordinate differences. -/
noncomputable def l1Distance (x y : V → ℝ) : ℝ := ∑ i : V, |x i - y i|

theorem l1Distance_comm (x y : V → ℝ) : l1Distance x y = l1Distance y x := by
  unfold l1Distance
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.Polytope

open scoped BigOperators

variable {V : Type} [Fintype V]

/-- Only coordinates below one contribute a deficit on the selected part of the mask.
Its submask inequality bounds that entire deficit at once. -/
theorem l1Distance_le_of_submask_bounds (p : V → ℝ) (b : V → Bool) (ε : ℝ)
    (nonneg : ∀ i, 0 ≤ p i)
    (total : (∑ i, p i) ≤ ((selectedCoordinates b).card : ℝ) + 4 * ε)
    (submask : ∀ R : Finset V, R ⊆ selectedCoordinates b →
      (R.card : ℝ) - 2 * ε ≤ ∑ i ∈ R, p i) : l1Distance p (point b) ≤ 8 * ε := by
  classical
  let R : Finset V := (selectedCoordinates b).filter fun i => p i < 1
  have sub : R ⊆ selectedCoordinates b := Finset.filter_subset _ _
  have mem (i : V) : i ∈ R ↔ b i = true ∧ p i < 1 := by
    simp [R, selectedCoordinates]
  have deficit : (∑ i ∈ R, (1 - p i)) ≤ 2 * ε := by
    have lower := submask R sub
    have same : (∑ i ∈ R, (1 - p i)) = (R.card : ℝ) - ∑ i ∈ R, p i := by
      simp [Finset.sum_sub_distrib]
    linarith
  have coordinate (i : V) : |p i - point b i| =
      p i - point b i + 2 * (if i ∈ R then 1 - p i else 0) := by
    by_cases selected : b i = true
    · have one : point b i = 1 := by simp [point, selected]
      by_cases below : p i < 1
      · have inside : i ∈ R := (mem i).mpr ⟨selected, below⟩
        rw [one, abs_of_nonpos (sub_nonpos.mpr below.le), ite_eq_left inside]
        ring
      · have outside : i ∉ R := fun h => below ((mem i).mp h).2
        simp [one, outside, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt below))]
    · have outside : i ∉ R := fun h => selected ((mem i).mp h).1
      simp [point, selected, outside, abs_of_nonneg (nonneg i)]
  have mass : (∑ i, point b i) = ((selectedCoordinates b).card : ℝ) := by
    calc
      _ = ∑ i ∈ selectedCoordinates b, (1 : ℝ) := by
        rw [selectedCoordinates, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => rfl
      _ = _ := by simp
  have indicator_sum : (∑ i, if i ∈ R then 1 - p i else 0) = ∑ i ∈ R, (1 - p i) := by
    have filter : Finset.univ.filter (fun i => i ∈ R) = R := by ext i; simp
    rw [← Finset.sum_filter, filter]
  have distance : l1Distance p (point b) = (∑ i, p i) -
      ((selectedCoordinates b).card : ℝ) + 2 * (∑ i ∈ R, (1 - p i)) := by
    unfold l1Distance
    simp_rw [coordinate]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mass, indicator_sum]
  linarith

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open scoped BigOperators

theorem l1Distance_readCoordinates_le {U V : Type} [Fintype U] [Fintype V]
    (tap : U ↪ V) (x y : V → ℝ) :
    l1Distance (readCoordinates tap x) (readCoordinates tap y) ≤ l1Distance x y := by
  calc
    _ = ∑ i ∈ (Finset.univ : Finset U).map tap, |x i - y i| :=
      (Finset.sum_map Finset.univ tap (fun i => |x i - y i|)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _

theorem slack_l1_lipschitz {n : Nat} (a : Fin n → Bool) (x y : Pair n → ℝ) :
    |slack a x - slack a y| ≤ l1Distance x y := by
  let tap := Function.Embedding.refl (Pair n)
  let w := ternaryWeight tap a
  have slack_eq (z : Pair n → ℝ) :
      slack a z = weightedScore (fun _ => 1) z + 1 - weightedScore w z := by
    have score := weightedScore_ternaryWeight tap a z
    change weightedScore w z = weightedScore (fun _ => 1) z + 1 - slack a z at score
    linarith
  have difference : slack a x - slack a y = ∑ i, (1 - w i) * (x i - y i) := by
    rw [slack_eq x, slack_eq y]
    simp only [weightedScore, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [difference]
  calc
    _ ≤ ∑ i, |(1 - w i) * (x i - y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ l1Distance x y := by
      refine Finset.sum_le_sum fun i _ => ?_
      have values : w i = 0 ∨ w i = 1 ∨ w i = 2 := ternaryWeight_values tap a i
      have coefficient : |1 - w i| ≤ 1 := by
        rcases values with h | h | h <;> norm_num [h]
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) coefficient

theorem weightedScore_submask {V : Type} [Fintype V] [DecidableEq V]
    (R : Finset V) (x : V → ℝ) :
    weightedScore (point (fun i => decide (i ∈ R))) x = ∑ i ∈ R, x i := by
  simp only [weightedScore, point, decide_eq_true_eq, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_univ_mem]

theorem weightedScore_submask_le {V : Type} [Fintype V] [DecidableEq V]
    (R : Finset V) (b : V → Bool) :
    weightedScore (point (fun i => decide (i ∈ R))) (point b) ≤ (R.card : ℝ) := by
  rw [weightedScore_submask]
  calc
    _ ≤ ∑ i ∈ R, (1 : ℝ) := Finset.sum_le_sum fun i _ => by cases h : b i <;> simp [point, h]
    _ = _ := by simp

theorem weightedScore_submask_eq {V : Type} [Fintype V] [DecidableEq V]
    (R : Finset V) (b : V → Bool) (sub : R ⊆ selectedCoordinates b) :
    weightedScore (point (fun i => decide (i ∈ R))) (point b) = (R.card : ℝ) := by
  rw [weightedScore_submask]
  calc
    _ = ∑ i ∈ R, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have chosen : b i = true := by simpa [selectedCoordinates] using sub hi
      simp [point, chosen]
    _ = _ := by simp

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.Polytope

open scoped BigOperators

variable {V : Type}

/-- The points within the given distance of a point of `P`. -/
noncomputable def l1Expansion [Fintype V] (P : Set (V → ℝ)) (d : ℝ) : Set (V → ℝ) :=
  {x | ∃ y ∈ P, l1Distance x y ≤ d}

-- Reindex a finite family of variables and inequalities by `Fin`.
private noncomputable def reindexExpandedFormulation
    {I W : Type} [Fintype I] [Fintype W] {m : ℕ} {P : Set (V → ℝ)}
    (ineq : I → (W → ℝ) →ᵃ[ℝ] ℝ) (eqs : Fin m → (W → ℝ) →ᵃ[ℝ] ℝ)
    (project : (W → ℝ) →ᵃ[ℝ] (V → ℝ))
    (same : project '' {z | (∀ i, ineq i z ≤ 0) ∧ ∀ j, eqs j z = 0} = P) :
    LinearFormulation P (Fintype.card I) := by
  let wires := Fintype.equivFin W
  let inequalities := Fintype.equivFin I
  let read := (readCoordinates wires).toAffineMap
  let le := fun i => (ineq (inequalities.symm i)).comp read
  let eq := fun j => (eqs j).comp read
  have constraints (x : Fin (Fintype.card W) → ℝ) :
      (∀ i, le i x ≤ 0) ∧ (∀ j, eq j x = 0) ↔
        (∀ i, ineq i (read x) ≤ 0) ∧ ∀ j, eqs j (read x) = 0 := by
    constructor
    · rintro ⟨le', eq'⟩
      exact ⟨fun i => by simpa [le] using le' (inequalities i), eq'⟩
    · rintro ⟨le', eq'⟩
      exact ⟨fun i => le' (inequalities.symm i), eq'⟩
  refine { dimension := Fintype.card W, equations := m,
           le := le, eq := eq, projection := project.comp read, projects := ?_ }
  rw [← same]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨read x, (constraints x).mp hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    let x : Fin (Fintype.card W) → ℝ := fun w => z (wires.symm w)
    have decoded : read x = z := by
      funext w
      change z (wires.symm (wires w)) = z w
      rw [Equiv.symm_apply_apply]
    refine ⟨x, (constraints x).mpr (by simpa only [decoded, Set.mem_ofPred_eq] using hz), ?_⟩
    change project (read x) = project z
    rw [decoded]

/-- Bound absolute errors by auxiliary coordinates and charge one inequality for their sum. -/
noncomputable def LinearFormulation.l1Expansion [Fintype V] {P : Set (V → ℝ)} {r : ℕ}
    (E : LinearFormulation P r) (d : ℝ) :
    LinearFormulation (Polytope.l1Expansion P d) (r+2*Fintype.card V+1) := by
  classical
  let W := Fin E.dimension ⊕ (V ⊕ V)
  let I := Fin r ⊕ ((V × Fin 2) ⊕ Unit)
  let old : (W → ℝ) →ₗ[ℝ] (Fin E.dimension → ℝ) := readCoordinates Sum.inl
  let err (i : V) : (W → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Sum.inr (Sum.inl i))
  let lim (i : V) : (W → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Sum.inr (Sum.inr i))
  let ineq : I → (W → ℝ) →ᵃ[ℝ] ℝ
    | .inl i => (E.le i).comp old.toAffineMap
    | .inr (.inl (i, b)) => (if b = 0 then -err i - lim i else err i - lim i).toAffineMap
    | .inr (.inr _) => (∑ i : V, lim i).toAffineMap - AffineMap.const ℝ (W → ℝ) d
  let eqs (j : Fin E.equations) : (W → ℝ) →ᵃ[ℝ] ℝ := (E.eq j).comp old.toAffineMap
  let error : (W → ℝ) →ₗ[ℝ] (V → ℝ) := readCoordinates (fun i => Sum.inr (Sum.inl i))
  let project := E.projection.comp old.toAffineMap + error.toAffineMap
  have projected (z : W → ℝ) (i : V) :
      project z i = E.projection (old z) i + z (Sum.inr (Sum.inl i)) := rfl
  have exactImage :
      project '' {z | (∀ i, ineq i z ≤ 0) ∧ ∀ j, eqs j z = 0} = Polytope.l1Expansion P d := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hEq⟩, rfl⟩
      have hy : E.projection (old z) ∈ P := by
        have h : E.projection (old z) ∈ E.projection ''
            {y | (∀ i, E.le i y ≤ 0) ∧ ∀ j, E.eq j y = 0} :=
          ⟨old z, ⟨fun i => hz (.inl i), hEq⟩, rfl⟩
        simpa only [E.projects] using h
      refine ⟨E.projection (old z), hy, ?_⟩
      have charge : (∑ i : V, z (Sum.inr (Sum.inr i))) ≤ d := by
        simpa [ineq, lim, sub_nonpos] using hz (.inr (.inr ()))
      unfold l1Distance
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) charge
      rw [projected, add_sub_cancel_left]
      have hneg : -z (Sum.inr (Sum.inl i)) ≤ z (Sum.inr (Sum.inr i)) := by
        simpa [ineq, err, lim, sub_nonpos] using hz (.inr (.inl (i, 0)))
      have hpos : z (Sum.inr (Sum.inl i)) ≤ z (Sum.inr (Sum.inr i)) := by
        simpa [ineq, err, lim, sub_nonpos] using hz (.inr (.inl (i, 1)))
      exact abs_le.mpr ⟨by linarith only [hneg], hpos⟩
    · rintro ⟨y, hy, hdist⟩
      have h : y ∈ E.projection '' {z | (∀ i, E.le i z ≤ 0) ∧ ∀ j, E.eq j z = 0} := by
        simpa only [E.projects] using hy
      obtain ⟨u, hu, hProject⟩ := h
      let z : W → ℝ
        | .inl i => u i
        | .inr (.inl i) => x i - y i
        | .inr (.inr i) => |x i - y i|
      have hOld : old z = u := rfl
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · rintro (i | (⟨i, b⟩ | _))
        · change E.le i (old z) ≤ 0
          rw [hOld]
          exact hu.1 i
        · fin_cases b
          · simpa [ineq, err, lim, z, sub_nonpos] using neg_le_abs (x i - y i)
          · simpa [ineq, err, lim, z, sub_nonpos] using le_abs_self (x i - y i)
        · simpa [ineq, lim, z, sub_nonpos, l1Distance] using hdist
      · intro j
        change E.eq j (old z) = 0
        rw [hOld]
        exact hu.2 j
      · funext i
        rw [projected, hOld, hProject]
        change y i + (x i - y i) = x i
        ring
  have count : Fintype.card I = r+2*Fintype.card V+1 := by
    simp [I, Fintype.card_sum, Fintype.card_prod, Nat.mul_comm, Nat.add_assoc]
  rw [← count]
  exact reindexExpandedFormulation ineq eqs project exactImage

/-- Add one inequality to the projection and pull it back to the lifted variables. -/
noncomputable def LinearFormulation.restrictLE {P : Set (V → ℝ)} {r : ℕ}
    (E : LinearFormulation P r) (f : (V → ℝ) →ᵃ[ℝ] ℝ) :
    LinearFormulation (P ∩ {x | f x ≤ 0}) (r+1) := by
  let le : Fin (r+1) → (Fin E.dimension → ℝ) →ᵃ[ℝ] ℝ :=
    Fin.cases (f.comp E.projection) E.le
  refine { dimension := E.dimension, equations := E.equations,
           le := le, eq := E.eq, projection := E.projection, projects := ?_ }
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hEq⟩, rfl⟩
    have h : E.projection z ∈ E.projection '' {z | (∀ i, E.le i z ≤ 0) ∧ ∀ j, E.eq j z = 0} :=
      ⟨z, ⟨fun i => hz i.succ, hEq⟩, rfl⟩
    exact ⟨by simpa only [E.projects] using h, hz 0⟩
  · rintro ⟨hy, hBound⟩
    have h : y ∈ E.projection '' {z | (∀ i, E.le i z ≤ 0) ∧ ∀ j, E.eq j z = 0} := by
      simpa only [E.projects] using hy
    obtain ⟨z, ⟨hz, hEq⟩, rfl⟩ := h
    refine ⟨z, ⟨?_, hEq⟩, rfl⟩
    intro i
    exact Fin.cases (motive := fun j => le j z ≤ 0) hBound hz i

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)
open Polytope (weightedScore selectedCoordinates point matchingPolytope l1Distance)
open scoped BigOperators

variable {V : Type} {s : ℕ}

/-- The output differs from the best perfect matching by at most the common
additive error at every ternary input. The upper bound has an attained witness. -/
def ApproximatesTernaryOptimization (B : Finset Triple) (C : Circuit ↥B s) (ε : ℝ) : Prop :=
  ∀ w, IsTernary w →
    (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ eval C w C.output + ε) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ eval C w C.output ≤ weightedScore w (point b) + ε

theorem ApproximatesTernaryOptimization.upper {B : Finset Triple} {C : Circuit ↥B s} {ε : ℝ}
    (approx : ApproximatesTernaryOptimization B C ε) (w : ↥B → ℝ) (hw : IsTernary w)
    (cap : ℝ) (upper : ∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ cap) :
    eval C w C.output ≤ cap + ε := by
  obtain ⟨b, hb, bound⟩ := (approx w hw).2
  exact bound.trans (add_le_add (upper b hb) le_rfl)

private theorem point_isTernary (b : V → Bool) : IsTernary (point b) := by
  intro i
  cases h : b i <;> simp [point, h]

private theorem twice_point_isTernary (b : V → Bool) : IsTernary ((2 : ℝ) • point b) := by
  intro i
  cases h : b i <;> norm_num [point, h]

private theorem point_selected [Fintype V] [DecidableEq V] (b : V → Bool) :
    point (fun i => decide (i ∈ selectedCoordinates b)) = point b := by
  funext i
  cases h : b i <;> simp [point, selectedCoordinates, h]

private theorem point_matches (B : Finset Triple) (b : ↥B → Bool)
    (hb : Satisfies b (perfectCNF B)) : point b ∈ matchingPolytope B :=
  subset_convexHull ℝ _ ⟨b, hb, rfl⟩

/-- A flow that attains the circuit value on a matching mask has a slope
within 8ε of the matching indicator. Its affine value at all ones is high. -/
theorem approximate_flow_near_matching (B : Finset Triple) (k : ℕ)
    (bank : (B.image (fun t => t 0)).card = k) (C : Circuit ↥B s) (ε : ℝ)
    (approx : ApproximatesTernaryOptimization B C ε) (b : ↥B → Bool)
    (hb : Satisfies b (perfectCNF B)) :
    ∃ z : Flow s, Feasible C C.output z ∧
      (k : ℝ)-ε ≤ affineEval (fun _ => 1) (flowPoint C z) ∧
      l1Distance (fun i => flowPoint C z (some i)) (point b) ≤ 8*ε := by
  classical
  have card : (selectedCoordinates b).card = k :=
    (card_selected_eq_of_perfect B b hb).trans bank
  have selfScore : weightedScore (point b) (point b) = (k : ℝ) := by
    rw [← point_selected b]
    have hits : (selectedCoordinates b) ⊆ selectedCoordinates b := Finset.Subset.rfl
    simpa only [point_selected b, card] using
      Polytope.weightedScore_submask_eq (selectedCoordinates b) b hits
  obtain ⟨z, feasible, attains⟩ := flow_attains C C.output (point b)
  let p := flowPoint C z
  let q : ↥B → ℝ := fun i => p (some i)
  have nonnegative (i : ↥B) : 0 ≤ q i := flow_slopes_nonneg C C.output z feasible i
  have low : (k : ℝ)-ε ≤ p none + weightedScore (point b) q := by
    have witness := (approx (point b) (point_isTernary b)).1 b hb
    rw [selfScore, ← attains] at witness
    change (k : ℝ) ≤ p none + weightedScore (point b) q + ε at witness
    linarith
  have zeroUpper : eval C (fun _ => 0) C.output ≤ 0 + ε := by
    apply approx.upper _ (fun _ => Or.inl rfl)
    intro d _
    simp [weightedScore]
  have offsetUpper : p none ≤ ε := by
    have value := (flow_sound C C.output z feasible (fun _ => 0)).trans zeroUpper
    simpa [affineEval, weightedScore, p] using value
  have twiceUpper : eval C ((2 : ℝ) • point b) C.output ≤ (2 : ℝ)*k + ε := by
    apply approx.upper _ (twice_point_isTernary b)
    intro d _
    rw [weightedScore_scale, ← point_selected b]
    have cap := Polytope.weightedScore_submask_le (selectedCoordinates b) d
    rw [card] at cap
    exact mul_le_mul_of_nonneg_left cap (by norm_num)
  have twice : p none + 2*weightedScore (point b) q ≤ 2*(k : ℝ)+ε := by
    have value := (flow_sound C C.output z feasible ((2 : ℝ) • point b)).trans twiceUpper
    simpa only [affineEval, weightedScore_scale, p, q] using value
  have offsetLower : -3*ε ≤ p none := by linarith
  have onesUpper : eval C (fun _ => 1) C.output ≤ (k : ℝ)+ε := by
    apply approx.upper _ (fun _ => Or.inr (Or.inl rfl))
    intro d hd
    rw [Polytope.matching_total B _ (point_matches B d hd), bank]
  have total : (∑ i, q i) ≤ ((selectedCoordinates b).card : ℝ)+4*ε := by
    have value := (flow_sound C C.output z feasible (fun _ => 1)).trans onesUpper
    change p none + weightedScore (fun _ => 1) q ≤ (k : ℝ) + ε at value
    simp only [weightedScore, one_mul] at value
    rw [card]
    linarith
  have subsets (R : Finset ↥B) (inside : R ⊆ selectedCoordinates b) :
      (R.card : ℝ)-2*ε ≤ ∑ i ∈ R, q i := by
    let keep := selectedCoordinates b \ R
    let w := point (fun i => decide (i ∈ keep))
    have upper := approx.upper w (point_isTernary _) (keep.card : ℝ)
      (fun d _ => Polytope.weightedScore_submask_le keep d)
    have value := (flow_sound C C.output z feasible w).trans upper
    change p none + weightedScore w q ≤ (keep.card : ℝ) + ε at value
    rw [show w = point (fun i => decide (i ∈ keep)) from rfl, Polytope.weightedScore_submask] at value
    have partition : (∑ i ∈ keep, q i) + (∑ i ∈ R, q i) = ∑ i ∈ selectedCoordinates b, q i :=
      Finset.sum_sdiff inside
    have sizes : (keep.card : ℝ) + (R.card : ℝ) = (k : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card inside).trans card
    rw [weightedScore_mask, Polytope.maskedScore] at low
    linarith
  refine ⟨z, feasible, ?_, Polytope.l1Distance_le_of_submask_bounds q b ε nonnegative total subsets⟩
  have subsetMass : (∑ i ∈ selectedCoordinates b, q i) ≤ ∑ i, q i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => nonnegative i)
  change (k : ℝ)-ε ≤ p none + weightedScore (fun _ => 1) q
  simp only [weightedScore, one_mul]
  rw [weightedScore_mask, Polytope.maskedScore] at low
  linarith

end PEqualNP.ResolutionCover.ScaledMaxPlus

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open Polytope (LinearFormulation l1Expansion l1Distance readCoordinates
  correlationPolytope matchingPolytope weightedScore ternaryWeight slack point satPoints)
open scoped BigOperators

variable {V : Type} {n s : ℕ}

private noncomputable def onesLinear [Fintype V] : (Option V → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj none + ∑ i : V, LinearMap.proj (some i)

private theorem onesLinear_eq [Fintype V] (x : Option V → ℝ) :
    onesLinear x = affineEval (fun _ => 1) x := by
  simp [onesLinear, affineEval, weightedScore, LinearMap.sum_apply]

/-- Keep the feasible affine forms whose value at all ones reaches the target. -/
noncomputable def highAffineForms [Fintype V] (C : Circuit V s) (k ε : ℝ) : Set (Option V → ℝ) :=
  flowPolytope C C.output ∩ {p | k-ε ≤ affineEval (fun _ => 1) p}

theorem highAffineForms_formulation [Fintype V] (C : Circuit V s) (k ε : ℝ) :
    Nonempty (LinearFormulation (highAffineForms C k ε) (2*C.maximumGates.card+1)) := by
  obtain ⟨E⟩ := affine_flow_formulation C C.output
  let f : (Option V → ℝ) →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ _ (k-ε) - onesLinear.toAffineMap
  have same : {p | f p ≤ 0} = {p | k-ε ≤ affineEval (fun _ => 1) p} := by
    ext p
    change (k-ε - onesLinear p ≤ 0) ↔ k-ε ≤ affineEval (fun _ => 1) p
    rw [onesLinear_eq, sub_nonpos]
  have cut := E.restrictLE f
  rw [same] at cut
  exact ⟨cut⟩

/-- A ternary additive approximation yields a formulation between the
correlation polytope and its shifted correlation halfspaces. The two-sided
coordinate error is absorbed using only 2n²+1 expansion inequalities. -/
theorem approximate_correlation_formulation (B : Finset Triple) (k : ℕ)
    (tap : Pair n ↪ ↥B) (bank : (B.image (fun t => t 0)).card = k)
    (reads : readCoordinates tap '' matchingPolytope B = correlationPolytope n)
    (C : Circuit ↥B s) (ε : ℝ) (approx : ApproximatesTernaryOptimization B C ε) :
    ∃ K : Set (Pair n → ℝ),
      Nonempty (LinearFormulation K (2*C.maximumGates.card+2*(n*n)+2)) ∧
      correlationPolytope n ⊆ K ∧ ∀ a x, x ∈ K → -10*ε ≤ slack a x := by
  let proj := readCoordinates (fun i => some (tap i))
  let R := proj '' highAffineForms C (k : ℝ) ε
  let K := l1Expansion R (8*ε)
  obtain ⟨G⟩ := highAffineForms_formulation C (k : ℝ) ε
  let F : LinearFormulation R (2*C.maximumGates.card+1) := G.project proj.toAffineMap rfl
  have Fexp := F.l1Expansion (8*ε)
  have count : (2*C.maximumGates.card+1)+2*Fintype.card (Pair n)+1 =
      2*C.maximumGates.card+2*(n*n)+2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have expanded : LinearFormulation K (2*C.maximumGates.card+2*(n*n)+2) := count ▸ Fexp
  refine ⟨K, ⟨expanded⟩, ?_, ?_⟩
  · have generators : satPoints (perfectCNF B) ⊆ (readCoordinates tap) ⁻¹' K := by
      rintro _ ⟨b, valid, rfl⟩
      obtain ⟨z, feasible, high, near⟩ := approximate_flow_near_matching B k bank C ε approx b valid
      have inR : proj (flowPoint C z) ∈ R :=
        ⟨_, ⟨⟨z, feasible, rfl⟩, high⟩, rfl⟩
      refine ⟨proj (flowPoint C z), inR, ?_⟩
      change l1Distance (readCoordinates tap (point b))
        (readCoordinates tap (fun i => flowPoint C z (some i))) ≤ 8*ε
      rw [Polytope.l1Distance_comm]
      exact (Polytope.l1Distance_readCoordinates_le tap _ _).trans near
    have covered : matchingPolytope B ⊆ (readCoordinates tap) ⁻¹' K :=
      convexHull_min generators (expanded.convex.linear_preimage (readCoordinates tap))
    rw [← reads]
    rintro _ ⟨x, hx, rfl⟩
    exact covered hx
  · intro a x hx
    obtain ⟨y, hy, near⟩ := hx
    have lipschitz := (Polytope.slack_l1_lipschitz a x y).trans near
    obtain ⟨p, ⟨⟨z, feasible, rfl⟩, high⟩, rfl⟩ := hy
    have cap : eval C (ternaryWeight tap a) C.output ≤ (k : ℝ)+1+ε := by
      apply approx.upper _ (Polytope.ternaryWeight_values tap a)
      intro b valid
      have matchPoint : point b ∈ matchingPolytope B :=
        subset_convexHull ℝ _ ⟨b, valid, rfl⟩
      apply Polytope.ternaryUpper_matching B tap k reads a _ matchPoint
      rw [Polytope.matching_total B _ matchPoint, bank]
    have bound := (flow_sound C C.output z feasible (ternaryWeight tap a)).trans cap
    rw [affineEval, Polytope.weightedScore_ternaryWeight] at bound
    change (k : ℝ)-ε ≤ affineEval (fun _ => 1) (flowPoint C z) at high
    rw [affineEval] at high
    have slackY : -2*ε ≤ slack a (proj (flowPoint C z)) := by
      change -2*ε ≤ slack a (readCoordinates tap (fun i => flowPoint C z (some i)))
      linarith
    linarith [(abs_le.mp lipschitz).1]

/-- A lower bound for the pair COR(n) and the halfspaces shifted by delta.
The published Braun–Fiorini–Pokutta–Steurer bound is a hypothesis of the transfer. -/
def CorrelationRelaxationBound (n : ℕ) (delta L : ℝ) : Prop :=
  ∀ (r : ℕ) (K : Set (Pair n → ℝ)), LinearFormulation K r → correlationPolytope n ⊆ K →
    (∀ a x, x ∈ K → -delta ≤ slack a x) → L ≤ (r : ℝ)

/-- Transfer any lower bound for the shifted correlation relaxation to
ternary approximation by scaled max-plus with signed real constants. -/
theorem approximate_matching_maximum_lower_bound (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h)
    (ε L : ℝ) (hard : CorrelationRelaxationBound n (10*ε) L) :
    ∃ (B : Finset Triple) (k : ℕ),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), ApproximatesTernaryOptimization B C ε →
        L ≤ ((2*C.maximumGates.card+2*(n*n)+2 : ℕ) : ℝ) := by
  obtain ⟨B, k, tap, lower, upper, girth, kpos, parts, degree, injective, reads⟩ :=
    Polytope.correlation_polytope_projection n h nPos hTwo
  let t : Pair n ↪ ↥B := ⟨tap, injective⟩
  refine ⟨B, k, lower, upper, girth, kpos, parts, degree, matching_sat_of_projection B tap reads, ?_⟩
  intro s C approx
  obtain ⟨K, ⟨E⟩, contains, shifted⟩ :=
    approximate_correlation_formulation B k t (parts 0) reads C ε approx
  exact hard _ K E contains (fun a x hx => by linarith [shifted a x hx])

/-- The same approximation bound on the family with logarithmic incidence girth. -/
theorem approximate_matching_growing_girth (h : ℕ) (hTwo : 2 ≤ h) (ε L : ℝ)
    (hard : CorrelationRelaxationBound (2^h) (10*ε) L) :
    ∃ (B : Finset Triple) (k : ℕ),
      (2^h)^2 ≤ B.card ∧ B.card ≤ 3234*(2^h)^3 ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), ApproximatesTernaryOptimization B C ε →
        L ≤ ((2*C.maximumGates.card+2*((2^h)*(2^h))+2 : ℕ) : ℝ) := by
  let n : ℕ := 2^h
  have npos : 0 < n := by dsimp [n]; positivity
  obtain ⟨B, k, lower, upper, girth, kpos, parts, degree, sat, lowerBound⟩ :=
    approximate_matching_maximum_lower_bound n h npos hTwo ε L hard
  have bound : 294*n*(n+10*n*n) ≤ 3234*n^3 := by
    have le : n ≤ n*n := by nlinarith [Nat.succ_le_of_lt npos]
    calc
      _ ≤ 294*n*(n*n+10*n*n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
      _ = _ := by ring
  exact ⟨B, k, (show n^2 ≤ n+n*n by simp [pow_two]).trans lower,
    upper.trans bound, girth, kpos, parts, degree, sat, lowerBound⟩

end PEqualNP.ResolutionCover.ScaledMaxPlus
