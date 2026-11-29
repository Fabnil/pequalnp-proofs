import PartiteColorRobustMatching
import Mathlib.Data.Nat.Sqrt

/-!
# Relative approximation on sparse perfect 3DM boards

Give the unmarked triples weight zero. A transversal uses exactly one
test for each part pair whose color lists intersect. Its projected
perfect-cover weight therefore equals the number of these pairs minus
its missing selected tests. The coloring deficit is compared against
this smaller positive optimum to obtain a relative error gap.

The circuit separator uses the same exact affine compression and one
output threshold. The final case verifies a relative tolerance of 1/200
when there are 2c parts, c colors and at most 64c intersecting part pairs.
It gives explicit size and logarithmic incidence girth bounds. The lower
bound for separating the list-coloring promises is supplied separately.
-/

namespace PEqualNP.ResolutionCover.BinaryWeights

open scoped BigOperators
open Polytope (point weightedScore)

variable {U V : Type}

/-- Assign each marked row its input weight and each unmarked row weight zero. -/
noncomputable def markedZeroProjection (mark : U ↪ V) (t : V) : ℝ ⊕ U :=
  Sum.map (fun _ => 0) id (markedOneProjection mark t)

@[simp] theorem markedZeroProjection_at_mark (mark : U ↪ V) (e : U) :
    markedZeroProjection mark (mark e) = .inr e := by
  simp [markedZeroProjection]

theorem markedZeroProjection_binary (mark : U ↪ V) (w : U → ℝ)
    (binary : ∀ e, w e = 0 ∨ w e = 1) (t : V) :
    (markedZeroProjection mark t).elim id w = 0 ∨ (markedZeroProjection mark t).elim id w = 1 := by
  unfold markedZeroProjection
  cases markedOneProjection mark t with
  | inl c => exact Or.inl rfl
  | inr e => exact binary e

theorem projected_zero_marked_score [Fintype U] [Fintype V] (mark : U ↪ V)
    (w : U → ℝ) (b : V → Bool) :
    weightedScore (fun t => (markedZeroProjection mark t).elim id w) (point b) =
      ∑ e, w e * point b (mark e) := by
  classical
  unfold weightedScore
  calc
    _ = ∑ t ∈ Finset.univ.map mark, (markedZeroProjection mark t).elim id w * point b t := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ outside
      have missed : ¬ ∃ e, mark e = t := by
        rintro ⟨e, eq⟩
        exact outside (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, eq⟩)
      simp [markedZeroProjection, markedOneProjection, missed]
    _ = _ := by simp only [Finset.sum_map, markedZeroProjection_at_mark, Sum.elim_inr]

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite.Collision

open scoped BigOperators
open PEqualNP.ResolutionCover.BinaryWeights (markedZeroProjection projected_zero_marked_score)
open PEqualNP.ResolutionCover.Polytope (point weightedScore)
open PEqualNP.ResolutionCover.MonotoneReal (binary)

variable {k c h : ℕ}

/-- Select the pair of chosen vertices in a pair of parts with intersecting lists. -/
def testFor (N : Fin k → Finset (Fin c)) (m : ℕ) (choose : Fin k → Fin m) :
    PartPair N ↪ Test N m :=
  ⟨fun p => (p, (choose p.val.1, choose p.val.2)), fun _ _ same => congrArg Prod.fst same⟩

theorem positive_iff_testFor (N : Fin k → Finset (Fin c)) (m : ℕ) (choose : Fin k → Fin m)
    (e : Test N m) : positive N m choose e = true ↔ e = testFor N m choose e.1 := by
  rw [positive_true_iff]
  constructor
  · intro selected
    exact Prod.ext rfl (Prod.ext selected.1 selected.2)
  · intro eq
    exact ⟨congrArg (fun t : Test N m => t.2.1) eq, congrArg (fun t : Test N m => t.2.2) eq⟩

theorem unique_positive_test (N : Fin k → Finset (Fin c)) (m : ℕ)
    (choose : Fin k → Fin m) (p : PartPair N) :
    ∃! e : Test N m, e.1 = p ∧ positive N m choose e = true := by
  refine ⟨testFor N m choose p, ⟨rfl, (positive_iff_testFor N m choose _).mpr rfl⟩, ?_⟩
  rintro e ⟨same, selected⟩
  exact ((positive_iff_testFor N m choose e).mp selected).trans (congrArg (testFor N m choose) same)

theorem card_positive_tests (N : Fin k → Finset (Fin c)) (m : ℕ) (choose : Fin k → Fin m) :
    (Finset.univ.filter (fun e => positive N m choose e = true)).card = collisionPairCount N := by
  have selected : Finset.univ.filter (fun e => positive N m choose e = true) =
      Finset.univ.map (testFor N m choose) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hit
      exact ⟨e.1, ((positive_iff_testFor N m choose e).mp hit).symm⟩
    · rintro ⟨p, rfl⟩
      exact (positive_iff_testFor N m choose _).mpr rfl
  rw [selected, Finset.card_map, Finset.card_univ]
  exact Fintype.card_subtype (fun p : Fin k × Fin k => p.1 < p.2 ∧ ¬ Disjoint (N p.1) (N p.2))

theorem zero_projected_partite_score (N : Fin k → Finset (Fin c)) (m : ℕ)
    (M : PartiteMarkedBoard (pairs N m) h) (x : Test N m → Bool)
    (b : ↥M.board → Bool) (choose : Fin k → Fin m)
    (reads : ∀ e, b (M.mark e) = fill (pairs N m) choose (signal e)) :
    weightedScore (fun t => (markedZeroProjection M.mark t).elim id (binary x)) (point b) =
      (collisionPairCount N : ℝ) - ((lostTests (pairs N m) x choose).card : ℝ) := by
  rw [projected_zero_marked_score]
  have count : (∑ e, if positive N m choose e then (1 : ℝ) else 0) = collisionPairCount N := by
    rw [← Finset.sum_filter]
    simp [card_positive_tests N m choose]
  have split : (∑ e, binary x e * point b (M.mark e)) +
      (∑ e, if fill (pairs N m) choose (signal e) then 1 - binary x e else 0) =
        ∑ e, if positive N m choose e then (1 : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    cases picked : fill (pairs N m) choose (signal e) <;> simp [point, reads e, positive, picked]
  rw [sum_lostTests, count] at split
  linarith

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)

/-- Relative error on the maximum perfect-cover weight for every binary weight vector. -/
def RelativeApproximates (B : Finset Triple) (F : (↥B → ℝ) → ℝ) (η : ℝ) : Prop :=
  ∀ w, (∀ t, w t = 0 ∨ w t = 1) →
    (∀ b, Satisfies b (perfectCNF B) → (1-η)*weightedScore w (point b) ≤ F w) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ (1+η)*weightedScore w (point b)

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open Polytope (point weightedScore)
open MonotoneReal (binary bitValue)
open BinaryWeights (RelativeApproximates markedZeroProjection markedZeroProjection_binary)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output specializeAffine_nonlinearGates)

variable {k c m h s : ℕ} {N : Fin k → Finset (Fin c)}

/-- The projected scores range up to the number of intersecting part pairs. -/
theorem relative_projected_color_caps (M : PartiteMarkedBoard (pairs N m) h)
    (F : (↥M.board → ℝ) → ℝ) (η : ℝ) (etaNonneg : 0 ≤ η) (cPos : 0 < c)
    (approx : RelativeApproximates M.board F η) (x : Test N m → Bool) :
    let value := F (fun t => (markedZeroProjection M.mark t).elim id (binary x))
    let I := (collisionPairCount N : ℝ)
    (Feasible (pairs N m) x → (1-η)*I ≤ value) ∧
    (ColorObstruction (pairs N m) c x → value ≤ (1+η)*(I-CliqueValue.colorDeficit k c)) := by
  let w : ↥M.board → ℝ := fun t => (markedZeroProjection M.mark t).elim id (binary x)
  have bits (e : Test N m) : binary x e = 0 ∨ binary x e = 1 := by
    change bitValue (x e) = 0 ∨ bitValue (x e) = 1
    cases x e <;> simp [bitValue]
  obtain ⟨lower, upper⟩ := approx w (markedZeroProjection_binary M.mark (binary x) bits)
  have coverScore (b : ↥M.board → Bool) (choice : Fin k → Fin m)
      (reads : ∀ e, b (M.mark e) = fill (pairs N m) choice (signal e)) :
      weightedScore w (point b) = (collisionPairCount N : ℝ) - (lostTests (pairs N m) x choice).card :=
    zero_projected_partite_score N m M x b choice reads
  constructor
  · intro yes
    obtain ⟨choice, zero⟩ := feasible_lostTests_zero (pairs N m) x yes
    obtain ⟨b, valid, reads⟩ := M.lifts choice
    have bound := lower b valid
    rw [coverScore b choice reads, zero, Nat.cast_zero, sub_zero] at bound
    exact bound
  · intro no
    obtain ⟨b, valid, bound⟩ := upper
    obtain ⟨choice, reads⟩ := M.reads b valid
    rw [coverScore b choice reads] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (color_lostTests_lower (pairs N m) x choice no cPos) _)
      (by linarith only [etaNonneg]))

theorem relative_partite_color_separator (M : PartiteMarkedBoard (pairs N m) h)
    (C : AffineMonotone.Circuit ↥M.board s) (η : ℝ) (etaNonneg : 0 ≤ η) (cPos : 0 < c)
    (gap : 2*η*(collisionPairCount N : ℝ) < CliqueValue.colorDeficit k c)
    (approx : RelativeApproximates M.board (fun w => AffineMonotone.eval C w C.output) η) :
    RealColorSeparates (pairs N m) c
      (ScaledMaxPlus.compressionBudget (Fintype.card (Test N m)) C.nonlinearGates.card+1) := by
  let I := (collisionPairCount N : ℝ)
  let δ := CliqueValue.colorDeficit k c
  let low := (1+η)*(I-δ)
  let high := (1-η)*I
  have δpos : 0 < δ := (mul_nonneg (mul_nonneg (by norm_num) etaNonneg)
    (Nat.cast_nonneg (collisionPairCount N))).trans_lt gap
  have margins : low < high := by
    change 2*η*I < δ at gap
    dsimp only [low, high]
    have product : 0 ≤ η*δ := mul_nonneg etaNonneg δpos.le
    nlinarith only [gap, product]
  let θ := (low+high)/2
  let σ := markedZeroProjection M.mark
  let C' := specializeAffine C σ
  obtain ⟨t, D, size, same⟩ := AffineMonotone.compress_to_monotone_real C'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card (Test N m)) C.nonlinearGates.card := by
    simpa only [C', specializeAffine_nonlinearGates] using size
  have project (w : Test N m → ℝ) :
      D.eval w D.output = AffineMonotone.eval C (fun j => (σ j).elim id w) C.output := by
    rw [same]
    simpa only [C', specializeAffine_output] using specializeAffine_eval C σ w C.output
  refine ⟨t+1, D.withThreshold θ, Nat.add_le_add_right size' 1, ?_, ?_⟩
  · intro x feasible
    have bound := (relative_projected_color_caps M _ η etaNonneg cPos approx x).1 feasible
    have above : θ ≤ D.eval (binary x) D.output := by
      rw [project]
      exact (show θ ≤ high by dsimp only [θ]; linarith only [margins]).trans bound
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left above]
  · intro x colored
    have bound := (relative_projected_color_caps M _ η etaNonneg cPos approx x).2 colored
    have below : D.eval (binary x) D.output < θ := by
      rw [project]
      exact bound.trans_lt (show low < θ by dsimp only [θ]; linarith only [margins])
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt below)]

end PEqualNP.SparsePartite.Collision

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open BinaryWeights (RelativeApproximates)

variable {k c : ℕ}

theorem collision_relative_color_family (N : Fin k → Finset (Fin c)) (m h L : ℕ)
    (kPos : 0 < k) (mPos : 0 < m) (hTwo : 2 ≤ h) (cPos : 0 < c) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (q : ℕ),
      2*k*m+k+u ≤ B.card ∧ B.card ≤ 294*2^h*(11*k*m+3*k+8*u) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (η : ℝ),
        0 ≤ η → 2*η*(collisionPairCount N : ℝ) < CliqueValue.colorDeficit k c →
        RelativeApproximates B (fun w => AffineMonotone.eval C w C.output) η →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1 := by
  obtain ⟨M⟩ := sparse_partite_marked_board (pairs N m) kPos mPos h hTwo
  have source := list_lower_of_color_separator N m L lower
  refine ⟨M.board, M.q, ?_, ?_, M.girth, M.degree, M.satisfiable, M.qPos, M.balanced, ?_⟩
  · simpa only [card_test] using M.lower
  · simpa only [card_test] using M.size
  · intro _ C η etaNonneg gap approx
    have bound := source _ (relative_partite_color_separator M C η etaNonneg cPos gap approx)
    simpa only [card_test] using bound

theorem balanced_list_relative_gap (N : Fin (2*c) → Finset (Fin c)) (cPos : 0 < c)
    (few : collisionPairCount N ≤ 64*c) (η : ℝ) (etaNonneg : 0 ≤ η) (etaSmall : η ≤ 1/200) :
    2*η*(collisionPairCount N : ℝ) < CliqueValue.colorDeficit (2*c) c := by
  have positive : (0 : ℝ) < c := by exact_mod_cast cPos
  have deficit : CliqueValue.colorDeficit (2*c) c = (c : ℝ) := by
    unfold CliqueValue.colorDeficit
    push_cast
    field_simp [ne_of_gt positive]
    ring
  have pairsCap : (collisionPairCount N : ℝ) ≤ 64*(c : ℝ) := by exact_mod_cast few
  rw [deficit]
  calc
    _ ≤ (2*η)*(64*(c : ℝ)) := mul_le_mul_of_nonneg_left pairsCap (by positivity)
    _ ≤ (2*(1/200 : ℝ))*(64*(c : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left etaSmall (by norm_num)) (by positivity)
    _ < (c : ℝ) := by linarith only [positive]

/-- A concrete relative-error regime with logarithmic incidence girth. -/
theorem balanced_relative_log_girth_family (N : Fin (2*c) → Finset (Fin c)) (m L : ℕ)
    (cLarge : 16 ≤ c) (mPos : 0 < m) (few : collisionPairCount N ≤ 64*c) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    ∃ (B : Finset Triple) (q : ℕ),
      4*c*m+2*c+u ≤ B.card ∧ B.card ≤ 158760*(Nat.sqrt c)*c*m^2 ∧
      NoShort (Nat.log 2 c / 2) B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      Satisfiable (perfectCNF B) ∧ 0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (η : ℝ),
        0 ≤ η → η ≤ 1/200 →
        RelativeApproximates B (fun w => AffineMonotone.eval C w C.output) η →
        L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+1 := by
  let h := Nat.log 2 c / 2
  let u := collisionPairCount N*m*m
  have cPos : 0 < c := by omega
  have logLarge : 4 ≤ Nat.log 2 c := Nat.le_log_of_pow_le (b := 2) (by decide) cLarge
  have hTwo : 2 ≤ h := by dsimp [h]; omega
  obtain ⟨B, q, marks, size, girth, degree, sat, qPos, balanced, bound⟩ :=
    collision_relative_color_family N m h L (by omega) mPos hTwo cPos lower
  have switch : 2^h ≤ Nat.sqrt c := by
    apply Nat.le_sqrt'.mpr
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have tests : u ≤ 64*c*m*m := Nat.mul_le_mul_right m (Nat.mul_le_mul_right m few)
  have pad : c*m ≤ c*m*m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (c*m) mPos
  have enlarge : c ≤ c*m*m := by
    exact (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left c mPos : c ≤ c*m).trans pad
  have sameTerms : 11*(2*c)*m+3*(2*c)+8*u = 22*(c*m)+6*c+8*u := by ring
  have sameTests : 64*c*m*m = 64*(c*m*m) := by ring
  have terms : 11*(2*c)*m+3*(2*c)+8*u ≤ 540*(c*m*m) := by
    rw [sameTests] at tests
    rw [sameTerms]
    omega
  have overall : B.card ≤ 158760*(Nat.sqrt c)*c*m^2 := by
    calc
      _ ≤ 294*2^h*(11*(2*c)*m+3*(2*c)+8*u) := size
      _ ≤ (294*(Nat.sqrt c))*(540*(c*m*m)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 294 switch) terms
      _ = _ := by ring
  refine ⟨B, q, ?_, overall, girth, degree, sat, qPos, balanced, ?_⟩
  · simpa only [← Nat.mul_assoc] using marks
  · intro s C η etaNonneg etaSmall approx
    exact bound s C η etaNonneg (balanced_list_relative_gap N cPos few η etaNonneg etaSmall) approx

end PEqualNP.SparsePartite.Collision
