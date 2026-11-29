import AssignmentCovers
import BoardCoverAssignments
import InjectiveSpecialization

namespace PEqualNP.ResolutionCover.SparseAssignment

open PEqualNP.Outside.L_meta_61145 (Triple Switch NoShort BoardValid boardOf encodeEmb
  concreteCover board_card encoded_noShort abstract_degrees map_tagCount switch_exists)
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (perfectCNF incident)
open Polytope (weightedScore point)
open Assignment (Input score specializeAffine specializeAffine_eval specializeAffine_maxOnly
  specializeAffine_nonlinearGates specializeAffine_disjoint RawAffineDisjoint)
open AffineMonotone (Circuit MaxOnly eval)
open scoped BigOperators

variable {h z n s : ℕ}

theorem assignment_board_geometry (hz : 0 < z) (K : Switch h z) (n : ℕ) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (assignmentBoard hz K n).card = (6*z+1)*(n*n) ∧ NoShort h (assignmentBoard hz K n) ∧
    (∀ t ∈ assignmentBoard hz K n, ∀ i, t i < n+3*z*(n*n)) ∧
    ∀ i j, ((assignmentBoard hz K n).filter (fun t => t i = j)).card ≤ 3 := by
  classical
  let emb := encodeEmb (E := permRows n) hz K
  let M := concreteCover (E := permRows n) hz K
  refine ⟨board_card emb, encoded_noShort hz K, ?_, ?_⟩
  · intro t ht i
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ht
    exact M.bounded a i
  · intro i j
    unfold assignmentBoard boardOf
    rw [map_tagCount]
    have bound := abstract_degrees M hz i j
    by_cases old : j < n
    · exact (by simpa [old] using bound : _ ≤ (1 : ℕ)).trans (by decide)
    · simpa [old] using bound

private theorem assignment_board_incident (hz : 0 < z) (K : Switch h z) (n : ℕ)
    (i : Fin 3) (j : ℕ) : incident (assignmentBoard hz K n) (i,j) ↔ j < n+3*z*(n*n) := by
  classical
  constructor
  · rintro ⟨t, inBoard, label⟩
    have range := (assignment_board_geometry hz K n).2.2.1 t inBoard i
    change t i = j at label
    simpa only [label] using range
  · intro inside
    let W := (assignmentCoverEquiv hz K n).symm (Equiv.refl (Fin n))
    let rows := @Finset.filter Triple (fun t => t i = j)
      (fun _ => Classical.propDecidable _) W.val
    have one : rows.card = 1 := by
      have count := W.property.2 i j
      simpa only [ite_eq_left ((fullMenu_isActive i j).mpr inside)] using count
    have positive : 0 < rows.card := by rw [one]; exact Nat.zero_lt_one
    obtain ⟨t, ht⟩ := Finset.card_pos.mp positive
    obtain ⟨member, label⟩ :=
      (@Finset.mem_filter Triple (fun v => v i = j) (fun _ => Classical.propDecidable _)
        W.val t).mp ht
    exact ⟨t, W.property.1 member, label⟩

/-- Read the marked coordinates from one binary assignment block. -/
noncomputable def assignmentInputMark (hz : 0 < z) (K : Switch h z) (n : ℕ) :
    Input n 1 ↪ ↥(assignmentBoard hz K n) :=
  (⟨Prod.snd, fun _ _ eq => Prod.ext (Subsingleton.elim _ _) eq⟩ :
    Input n 1 ↪ (Fin n × Fin n)).trans (assignmentMark hz K n)

private noncomputable def markOrZero {A U : Type} (mark : U ↪ A) (a : A) : ℝ ⊕ U := by
  classical
  exact if existsMark : ∃ u, mark u = a then .inr (Classical.choose existsMark) else .inl 0

private theorem markOrZero_hits {A U : Type} (mark : U ↪ A) (u : U) :
    markOrZero mark (mark u) = .inr u := by
  classical
  unfold markOrZero
  split
  · rename_i existsMark
    exact congrArg Sum.inr (mark.injective (Classical.choose_spec existsMark))
  · rename_i miss
    exact (miss ⟨u, rfl⟩).elim

private theorem markOrZero_source {A U : Type} (mark : U ↪ A) {a : A} {u : U}
    (hit : markOrZero mark a = .inr u) : mark u = a := by
  classical
  unfold markOrZero at hit
  split at hit
  · rename_i existsMark
    rw [← Sum.inr.inj hit]
    exact Classical.choose_spec existsMark
  · cases hit

private theorem marked_score {A U : Type} [Fintype A] [Fintype U] (mark : U ↪ A)
    (w : U → ℝ) (b : A → Bool) :
    weightedScore (fun a => (markOrZero mark a).elim id w) (point b) =
      ∑ u, w u * point b (mark u) := by
  classical
  unfold weightedScore
  calc
    _ = ∑ a ∈ Finset.univ.map mark, (markOrZero mark a).elim id w * point b a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ outside
      have noMark : ¬ ∃ u, mark u = a := by
        rintro ⟨u, eq⟩
        exact outside (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, eq⟩)
      simp [markOrZero, noMark]
    _ = _ := by simp only [Finset.sum_map, markOrZero_hits, Sum.elim_inr]

/-- The projection reads distinct marked triples and sends every other triple to zero. -/
noncomputable def assignmentProjection (hz : 0 < z) (K : Switch h z) (n : ℕ) :
    ↥(assignmentBoard hz K n) → ℝ ⊕ Input n 1 :=
  markOrZero (assignmentInputMark hz K n)

private theorem assignmentProjection_binary (hz : 0 < z) (K : Switch h z)
    (w : Input n 1 → ℝ) (binary : ∀ a, w a = 0 ∨ w a = 1) (v : ↥(assignmentBoard hz K n)) :
    (assignmentProjection hz K n v).elim id w = 0 ∨
      (assignmentProjection hz K n v).elim id w = 1 := by
  classical
  unfold assignmentProjection markOrZero
  split
  · exact binary _
  · exact Or.inl rfl

/-- The weight of a lifted cover is the score of its unique assignment permutation. -/
theorem projected_cover_score (hz : 0 < z) (K : Switch h z) (n : ℕ) (w : Input n 1 → ℝ)
    (W : AssignmentCover hz K n) (b : ↥(assignmentBoard hz K n) → Bool)
    (flags : ∀ v, b v = true ↔ v.val ∈ W.val) :
    weightedScore (fun v => (assignmentProjection hz K n v).elim id w) (point b) =
      score w (fun _ => assignmentCoverEquiv hz K n W) := by
  classical
  let P := assignmentCoverEquiv hz K n W
  have observed (i j : Fin n) :
      b (assignmentInputMark hz K n (0,(i,j))) = true ↔ j = P i :=
    (flags _).trans (assignment_mark_iff hz K n W (i,j))
  simp only [assignmentProjection, marked_score, score, Fintype.sum_prod_type, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j : Fin n, w (0,(i,j)) * point b (assignmentInputMark hz K n (0,(i,j)))) =
    w (0,(i,P i))
  rw [Finset.sum_eq_single (P i)]
  · simp [point, (observed i (P i)).mpr rfl]
  · intro j _ different
    have off : b (assignmentInputMark hz K n (0,(i,j))) = false := by
      cases bit : b (assignmentInputMark hz K n (0,(i,j))) with
      | false => rfl
      | true => exact (different ((observed i j).mp bit)).elim
    simp [point, off]
  · simp

/-- The same additive error on the fixed 3DM board gives an assignment approximation
after projecting its binary weights. -/
theorem assignment_approximates_of_board (hz : 0 < z) (K : Switch h z) (n : ℕ)
    (F : (↥(assignmentBoard hz K n) → ℝ) → ℝ) (ε : ℝ)
    (approx : BinaryWeights.Approximates (assignmentBoard hz K n) F ε) :
    Assignment.Approximates n 1
      (fun w => F (fun v => (assignmentProjection hz K n v).elim id w)) ε := by
  classical
  let B := assignmentBoard hz K n
  intro w binary
  let vWeight (v : ↥B) := (assignmentProjection hz K n v).elim id w
  obtain ⟨lower, b, bValid, upper⟩ := approx vWeight (assignmentProjection_binary hz K w binary)
  have valid (b' : ↥B → Bool) :=
    perfectCNF_iff_full_cover B n (3*z*(n*n)) (assignment_board_incident hz K n) b'
  constructor
  · intro P
    let W := (assignmentCoverEquiv hz K n).symm (P 0)
    let b' := flagsOfTriples B W.val
    have selected : selectedTriples B b' = W.val := selectedTriples_flags B W.val W.property.1
    have correct : Satisfies b' (perfectCNF B) := by
      apply (valid b').mpr
      rw [selected]
      exact W.property.2
    have flags (v : ↥B) : b' v = true ↔ v.val ∈ W.val := by
      rw [← selected]
      exact (mem_selectedTriples B b' v).symm
    have pEq : P = fun _ => assignmentCoverEquiv hz K n W := by
      funext i
      change P i = assignmentCoverEquiv hz K n ((assignmentCoverEquiv hz K n).symm (P 0))
      rw [Equiv.apply_symm_apply, Subsingleton.elim i (0 : Fin 1)]
    calc
      score w P = score w (fun _ => assignmentCoverEquiv hz K n W) := congrArg (score w) pEq
      _ = weightedScore vWeight (point b') := (projected_cover_score hz K n w W b' flags).symm
      _ ≤ F vWeight + ε := lower b' correct
  · let W : AssignmentCover hz K n :=
      ⟨selectedTriples B b, selectedTriples_subset B b, (valid b).mp bValid⟩
    refine ⟨fun _ => assignmentCoverEquiv hz K n W, ?_⟩
    have flags (v : ↥B) : b v = true ↔ v.val ∈ W.val := (mem_selectedTriples B b v).symm
    rw [← projected_cover_score hz K n w W b flags]
    exact upper

/-- A sparse switch board transfers the maximum-gate lower bound for binary assignment. -/
theorem assignment_board_maxima_lower (hz : 0 < z) (K : Switch h z)
    (t : ℕ) (positive : 0 < t) (C : Circuit ↥(assignmentBoard hz K (512*t)) s)
    (maxOnly : MaxOnly C) (disjoint : RawAffineDisjoint C) (ε : ℝ)
    (nonneg : 0 ≤ ε) (error : ε ≤ 15 * ((512*t : ℕ) : ℝ) / 8192)
    (approx : BinaryWeights.Approximates (assignmentBoard hz K (512*t))
      (fun w => eval C w C.output) ε) :
    2^(8*t) ≤ 2*(512*t+1)*((512*t)^2+1)*(C.nonlinearGates.card+1) := by
  let σ := assignmentProjection hz K (512*t)
  let D := specializeAffine C σ
  have injective : ∀ v v' u, σ v = .inr u → σ v' = .inr u → v = v' := by
    intro v v' u a b
    exact (markOrZero_source (assignmentInputMark hz K (512*t)) a).symm.trans
      (markOrZero_source (assignmentInputMark hz K (512*t)) b)
  have equivEval (w : Input (512*t) 1 → ℝ) :
      eval D w D.output = eval C (fun v => (σ v).elim id w) C.output := by
    simpa [D] using specializeAffine_eval C σ w C.output
  have approxD : Assignment.Approximates (512*t) 1 (fun w => eval D w D.output) ε := by
    rw [funext equivEval]
    exact assignment_approximates_of_board hz K _ (fun w => eval C w C.output) ε approx
  have answer := Assignment.disjoint_assignment_maxima_large_error t positive D
    (specializeAffine_maxOnly C σ maxOnly)
    (specializeAffine_disjoint C σ disjoint injective) ε nonneg error approxD
  simpa only [D, specializeAffine_nonlinearGates] using answer

/-- For fixed girth, the hard boards are quadratic in the assignment dimension.
They have degree at most three and at least one perfect cover. -/
theorem degree_three_assignment_maxima_family (h t : ℕ) (hTwo : 2 ≤ h) (positive : 0 < t) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ B : Finset Triple,
      B.card ≤ (48*2^h+1)*(512*t)^2 ∧ NoShort h B ∧
      (∀ i j, (B.filter (fun r => r i = j)).card ≤ 3) ∧
      (∃ b, Satisfies b (perfectCNF B)) ∧
      ∀ (s : ℕ) (C : Circuit ↥B s), MaxOnly C → RawAffineDisjoint C →
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 15 * ((512*t : ℕ) : ℝ) / 8192 →
          BinaryWeights.Approximates B (fun w => eval C w C.output) ε →
          2^(8*t) ≤ 2*(512*t+1)*((512*t)^2+1)*(C.nonlinearGates.card+1) := by
  classical
  obtain ⟨z, hz, cap, ⟨K⟩⟩ := switch_exists h hTwo
  let n := 512*t
  let B := assignmentBoard hz K n
  obtain ⟨card, girth, _, degree⟩ := assignment_board_geometry hz K n
  have size : B.card ≤ (48*2^h+1)*n^2 := by
    rw [show B.card = (6*z+1)*(n*n) from card, pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  let W := (assignmentCoverEquiv hz K n).symm (Equiv.refl (Fin n))
  let b := flagsOfTriples B W.val
  have valid : Satisfies b (perfectCNF B) := by
    apply (perfectCNF_iff_full_cover B n (3*z*(n*n)) (assignment_board_incident hz K n) b).mpr
    rw [show selectedTriples B b = W.val from selectedTriples_flags B W.val W.property.1]
    exact W.property.2
  exact ⟨B, size, girth, degree, ⟨b, valid⟩, fun s C m d ε e er a =>
    assignment_board_maxima_lower hz K t positive C m d ε e er a⟩

/-- The same transfer on boards with logarithmic incidence girth. -/
theorem logarithmic_girth_assignment_maxima_family (t : ℕ) (positive : 0 < t) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let n := 512*t
    ∃ B : Finset Triple,
      B.card ≤ 49*n^3 ∧ NoShort (Nat.log2 n) B ∧
      (∀ i j, (B.filter (fun r => r i = j)).card ≤ 3) ∧
      (∃ b, Satisfies b (perfectCNF B)) ∧
      ∀ (s : ℕ) (C : Circuit ↥B s), MaxOnly C → RawAffineDisjoint C →
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 15 * (n : ℝ) / 8192 →
          BinaryWeights.Approximates B (fun w => eval C w C.output) ε →
          2^(8*t) ≤ 2*(n+1)*(n^2+1)*(C.nonlinearGates.card+1) := by
  classical
  let n := 512*t
  have nz : n ≠ 0 := by dsimp [n]; omega
  have logAtLeastTwo : 2 ≤ Nat.log2 n := (Nat.le_log2 nz).mpr (by dsimp [n]; omega)
  obtain ⟨B, size, girth, degree, existsCover, lower⟩ :=
    degree_three_assignment_maxima_family (Nat.log2 n) t logAtLeastTwo positive
  have factor : 48 * 2 ^ Nat.log2 n + 1 ≤ 49*n := by
    have power := Nat.log2_self_le nz
    omega
  refine ⟨B, size.trans ?_, girth, degree, existsCover, lower⟩
  calc
    _ ≤ (49*n)*n^2 := Nat.mul_le_mul_right _ factor
    _ = _ := by ring

end PEqualNP.ResolutionCover.SparseAssignment
