import CorrelationTrace
import MatchingPolytopeProjection

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.SparseTriples (occurrences)
open PEqualNP.ResolutionCover.CorrelationTrace
open scoped BigOperators

/-- An outer product of a Boolean vector, with both orders of each pair present. -/
noncomputable def correlationVertex {n : Nat} (x : Fin n → Bool) : Pair n → ℝ :=
  fun p => point x p.1 * point x p.2

theorem point_matrix {n : Nat} (x : Fin n → Bool) : point (matrix x) = correlationVertex x := by
  funext p
  cases h₁ : x p.1 <;> cases h₂ : x p.2 <;> simp [point,matrix,correlationVertex,h₁,h₂]

/-- The correlation polytope in ordered-pair coordinates. -/
noncomputable def correlationPolytope (n : Nat) : Set (Pair n → ℝ) :=
  convexHull ℝ (Set.range (@correlationVertex n))

theorem trace_correlation_projection (n : Nat) :
    readCoordinates (@indexedOutput n) '' satPolytope
      (indexed n : Set (Clause (Fin (n+n*n)))) = correlationPolytope n := by
  have generators : readCoordinates (@indexedOutput n) '' satPoints
      (indexed n : Set (Clause (Fin (n+n*n)))) = Set.range (@correlationVertex n) := by
    ext y
    constructor
    · rintro ⟨_,⟨b,sat,rfl⟩,rfl⟩
      let x : Fin n → Bool := fun i => b (indexedInput i)
      have flags : (fun p => b (indexedOutput p)) = matrix x :=
        funext ((indexed_satisfies_iff b).mp sat)
      refine ⟨x,?_⟩
      rw [point_read,flags,point_matrix]
    · rintro ⟨x,rfl⟩
      refine ⟨point (indexedExtend x),⟨indexedExtend x,indexedExtend_satisfies x,rfl⟩,?_⟩
      have flags : (fun p => indexedExtend x (indexedOutput p)) = matrix x :=
        funext (indexedExtend_output x)
      rw [point_read,flags,point_matrix]
  rw [satPolytope,LinearMap.image_convexHull,generators,correlationPolytope]

private theorem trace_occurrences_le (n : Nat) :
    occurrences (ClauseIndex.lengths (indexed n)) ≤ 9*n*n := by
  calc
    _ ≤ ∑ _ : Fin (indexed n).card, 3 :=
      Finset.sum_le_sum fun j _ => (indexed_small n _ (ClauseIndex.row_mem (indexed n) j)).2
    _ = 3*(indexed n).card := by simp [Nat.mul_comm]
    _ ≤ 3*(3*n*n) := Nat.mul_le_mul_left 3 (indexed_card n)
    _ = _ := by ring

/-- Balanced high-girth perfect 3DM realizes the correlation polytope by selecting one row
coordinate for each ordered pair. -/
theorem correlation_polytope_projection (n h : Nat) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset (Fin 3 → Nat)) (k : Nat) (tap : Pair n → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Function.Injective tap ∧
      readCoordinates tap '' matchingPolytope B = correlationPolytope n := by
  let F := ClauseIndex.formula (indexed n)
  have vpos : 0 < n+n*n := nPos.trans_le (Nat.le_add_right _ _)
  have positive (j : Fin (indexed n).card) : 0 < ClauseIndex.lengths (indexed n) j :=
    Finset.card_pos.mpr (indexed_small n _ (ClauseIndex.row_mem (indexed n) j)).1
  have sat : Satisfiable (sourceCNF F) := by
    change Satisfiable (sourceCNF (ClauseIndex.formula (indexed n)))
    rw [sourceCNF_indexed]
    exact ⟨indexedExtend (fun _ => false),indexedExtend_satisfies _⟩
  obtain ⟨B,k,tap,lower,card,short,kpos,balanced,degree,injective,projects⟩ :=
    cnf_polytope_projection F h hTwo vpos positive sat
  have budget : n+n*n+occurrences (ClauseIndex.lengths (indexed n)) ≤ n+10*n*n := by
    calc
      _ ≤ n+n*n+9*n*n := Nat.add_le_add_left (trace_occurrences_le n) _
      _ = _ := by ring
  refine ⟨B,k,tap ∘ @indexedOutput n,lower,card.trans (Nat.mul_le_mul_left _ budget),short,kpos,
    balanced,degree,injective.comp (indexedOutput_injective n),?_⟩
  have compose : readCoordinates (tap ∘ @indexedOutput n) '' matchingPolytope B =
      readCoordinates (@indexedOutput n) '' (readCoordinates tap '' matchingPolytope B) := by
    rw [Set.image_image]
    rfl
  rw [compose,projects]
  change readCoordinates (@indexedOutput n) '' satPolytope
    (sourceCNF (ClauseIndex.formula (indexed n))) = _
  rw [sourceCNF_indexed]
  exact trace_correlation_projection n

end PEqualNP.ResolutionCover.Polytope
