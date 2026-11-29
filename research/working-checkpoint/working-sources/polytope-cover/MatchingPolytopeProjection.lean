import PolytopeBasics
import PerfectCoverRead

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity
open PEqualNP.SparseTriples (Formula occurrences slots budget)
open PEqualNP.ResolutionCover.PerfectCover
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand coverBoard_card coverBoard_degree coverBoard_long)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.SparseDegree (count)

variable {U V : Type}

theorem satPolytope_reads (F : Set (Clause U)) (G : Set (Clause V)) (tap : V → U)
    (sound : ∀ b, Satisfies b F → Satisfies (fun j => b (tap j)) G)
    (complete : ∀ a, Satisfies a G → ∃ b, Satisfies b F ∧ ∀ j, b (tap j) = a j) :
    readCoordinates tap '' satPolytope F = satPolytope G := by
  unfold satPolytope
  rw [(readCoordinates tap).image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,sound b hb,(point_read tap b).symm⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hb,same⟩ := complete a ha
    refine ⟨point b,⟨b,hb,rfl⟩,?_⟩
    rw [point_read, show (fun j => b (tap j)) = a from funext same]

theorem sourceCNF_indexed {n : Nat} (C : Finset (Clause (Fin n))) :
    sourceCNF (ClauseIndex.formula C) = (↑C : Set (Clause (Fin n))) := by
  ext A
  change (∃ j, Finset.univ.image (ClauseIndex.formula C j) = A) ↔ A ∈ C
  simp only [← ClauseIndex.row_eq_image, ← ClauseIndex.mem_family_iff]

set_option maxHeartbeats 950000 in
/-- The satisfying-assignment polytope of any satisfiable occurrence-indexed CNF with
nonempty clauses is a coordinate projection of a balanced perfect 3DM polytope. -/
theorem cnf_polytope_projection {v m : Nat} {len : Fin m → Nat} (F : Formula v m len)
    (h : Nat) (hTwo : 2 ≤ h) (vpos : 0 < v) (positive : ∀ j, 0 < len j)
    (sat : Satisfiable (sourceCNF F)) :
    ∃ (B : Finset Triple) (k : Nat) (read : Fin v → ↥B),
      v ≤ B.card ∧ B.card ≤ 294*2^h*(v+occurrences len) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Function.Injective read ∧
      readCoordinates read '' matchingPolytope B = satPolytope (sourceCNF F) := by
  obtain ⟨s,hs,upper,⟨switch⟩⟩ := switch_exists h hTwo
  let B := coverBoard hs switch F
  let need := coverDemand s F
  let P := trimBoard B need
  let read := tap hs switch F
  have injective : Function.Injective read := tap_injective hs switch F
  have full : ∀ p, incident P p ↔ need p := trim_full_of_source_sat hs switch F sat
  have projected : readCoordinates read '' matchingPolytope P = satPolytope (sourceCNF F) :=
    satPolytope_reads _ _ read (perfect_reads_source hs switch F full)
      (source_lifts_perfect hs switch F)
  let k := budget v len + 3*s*count ∅ F
  have kpos : 0 < k := by
    unfold k budget slots
    omega
  have balanced (i : Fin 3) : (P.image (fun t => t i)).card = k := by
    have same : P.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F positive i
  have minSize : v ≤ P.card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective read injective
  have switchSize : 6*s+1 ≤ 49*2^h := by
    have hp : 0 < (2:Nat)^h := by positivity
    omega
  have size : P.card ≤ 294*2^h*(v+occurrences len) := by
    have raw : count ∅ F ≤ 6*(v+occurrences len) := PEqualNP.SparseTriples.board_card ∅ F
    calc
      P.card ≤ B.card := Finset.card_le_card (trim_subset B need)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs switch F
      _ ≤ (49*2^h)*(6*(v+occurrences len)) := Nat.mul_le_mul switchSize raw
      _ = _ := by ring
  exact ⟨P,k,read,minSize,size,noShort_trim (coverBoard_long hs switch F) need,kpos,balanced,
    degree_trim B need (coverBoard_degree hs switch F),injective,projected⟩

end PEqualNP.ResolutionCover.Polytope
