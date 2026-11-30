import CoverTrimLoss
import RawCoverSurplus
import HalfCoverPadding
import OccurrenceSparePorts

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.SparseTriples (Formula budget slots occurrences)
open PEqualNP.SparseDegree (count)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open HighGirth (coverBoard coverDemand coverBoard_card coverBoard_degree coverBoard_long)
open PerfectCover (Triple trimBoard trim_subset noShort_trim degree_trim incident
  perfectCNF tap tap_injective trim_full_of_source_sat perfect_reads_source source_lifts_perfect
  requiredLabels mem_requiredLabels card_requiredLabels boardEmbedding)
open ConnectedGap
open CorrelationTrace (Pair indexed indexed_card indexed_small indexedOutput indexedOutput_injective
  indexedExtend indexedExtend_satisfies)
open scoped BigOperators

/-- Lift a satisfiable formula of clause length at least two to a board with row surplus. -/
theorem surplus_cnf_polytope_projection {v m : ℕ} {len : Fin m → ℕ} (F : Formula v m len)
    (h : ℕ) (hTwo : 2 ≤ h) (vPos : 0 < v) (wide : ∀ j, 2 ≤ len j)
    (sat : Satisfiable (sourceCNF F)) :
    ∃ (B : Finset Triple) (q : ℕ) (read : Fin v → ↥B),
      v ≤ B.card ∧ B.card ≤ 294*2^h*(v+occurrences len) ∧ NoShort h B ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ HasSpareComponents B ∧
      2*q+v ≤ B.card ∧ Function.Injective read ∧
      readCoordinates read '' matchingPolytope B = satPolytope (sourceCNF F) := by
  obtain ⟨s,hs,sCap,⟨K⟩⟩ := switch_exists h hTwo
  let A := coverBoard hs K F
  let need := coverDemand s F
  let B := trimBoard A need
  let read := tap hs K F
  let q := budget v len+3*s*count ∅ F
  have qPos : 0 < q := by
    unfold q budget slots
    omega
  have full : ∀ p, incident B p ↔ need p := trim_full_of_source_sat hs K F sat
  have banks (i : Fin 3) : (B.image (fun t => t i)).card = q := by
    have labels : B.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [labels]
    exact card_requiredLabels s F (fun j => (by decide : 0 < 2).trans_le (wide j)) i
  have injective : Function.Injective read := tap_injective hs K F
  have lower : v ≤ B.card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective read injective
  have switchCost : 6*s+1 ≤ 49*2^h := by
    have hp : 0 < (2:ℕ)^h := by positivity
    omega
  have upper : B.card ≤ 294*2^h*(v+occurrences len) := by
    have raw : count ∅ F ≤ 6*(v+occurrences len) := PEqualNP.SparseTriples.board_card ∅ F
    calc
      B.card ≤ A.card := Finset.card_le_card (trim_subset A need)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs K F
      _ ≤ (49*2^h)*(6*(v+occurrences len)) := Nat.mul_le_mul switchCost raw
      _ = 294*2^h*(v+occurrences len) := by ring
  have surplus : 2*q+v ≤ B.card := by
    have raw := raw_cover_surplus F wide
    have trim := card_coverBoard_le_trim_add_variables hs K F
    change (coverBoard hs K F).card ≤ B.card+v at trim
    rw [coverBoard_card, show (6*s+1)*count ∅ F = 2*(3*s*count ∅ F)+count ∅ F by ring] at trim
    unfold q budget slots
    omega
  refine ⟨B,q,read,lower,upper,noShort_trim (coverBoard_long hs K F) need,qPos,banks,
    degree_trim A need (coverBoard_degree hs K F),occurrence_has_spare_components hs K F,
    surplus,injective,?_⟩
  exact satPolytope_reads _ _ read (perfect_reads_source hs K F full)
    (source_lifts_perfect hs K F)

/-- Reading the original rows of a fixed cover extension preserves the matching polytope. -/
theorem fixedCoverExtension_read_projection {B D : Finset Triple} (cover : FixedCoverExtension B D) :
    readCoordinates (boardEmbedding cover.included) '' matchingPolytope D = matchingPolytope B := by
  apply satPolytope_reads
  · intro flags fit
    exact cover.restrict_satisfies fit
  · intro flags fit
    exact ⟨cover.extend flags,cover.extend_satisfies fit,fun t => congrFun (cover.restrict_extend flags) t⟩

private theorem readCoordinates_comp_image {U V W : Type} (f : V → U) (g : W → V)
    (P : Set (U → ℝ)) :
    readCoordinates (f ∘ g) '' P = readCoordinates g '' (readCoordinates f '' P) := by
  rw [Set.image_image]
  rfl

private theorem correlation_occurrences_bound (n : ℕ) :
    n+n*n+occurrences (ClauseIndex.lengths (indexed n)) ≤ n+10*n*n := by
  have count : occurrences (ClauseIndex.lengths (indexed n)) ≤ 9*n*n := by
    calc
      _ ≤ ∑ _ : Fin (indexed n).card, 3 :=
        Finset.sum_le_sum fun j _ => (indexed_small n _ (ClauseIndex.row_mem (indexed n) j)).2
      _ = 3*(indexed n).card := by simp [Nat.mul_comm]
      _ ≤ 3*(3*n*n) := Nat.mul_le_mul_left 3 (indexed_card n)
      _ = 9*n*n := by ring
  calc
    _ ≤ n+n*n+9*n*n := Nat.add_le_add_left count _
    _ = _ := by ring

/-- The correlation polytope occurs on a connected high-girth board whose perfect
covers occupy exactly half its rows. -/
theorem half_correlation_polytope_projection (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (q : ℕ) (read : Pair n → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 1764*2^h*(n+10*n*n)+1 ∧
      BoardConnected B ∧ NoShort h B ∧ 3 ≤ q ∧ B.card = 2*q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Function.Injective read ∧
      readCoordinates read '' matchingPolytope B = correlationPolytope n := by
  let F := ClauseIndex.formula (indexed n)
  have vPos : 0 < n+n*n := nPos.trans_le (Nat.le_add_right _ _)
  have sat : Satisfiable (sourceCNF F) := by
    change Satisfiable (sourceCNF (ClauseIndex.formula (indexed n)))
    rw [sourceCNF_indexed]
    exact ⟨indexedExtend (fun _ => false),indexedExtend_satisfies _⟩
  obtain ⟨B,q,read,lower,upper,long,qPos,banks,degree,spare,surplus,injective,projects⟩ :=
    surplus_cnf_polytope_projection F h hTwo vPos (correlation_lengths_ge_two n) sat
  obtain ⟨D,q',extension,lowerD,upperD,connected,longD,qThree,half,banksD,degreeD⟩ :=
    exists_half_connected_extension B (show 2*q+1 ≤ B.card by omega) qPos banks spare degree long
  have capped : D.card ≤ 1764*2^h*(n+10*n*n)+1 := by
    calc
      D.card ≤ 6*B.card+1 := upperD
      _ ≤ 6*(294*2^h*(n+10*n*n))+1 := Nat.add_le_add_right
        (Nat.mul_le_mul_left 6 (upper.trans (Nat.mul_le_mul_left _ (correlation_occurrences_bound n)))) 1
      _ = _ := by ring
  let original := read ∘ @indexedOutput n
  refine ⟨D,q',boardEmbedding extension.included ∘ original,lower.trans lowerD,capped,
    connected,longD,qThree,half,banksD,degreeD,
    (boardEmbedding extension.included).injective.comp (injective.comp (indexedOutput_injective n)),?_⟩
  rw [readCoordinates_comp_image, fixedCoverExtension_read_projection extension]
  change readCoordinates (read ∘ @indexedOutput n) '' matchingPolytope B = correlationPolytope n
  rw [readCoordinates_comp_image, projects]
  change readCoordinates (@indexedOutput n) '' satPolytope
    (sourceCNF (ClauseIndex.formula (indexed n))) = _
  rw [sourceCNF_indexed]
  exact trace_correlation_projection n

end PEqualNP.ResolutionCover.Polytope
