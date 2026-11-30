import SwitchReplicaTaps
import HalfCorrelationBoards

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity (Clause Satisfies Satisfiable)
open PEqualNP.Outside.L_meta_61145 (Switch NoShort)
open PEqualNP.SparseTriples (budget slots occurrences)
open PEqualNP.SparseDegree (count)
open HighGirth (coverBoard coverDemand coverBoard_card coverBoard_degree coverBoard_long)
open PerfectCover (Triple trimBoard trim_subset noShort_trim degree_trim incident perfectCNF tap
  tap_injective trim_full_of_source_sat perfect_reads_source_of_sat source_lifts_perfect requiredLabels
  mem_requiredLabels card_requiredLabels boardEmbedding switchReplicaTap switchReplicaTap_injective
  switchReplicaTap_eq)
open CorrelationTrace (Pair indexed indexed_card indexed_small indexedInput indexedOutput
  indexedOutput_injective indexedExtend indexedExtend_output indexedExtend_satisfies
  indexed_satisfies_iff matrix)
open ConnectedGap
open scoped BigOperators

private theorem indexed_occurrences_bound (n : ℕ) :
    occurrences (ClauseIndex.lengths (indexed n)) ≤ 9*(n*n) := by
  calc
    _ ≤ ∑ _ : Fin (indexed n).card, 3 :=
      Finset.sum_le_sum fun j _ => (indexed_small n _ (ClauseIndex.row_mem (indexed n) j)).2
    _ = 3*(indexed n).card := by simp [Nat.mul_comm]
    _ ≤ 3*(3*n*n) := Nat.mul_le_mul_left 3 (indexed_card n)
    _ = _ := by ring

/-- The internal mode rows of the chosen switch replicate correlation coordinates
on a connected half-slice board without replicating the source formula. -/
theorem switch_replica_half_board (n : ℕ) {h s : ℕ} (nPos : 0 < n) (sPos : 0 < s)
    (S : Switch h s) :
    ∃ (B : Finset Triple) (q : ℕ) (read : Pair n × Fin s → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 2773*n*n*s ∧ BoardConnected B ∧ NoShort h B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective read ∧
      readCoordinates read '' matchingPolytope B =
        convexHull ℝ (Set.range (fun a : Fin n → Bool => fun p : Pair n × Fin s =>
          correlationVertex a p.1)) := by
  let len := ClauseIndex.lengths (indexed n)
  let F := ClauseIndex.formula (indexed n)
  let A := coverBoard sPos S F
  let need := coverDemand s F
  let B := trimBoard A need
  let q := budget (n+n*n) len+3*s*count ∅ F
  have vPos : 0 < n+n*n := nPos.trans_le (Nat.le_add_right _ _)
  have qPos : 0 < q := by
    unfold q budget slots
    omega
  have sourceIndex : sourceCNF F = (↑(indexed n) : Set (Clause (Fin (n+n*n)))) :=
    sourceCNF_indexed (indexed n)
  have sourceValid (a : Fin n → Bool) : Satisfies (indexedExtend a) (sourceCNF F) := by
    rw [sourceIndex]
    exact indexedExtend_satisfies a
  have sat : Satisfiable (sourceCNF F) := ⟨indexedExtend (fun _ => false),sourceValid _⟩
  have full : ∀ p, incident B p ↔ need p := trim_full_of_source_sat sPos S F sat
  have wide (j : Fin (indexed n).card) : 2 ≤ len j := correlation_lengths_ge_two n j
  have banks (i : Fin 3) : (B.image (fun t => t i)).card = q := by
    have labels : B.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [labels]
    exact card_requiredLabels s F (fun j => (by decide : 0 < 2).trans_le (wide j)) i
  have baseLower : n+n*n ≤ B.card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using
      Fintype.card_le_of_injective _ (tap_injective sPos S F)
  have surplus : 2*q+(n+n*n) ≤ B.card := by
    have raw := raw_cover_surplus F wide
    have trim := card_coverBoard_le_trim_add_variables sPos S F
    change (coverBoard sPos S F).card ≤ B.card+(n+n*n) at trim
    rw [coverBoard_card,show (6*s+1)*count ∅ F = 2*(3*s*count ∅ F)+count ∅ F by ring] at trim
    unfold q budget slots
    change 6*(n+n*n)+4*occurrences len ≤ count ∅ F at raw
    omega
  have square : n ≤ n*n := by
    simpa only [mul_one] using Nat.mul_le_mul_left n (show 1 ≤ n by omega)
  have occurrencesCap : occurrences len ≤ 9*(n*n) := indexed_occurrences_bound n
  have countCap : count ∅ F ≤ 66*n*n := by
    calc
      _ ≤ 6*(n+n*n+occurrences len) := PEqualNP.SparseTriples.board_card ∅ F
      _ ≤ 6*(11*(n*n)) := Nat.mul_le_mul_left 6 (by omega)
      _ = _ := by ring
  have switchCap : 6*s+1 ≤ 7*s := by omega
  have baseUpper : B.card ≤ 462*n*n*s := by
    calc
      B.card ≤ A.card := Finset.card_le_card (trim_subset A need)
      _ = (6*s+1)*count ∅ F := coverBoard_card sPos S F
      _ ≤ (7*s)*(66*n*n) := Nat.mul_le_mul switchCap countCap
      _ = _ := by ring
  have degree := degree_trim A need (coverBoard_degree sPos S F)
  have long := noShort_trim (coverBoard_long sPos S F) need
  obtain ⟨D,q',extension,lower,upper,connected,girth,qThree,half,banksD,degreeD⟩ :=
    exists_half_connected_extension B (show 2*q+1 ≤ B.card by omega) qPos banks
      (occurrence_has_spare_components sPos S F) degree long
  have cap : D.card ≤ 2773*n*n*s := by
    have positive : 0 < n*n*s := by positivity
    calc
      _ ≤ 6*B.card+1 := upper
      _ ≤ 6*(462*n*n*s)+1 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 baseUpper) 1
      _ = 2772*(n*n*s)+1 := by ring
      _ ≤ 2772*(n*n*s)+n*n*s := Nat.add_le_add_left (Nat.succ_le_of_lt positive) _
      _ = _ := by ring
  have matching : Satisfiable (perfectCNF B) := by
    obtain ⟨a,ha⟩ := sat
    obtain ⟨flags,valid,_⟩ := source_lifts_perfect sPos S F a ha
    exact ⟨flags,valid⟩
  let original (p : Pair n × Fin s) : ↥B := switchReplicaTap sPos S F (indexedOutput p.1,p.2)
  have injective : Function.Injective original := by
    intro p r same
    have pairEq := (switchReplicaTap_injective sPos S F) same
    have copies := congrArg (fun x : Fin (n+n*n) × Fin s => x.2) pairEq
    exact Prod.ext (indexedOutput_injective n (congrArg Prod.fst pairEq)) copies
  let repeated (a : Fin n → Bool) (p : Pair n × Fin s) := correlationVertex a p.1
  have readIndicator (flags : ↥B → Bool) (valid : Satisfies flags (perfectCNF B))
      (a : Fin n → Bool) (values : ∀ p : Pair n, flags (tap sPos S F (indexedOutput p)) = matrix a p) :
      readCoordinates original (point flags) = repeated a := by
    rw [point_read]
    funext p
    have bit : flags (original p) = matrix a p.1 :=
      (switchReplicaTap_eq sPos S F sat flags valid (indexedOutput p.1,p.2)).trans (values p.1)
    change (if flags (original p) then (1:ℝ) else 0) = correlationVertex a p.1
    rw [bit]
    exact congrFun (point_matrix a) p.1
  have projects : readCoordinates original '' matchingPolytope B =
      convexHull ℝ (Set.range repeated) := by
    change readCoordinates original '' convexHull ℝ (satPoints (perfectCNF B)) = _
    rw [LinearMap.image_convexHull]
    congr 1
    ext y
    constructor
    · rintro ⟨_,⟨flags,valid,rfl⟩,rfl⟩
      let a (i : Fin (n+n*n)) := flags (tap sPos S F i)
      have aFits : Satisfies a (sourceCNF F) := perfect_reads_source_of_sat sPos S F sat flags valid
      rw [sourceIndex] at aFits
      let input (i : Fin n) := a (indexedInput i)
      have values (p : Pair n) : flags (tap sPos S F (indexedOutput p)) = matrix input p :=
        (indexed_satisfies_iff a).mp aFits p
      exact ⟨input,(readIndicator flags valid input values).symm⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨flags,valid,read⟩ := source_lifts_perfect sPos S F (indexedExtend a) (sourceValid a)
      exact ⟨point flags,⟨flags,valid,rfl⟩,
        readIndicator flags valid a (fun p => (read (indexedOutput p)).trans (indexedExtend_output a p))⟩
  let lift := boardEmbedding extension.included
  refine ⟨D,q',lift ∘ original,baseLower.trans lower,cap,connected,girth,qThree,half,banksD,degreeD,
    extension.satisfiable matching,lift.injective.comp injective,?_⟩
  have compose : readCoordinates (lift ∘ original) '' matchingPolytope D =
      readCoordinates original '' (readCoordinates lift '' matchingPolytope D) := by
    rw [Set.image_image]
    rfl
  rw [compose, fixedCoverExtension_read_projection extension]
  exact projects

end PEqualNP.ResolutionCover.Polytope
