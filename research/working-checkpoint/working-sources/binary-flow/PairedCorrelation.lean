import PairedCoverRead

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.SparseTriples (occurrences budget slots)
open PEqualNP.SparseDegree (count)
open PEqualNP.ResolutionCover.CorrelationTrace
open PEqualNP.ResolutionCover.PerfectCover
open PEqualNP.ResolutionCover.HighGirth
  (coverBoard coverDemand coverBoard_card coverBoard_degree coverBoard_long)
open scoped BigOperators

private theorem paired_trace_occurrences_le (n : Nat) :
    occurrences (ClauseIndex.lengths (indexed n)) ≤ 9*n*n := by
  calc
    _ ≤ ∑ _ : Fin (indexed n).card, 3 :=
      Finset.sum_le_sum fun j _ => (indexed_small n _ (ClauseIndex.row_mem (indexed n) j)).2
    _ = 3*(indexed n).card := by simp [Nat.mul_comm]
    _ ≤ 3*(3*n*n) := Nat.mul_le_mul_left 3 (indexed_card n)
    _ = _ := by ring

set_option maxHeartbeats 950000 in
/-- The correlation coordinates have disjoint complementary pairs of reads on the same board. -/
theorem correlation_paired_polytope_projection (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : ℕ) (t : Pair n × Bool ↪ ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      (∀ flags, Satisfies flags (perfectCNF B) → ∀ j,
        flags (t (j, false)) = !(flags (t (j, true)))) ∧
      readCoordinates (fun j => t (j, true)) '' matchingPolytope B = correlationPolytope n := by
  let F := ClauseIndex.formula (indexed n)
  have vPos : 0 < n+n*n := nPos.trans_le (Nat.le_add_right _ _)
  have positive (j : Fin (indexed n).card) : 0 < ClauseIndex.lengths (indexed n) j :=
    Finset.card_pos.mpr (indexed_small n _ (ClauseIndex.row_mem (indexed n) j)).1
  have sat : Satisfiable (sourceCNF F) := by
    change Satisfiable (sourceCNF (ClauseIndex.formula (indexed n)))
    rw [sourceCNF_indexed]
    exact ⟨indexedExtend (fun _ => false), indexedExtend_satisfies _⟩
  obtain ⟨s, hs, upper, ⟨switch⟩⟩ := switch_exists h hTwo
  let B := coverBoard hs switch F
  let need := coverDemand s F
  let P := trimBoard B need
  let read := tap hs switch F
  let t : Pair n × Bool ↪ ↥P := ⟨fun p => modeTap hs switch F (indexedOutput p.1, p.2), by
    intro p q same
    have coords := (modeTap hs switch F).injective same
    have modes := congrArg (fun z : Fin (n+n*n) × Bool => z.2) coords
    exact Prod.ext (indexedOutput_injective n (congrArg Prod.fst coords)) modes⟩
  have full : ∀ p, incident P p ↔ need p := trim_full_of_source_sat hs switch F sat
  have projected : readCoordinates read '' matchingPolytope P = satPolytope (sourceCNF F) :=
    satPolytope_reads _ _ read (perfect_reads_source hs switch F full)
      (source_lifts_perfect hs switch F)
  have boardSat : Satisfiable (perfectCNF P) := by
    obtain ⟨a, ha⟩ := sat
    obtain ⟨flags, valid, _⟩ := source_lifts_perfect hs switch F a ha
    exact ⟨flags, valid⟩
  let k := budget (n+n*n) (ClauseIndex.lengths (indexed n)) + 3*s*count ∅ F
  have kpos : 0 < k := by
    unfold k budget slots
    omega
  have balanced (i : Fin 3) : (P.image (fun t => t i)).card = k := by
    have same : P.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F positive i
  have minSize : n+n*n ≤ P.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective read (tap_injective hs switch F)
  have switchSize : 6*s+1 ≤ 49*2^h := by
    have hp : 0 < (2:ℕ)^h := by positivity
    omega
  have variablesAndOccurrences : n+n*n+occurrences (ClauseIndex.lengths (indexed n)) ≤ n+10*n*n := by
    calc
      _ ≤ n+n*n+9*n*n := Nat.add_le_add_left (paired_trace_occurrences_le n) _
      _ = _ := by ring
  have size : P.card ≤ 294*2^h*(n+10*n*n) := by
    have raw : count ∅ F ≤ 6*(n+n*n+occurrences (ClauseIndex.lengths (indexed n))) :=
      PEqualNP.SparseTriples.board_card ∅ F
    calc
      P.card ≤ B.card := Finset.card_le_card (trim_subset B need)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs switch F
      _ ≤ (49*2^h)*(6*(n+10*n*n)) :=
        Nat.mul_le_mul switchSize (raw.trans (Nat.mul_le_mul_left 6 variablesAndOccurrences))
      _ = _ := by ring
  refine ⟨P, k, t, minSize, size, noShort_trim (coverBoard_long hs switch F) need, kpos, balanced,
    degree_trim B need (coverBoard_degree hs switch F), boardSat, ?_, ?_⟩
  · intro flags valid j
    exact modeTap_complement hs switch F sat flags valid (indexedOutput j)
  · have taps : (fun j => t (j, true)) = read ∘ @indexedOutput n :=
      funext (fun j => modeTap_true hs switch F (indexedOutput j))
    have compose : readCoordinates (read ∘ @indexedOutput n) '' matchingPolytope P =
        readCoordinates (@indexedOutput n) '' (readCoordinates read '' matchingPolytope P) := by
      rw [Set.image_image]
      rfl
    rw [taps, compose, projected]
    change readCoordinates (@indexedOutput n) '' satPolytope
      (sourceCNF (ClauseIndex.formula (indexed n))) = _
    rw [sourceCNF_indexed]
    exact trace_correlation_projection n

end PEqualNP.ResolutionCover.Polytope
