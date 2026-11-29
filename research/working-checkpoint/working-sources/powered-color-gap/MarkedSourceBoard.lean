import RelativeColorRobustMatching

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.SparseTriples (Formula occurrences slots budget)
open PEqualNP.SparseDegree (count)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PerfectCover (Triple perfectCNF trimBoard trim_subset noShort_trim degree_trim incident
  requiredLabels mem_requiredLabels card_requiredLabels tap tap_injective trim_full_of_source_sat
  perfect_reads_source_of_sat source_lifts_perfect)
open HighGirth (coverBoard coverDemand coverBoard_card coverBoard_long coverBoard_degree)

variable {v m : ℕ} {len : Fin m → ℕ} {W : Type}

/-- Designated source variables read distinct triples in perfect covers. -/
structure MarkedSourceBoard (F : Formula v m len) (sourceMark : W ↪ Fin v) (h : ℕ) where
  board : Finset Triple
  mark : W ↪ ↥board
  q : ℕ
  lower : v ≤ board.card
  size : board.card ≤ 294*2^h*(v+occurrences len)
  girth : NoShort h board
  degree : ∀ i j, (degreeFiber board i j).card ≤ 3
  satisfiable : Satisfiable (perfectCNF board)
  qPos : 0 < q
  balanced : ∀ i : Fin 3, (board.image (fun t => t i)).card = q
  reads : ∀ flags, Satisfies flags (perfectCNF board) →
    ∃ α, Satisfies α (sourceCNF F) ∧ ∀ e, flags (mark e) = α (sourceMark e)
  lifts : ∀ α, Satisfies α (sourceCNF F) →
    ∃ flags, Satisfies flags (perfectCNF board) ∧ ∀ e, flags (mark e) = α (sourceMark e)

theorem marked_source_board (F : Formula v m len) (sourceMark : W ↪ Fin v) (vPos : 0 < v)
    (sat : Satisfiable (sourceCNF F)) (h : ℕ) (hTwo : 2 ≤ h) :
    Nonempty (MarkedSourceBoard F sourceMark h) := by
  obtain ⟨α, satα⟩ := sat
  have feasible : Satisfiable (sourceCNF F) := ⟨α, satα⟩
  have widths (j : Fin m) : 0 < len j := by
    obtain ⟨a, _⟩ := (source_satisfies F α).mp satα j
    exact Nat.zero_lt_of_lt a.isLt
  obtain ⟨s, hs, switchSize, ⟨K⟩⟩ := switch_exists h hTwo
  let B := trimBoard (coverBoard hs K F) (coverDemand s F)
  let q := budget v len + 3*s*count ∅ F
  have qPos : 0 < q := by
    unfold q budget slots
    omega
  have full : ∀ p, incident B p ↔ coverDemand s F p := trim_full_of_source_sat hs K F feasible
  have balanced (i : Fin 3) : (B.image (fun t => t i)).card = q := by
    have same : B.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F widths i
  have size : B.card ≤ 294*2^h*(v+occurrences len) := by
    have switchBound : 6*s+1 ≤ 49*2^h := by
      have powPos : 0 < (2 : ℕ)^h := by positivity
      omega
    have raw : count ∅ F ≤ 6*(v+occurrences len) := PEqualNP.SparseTriples.board_card ∅ F
    calc
      _ ≤ (coverBoard hs K F).card := Finset.card_le_card (trim_subset _ _)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs K F
      _ ≤ (49*2^h)*(6*(v+occurrences len)) := Nat.mul_le_mul switchBound raw
      _ = _ := by ring
  have lower : v ≤ B.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective (tap hs K F) (tap_injective hs K F)
  let mark : W ↪ ↥B := ⟨fun e => tap hs K F (sourceMark e),
    (tap_injective hs K F).comp sourceMark.injective⟩
  obtain ⟨someFlags, valid, _⟩ := source_lifts_perfect hs K F α satα
  refine ⟨{ board := B, q := q, mark := mark, lower := lower, size := size
            girth := noShort_trim (coverBoard_long hs K F) (coverDemand s F)
            degree := degree_trim _ _ (coverBoard_degree hs K F)
            satisfiable := ⟨someFlags, valid⟩, qPos := qPos, balanced := balanced
            reads := ?_, lifts := ?_ }⟩
  · intro flags cover
    exact ⟨fun j => flags (tap hs K F j),
      perfect_reads_source_of_sat hs K F feasible flags cover, fun _ => rfl⟩
  · intro β satisfies
    obtain ⟨flags, valid, read⟩ := source_lifts_perfect hs K F β satisfies
    exact ⟨flags, valid, fun e => read (sourceMark e)⟩

end PEqualNP.ResolutionCover.BinaryWeights
