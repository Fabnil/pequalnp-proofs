import SignedBinaryMaxGates

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.SparseTriples (Formula occurrences slots budget)
open PEqualNP.SparseDegree (count)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.ResolutionCover.PerfectCover
open PEqualNP.ResolutionCover.HighGirth
  (coverBoard coverDemand coverBoard_card coverBoard_degree coverBoard_long)

variable {U V : Type}

private noncomputable def markedWires (mark : U ↪ V) (t : V) : Bool ⊕ U := by
  classical
  exact if h : ∃ e, mark e = t then .inr (Classical.choose h) else .inl true

private theorem markedWires_apply (mark : U ↪ V) (e : U) :
    markedWires mark (mark e) = .inr e := by
  have present : ∃ d, mark d = mark e := ⟨e, rfl⟩
  unfold markedWires
  rw [dite_eq_left present]
  exact congrArg Sum.inr (mark.injective (Classical.choose_spec present))

private theorem marked_permitted (mark : U ↪ V) (flags : V → Bool) (x : U → Bool) :
    (∀ t, flags t = true → enabled (markedWires mark) x t = true) ↔
      ∀ e, flags (mark e) = true → x e = true := by
  constructor
  · intro all e chosen
    simpa only [enabled, markedWires_apply, Sum.elim_inr] using all (mark e) chosen
  · intro onMarked t chosen
    by_cases present : ∃ e, mark e = t
    · obtain ⟨e, rfl⟩ := present
      simpa only [enabled, markedWires_apply, Sum.elim_inr] using onMarked e chosen
    · simp [enabled, markedWires, present]

/-- Selected marked variables require their input bits, with all other triples always enabled. -/
theorem marked_weight_board {v m : ℕ} {len : Fin m → ℕ}
    (F : Formula v m len) (mark : U ↪ Fin v) (vPos : 0 < v)
    (sat : Satisfiable (sourceCNF F)) (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (w : ↥B → Bool ⊕ U) (q : ℕ),
      v ≤ B.card ∧ B.card ≤ 294*2^h*(v+occurrences len) ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧ 0 < q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ x : U → Bool, FullyEnabled B (enabled w x) ↔
        ∃ α, Satisfies α (sourceCNF F) ∧ ∀ e, α (mark e) = true → x e = true := by
  obtain ⟨α, satα⟩ := sat
  have sourceSat : Satisfiable (sourceCNF F) := ⟨α, satα⟩
  have positive (j : Fin m) : 0 < len j := by
    obtain ⟨a, _⟩ := (source_satisfies F α).mp satα j
    exact Nat.zero_lt_of_lt a.isLt
  obtain ⟨s, hs, switchSize, ⟨K⟩⟩ := switch_exists h hTwo
  let B := trimBoard (coverBoard hs K F) (coverDemand s F)
  let q := budget v len + 3*s*count ∅ F
  have qpos : 0 < q := by
    unfold q budget slots
    omega
  have full : ∀ p, incident B p ↔ coverDemand s F p := trim_full_of_source_sat hs K F sourceSat
  have balanced (i : Fin 3) : (B.image (fun t => t i)).card = q := by
    have same : B.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F positive i
  have size : B.card ≤ 294*2^h*(v+occurrences len) := by
    have switchBound : 6*s+1 ≤ 49*2^h := by
      have powPos : 0 < (2 : ℕ)^h := by positivity
      omega
    have raw : count ∅ F ≤ 6*(v+occurrences len) := PEqualNP.SparseTriples.board_card ∅ F
    calc
      B.card ≤ (coverBoard hs K F).card := Finset.card_le_card (trim_subset _ _)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs K F
      _ ≤ (49*2^h)*(6*(v+occurrences len)) := Nat.mul_le_mul switchBound raw
      _ = _ := by ring
  let marked : U ↪ ↥B := ⟨fun e => tap hs K F (mark e),
    (tap_injective hs K F).comp mark.injective⟩
  have lower : v ≤ B.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective (tap hs K F) (tap_injective hs K F)
  obtain ⟨someFlags, isCover, _⟩ := source_lifts_perfect hs K F α satα
  refine ⟨B, markedWires marked, q, lower, size,
    noShort_trim (coverBoard_long hs K F) (coverDemand s F),
    degree_trim _ _ (coverBoard_degree hs K F), ⟨someFlags, isCover⟩, qpos, balanced,
    fun x => ?_⟩
  constructor
  · rintro ⟨flags, valid, permitted⟩
    exact ⟨fun i => flags (tap hs K F i),
      perfect_reads_source_of_sat hs K F sourceSat flags valid,
      (marked_permitted marked flags x).mp permitted⟩
  · rintro ⟨Y, satY, permits⟩
    obtain ⟨flags, valid, reads⟩ := source_lifts_perfect hs K F Y satY
    refine ⟨flags, valid, (marked_permitted marked flags x).mpr (fun e chosen => ?_)⟩
    exact permits e ((reads (mark e)).symm.trans chosen)

end PEqualNP.ResolutionCover.BinaryWeights
