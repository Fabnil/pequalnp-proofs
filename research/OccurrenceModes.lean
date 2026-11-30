import CliqueGap

/-!
# Whole-switch readouts of marked CNF slots

Each slot has two old cycle rows in its left fiber. The last row of that fiber
controls an internal switch whose entire phase reads the slot's bit.
-/

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.Outside.L_meta_61145 (Switch NoShort Gadget Position LocalTriple EncTag chosen chosen_subset
  occurs degree rowAt rowAt_label piece piece_low piece_bound ownPort_range targetPort previous
  boardOf encodeEmb encodeTag mark readBoard all_covers concreteCover Old BoardValid diagonal
  taggedMix read_map mix_read)
open PEqualNP.SparseTriples (Formula Slot cycleTrip owner slots)
open PEqualNP.SparseDegree (count width enum E menu leftEmbed encodeTrip toIndex fromIndex)
open PEqualNP.ResolutionCover.HighGirth (phase girthLift mem_girthLift_piece mem_girthLift_diag
  girthLift_subset lift_vertex_exact coverBoard coverDemand coverBoard_card coverBoard_long coverBoard_degree)
open PEqualNP.ResolutionCover.Polytope (point weightedScore)
open PEqualNP.ResolutionCover.BinaryWeights (oneTwoProbe enabled)
open scoped BigOperators

variable {v m h s : ℕ} {len : Fin m → ℕ}

noncomputable def occurrenceBoard (hs : 0 < s) (K : Switch h s) (F : Formula v m len) :
    Finset Triple := trimBoard (coverBoard hs K F) (coverDemand s F)

noncomputable def occurrenceCoverSize (s : ℕ) (F : Formula v m len) : ℕ :=
  3 * s * count ∅ F + 2 * slots v len

private noncomputable def slotLeft (u : Slot v len) : Fin (width v len) :=
  leftEmbed v len (.inl u)

private noncomputable def slotIndex (F : Formula v m len) (u : Slot v len) (b : Bool) :
    Fin (count ∅ F) :=
  (enum ∅ F).symm ⟨cycleTrip F u b,
    PEqualNP.SparseTriples.mem_board.mpr (Or.inl ⟨u,b,rfl⟩)⟩

private theorem slotIndex_row (F : Formula v m len) (u : Slot v len) (b : Bool) :
    (enum ∅ F (slotIndex F u b)).val = cycleTrip F u b := by
  simp [slotIndex]

private theorem slotIndex_injective (F : Formula v m len) (u : Slot v len) :
    Function.Injective (slotIndex F u) := by
  intro a b same
  have eq := congrArg (fun i => (enum ∅ F i).val) same
  rw [slotIndex_row, slotIndex_row] at eq
  have neg := congrArg (fun t : PEqualNP.SparseTriples.Triple v len => t.2.2.2) eq
  cases a <;> cases b <;> simp_all [cycleTrip]

private theorem slotIndex_left (F : Formula v m len) (u : Slot v len) (b : Bool) :
    E ∅ F (slotIndex F u b) 0 = slotLeft u := by
  change leftEmbed v len (enum ∅ F (slotIndex F u b)).val.1 = _
  rw [slotIndex_row]
  rfl

private theorem slot_row (F : Formula v m len) (u : Slot v len) (r : Fin (count ∅ F))
    (onLeft : E ∅ F r 0 = slotLeft u) :
    ∃ b : Bool, (enum ∅ F r).val = cycleTrip F u b := by
  change leftEmbed v len (enum ∅ F r).val.1 = leftEmbed v len (.inl u) at onLeft
  have same := (leftEmbed v len).injective onLeft
  rcases PEqualNP.SparseTriples.mem_board.mp (enum ∅ F r).property with
    ⟨p,b,row⟩ | ⟨i,z,y,_,row⟩ | ⟨j,a,b,y,_,row⟩
  · rw [row] at same
    have e : p = u := Sum.inl.inj same
    exact ⟨b, e ▸ row⟩
  · rw [row] at same
    simp [PEqualNP.SparseTriples.pinTrip, PEqualNP.SparseTriples.pinPort] at same
  · rw [row] at same
    simp [PEqualNP.SparseTriples.clauseTrip, PEqualNP.SparseTriples.clausePort] at same

private theorem slot_degree (F : Formula v m len) (u : Slot v len) :
    degree (E ∅ F) 0 (slotLeft u) = 2 := by
  classical
  have fiber : occurs (E ∅ F) 0 (slotLeft u) = (Finset.univ : Finset Bool).image (slotIndex F u) := by
    ext r
    constructor
    · intro hr
      obtain ⟨b, row⟩ := slot_row F u r (Finset.mem_filter.mp hr).2
      have eq : slotIndex F u b = r := (enum ∅ F).injective
        (Subtype.ext ((slotIndex_row F u b).trans row.symm))
      exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,eq⟩
    · rintro hr
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,slotIndex_left F u b⟩
  change (occurs (E ∅ F) 0 (slotLeft u)).card = 2
  rw [fiber, Finset.card_image_of_injective _ (slotIndex_injective F u)]
  simp

private noncomputable def slotPos (F : Formula v m len) (u : Slot v len) :
    Position (E ∅ F) 0 :=
  ⟨slotLeft u, ⟨1, by rw [slot_degree F u]; decide⟩⟩

noncomputable def occurrenceGadget (F : Formula v m len) (u : Slot v len) : Gadget (E ∅ F) :=
  ⟨0, slotPos F u⟩

theorem occurrenceGadget_injective (F : Formula v m len) :
    Function.Injective (occurrenceGadget F) := by
  intro u w eq
  have same := congrArg (fun p : Gadget (E ∅ F) => p.2.1) eq
  exact Sum.inl.inj ((leftEmbed v len).injective same)

private theorem slot_last_row (F : Formula v m len) (u : Slot v len) :
    ∃ b : Bool, (enum ∅ F (rowAt (E ∅ F) 0 (slotPos F u))).val = cycleTrip F u b :=
  slot_row F u _ (rowAt_label (E ∅ F) 0 (slotPos F u))

noncomputable def occurrencePolarity (F : Formula v m len) (u : Slot v len) : Bool :=
  Classical.choose (slot_last_row F u)

private theorem last_row_read (F : Formula v m len) (u : Slot v len) :
    (enum ∅ F (rowAt (E ∅ F) 0 (slotPos F u))).val = cycleTrip F u (occurrencePolarity F u) :=
  Classical.choose_spec (slot_last_row F u)

private theorem occurrence_last_phase (F : Formula v m len) (u : Slot v len)
    (R : Finset (Fin (count ∅ F))) :
    phase (E ∅ F) R (occurrenceGadget F u) = decide (rowAt (E ∅ F) 0 (slotPos F u) ∈ R) := by
  classical
  let a : Fin (degree (E ∅ F) 0 (slotLeft u)) := (slotPos F u).2
  change decide (0 < PEqualNP.Outside.L_meta_61145.Chain.Tail
    (mark (E ∅ F) 0 (slotLeft u) R) a.castSucc) = _
  have last : a.succ = Fin.last (degree (E ∅ F) 0 (slotLeft u)) := by
    apply Fin.ext
    change 2 = degree (E ∅ F) 0 (slotLeft u)
    exact (slot_degree F u).symm
  rw [PEqualNP.Outside.L_meta_61145.Chain.tail_step, last,
    PEqualNP.Outside.L_meta_61145.Chain.tail_last, Nat.add_zero]
  change decide (0 < PEqualNP.Outside.L_meta_61145.Chain.bit
    (decide (rowAt (E ∅ F) 0 (slotPos F u) ∈ R))) = _
  cases decide (rowAt (E ∅ F) 0 (slotPos F u) ∈ R) <;> rfl

theorem occurrence_phase_of_selected (F : Formula v m len) (u : Slot v len)
    {a : Fin v → Bool}
    (sat : PEqualNP.SparseTriples.Satisfies ∅ F (fun _ => false) a) :
    phase (E ∅ F) (toIndex ∅ F (PEqualNP.SparseTriples.selected F sat)) (occurrenceGadget F u) =
      (a (owner F u) == occurrencePolarity F u) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [occurrence_last_phase, decide_eq_true_eq, PEqualNP.SparseDegree.mem_toIndex, last_row_read,
    PEqualNP.SparseTriples.selected_cycle_mem, beq_iff_eq]
  exact eq_comm

/-- Both phases of the last switch survive trimming because its ports are internal. -/
theorem occurrence_piece_kept (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    (u : Slot v len) (t : LocalTriple K) :
    piece hs K (occurrenceGadget F u) t ∈ occurrenceBoard hs K F := by
  classical
  apply mem_trimBoard.mpr
  refine ⟨Finset.mem_map.mpr ⟨Sum.inl (occurrenceGadget F u,t),Finset.mem_univ _,rfl⟩, ?_⟩
  intro i
  refine Or.inr ⟨?_, piece_bound hs K (occurrenceGadget F u) t i⟩
  change width v len ≤ piece hs K (occurrenceGadget F u) t i
  by_cases low : piece hs K (occurrenceGadget F u) t i < width v len + count ∅ F
  · obtain ⟨_, choice⟩ := piece_low hs K (occurrenceGadget F u) t i low
    rcases choice with ⟨_, hit⟩ | ⟨_, hit⟩
    · rw [hit]
      exact (ownPort_range (E ∅ F) 0 (slotPos F u)).1
    · rw [hit]
      change width v len ≤ targetPort (E ∅ F) 0 (slotPos F u)
      have next : (slotPos F u).2.val ≠ 0 := by
        change (1 : ℕ) ≠ 0
        decide
      rw [targetPort, ite_eq_right next]
      exact (ownPort_range (E ∅ F) 0 (previous (E ∅ F) 0 (slotPos F u))).1
  · omega

theorem occurrence_board_geometry (hs : 0 < s) (K : Switch h s) (F : Formula v m len) :
    NoShort h (occurrenceBoard hs K F) ∧
    (∀ i j, (degreeFiber (occurrenceBoard hs K F) i j).card ≤ 3) ∧
    (occurrenceBoard hs K F).card ≤ (6*s+1)*count ∅ F := by
  exact ⟨noShort_trim (coverBoard_long hs K F) (coverDemand s F),
    degree_trim _ _ (coverBoard_degree hs K F),
    (Finset.card_le_card (trim_subset _ _)).trans_eq (coverBoard_card hs K F)⟩

theorem occurrence_board_cap (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    {T : ℕ} (padding : slots v len ≤ 2*T) :
    (occurrenceBoard hs K F).card ≤ 84*s*T := by
  have base := (occurrence_board_geometry hs K F).2.2
  have old : count ∅ F ≤ 12*T := by
    have cap := PEqualNP.SparseTriples.board_card ∅ F
    change count ∅ F ≤ 6*slots v len at cap
    omega
  calc
    _ ≤ (6*s+1)*(12*T) := base.trans (Nat.mul_le_mul_left _ old)
    _ ≤ (7*s)*(12*T) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem occurrence_cover_cap (hs : 0 < s) (F : Formula v m len) {T : ℕ}
    (padding : slots v len ≤ 2*T) : occurrenceCoverSize s F ≤ 40*s*T := by
  have old : count ∅ F ≤ 12*T := by
    have cap := PEqualNP.SparseTriples.board_card ∅ F
    change count ∅ F ≤ 6*slots v len at cap
    omega
  unfold occurrenceCoverSize
  calc
    _ ≤ (3*s)*(12*T) + 4*T := Nat.add_le_add (Nat.mul_le_mul_left _ old) (by omega)
    _ ≤ (3*s)*(12*T) + (4*s)*T := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    _ = _ := by ring

private theorem indexedSat (F : Formula v m len) {a : Fin v → Bool}
    (sat : Satisfies a (sourceCNF F)) :
    PEqualNP.SparseTriples.Satisfies ∅ F (fun _ => false) a :=
  ⟨by simp, (source_satisfies F a).mp sat⟩

private noncomputable def coverIndices (F : Formula v m len) {a : Fin v → Bool}
    (sat : Satisfies a (sourceCNF F)) : Finset (Fin (count ∅ F)) :=
  toIndex ∅ F (PEqualNP.SparseTriples.selected F (indexedSat F sat))

private theorem indexedCover (F : Formula v m len) {a : Fin v → Bool}
    (sat : Satisfies a (sourceCNF F)) :
    Old (E ∅ F) (menu (len := len) (fun _ : Fin v => false)) (coverIndices F sat) := by
  have solves := PEqualNP.SparseTriples.selected_solves F (indexedSat F sat)
  apply (PEqualNP.SparseDegree.old_iff ∅ F (fun _ => false) _).mpr
  unfold coverIndices
  rw [PEqualNP.SparseDegree.from_to ∅ F _ solves.1]
  exact solves.2.1

private noncomputable def canonicalRows (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    {a : Fin v → Bool} (sat : Satisfies a (sourceCNF F)) : Finset Triple :=
  girthLift (E := E ∅ F) hs K (coverIndices F sat)

private theorem canonicalRows_valid (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    {a : Fin v → Bool} (sat : Satisfies a (sourceCNF F)) :
    BoardValid (3*s*count ∅ F) (menu (len := len) (fun _ : Fin v => false))
      (canonicalRows hs K F sat) := by
  classical
  have old := indexedCover F sat
  intro i j
  exact lift_vertex_exact hs K _ (coverIndices F sat) i j (fun t _ => old i t)
    (fun r _ => by rw [old i]; split <;> omega)

private theorem canonicalRows_trimmed (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    {a : Fin v → Bool} (sat : Satisfies a (sourceCNF F)) :
    canonicalRows hs K F sat ⊆ occurrenceBoard hs K F := by
  classical
  intro t ht
  refine mem_trimBoard.mpr ⟨girthLift_subset hs K _ ht,fun i => ?_⟩
  by_contra absent
  have countAt := canonicalRows_valid hs K F sat i (t i)
  change ¬ PEqualNP.Outside.L_meta_61145.IsActive (3*s*count ∅ F)
    (menu (len := len) (fun _ : Fin v => false)) i (t i) at absent
  rw [ite_eq_right absent] at countAt
  have present : t ∈ @Finset.filter Triple (fun a => a i = t i)
      (fun _ => Classical.propDecidable _) (canonicalRows hs K F sat) :=
    (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨ht,rfl⟩
  exact (Finset.notMem_empty t) (Finset.card_eq_zero.mp countAt ▸ present)

private theorem canonicalRows_card (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    {a : Fin v → Bool} (sat : Satisfies a (sourceCNF F)) :
    (canonicalRows hs K F sat).card = occurrenceCoverSize s F := by
  classical
  have size := (all_covers (concreteCover (E := E ∅ F) hs K) hs (fun _ => rfl)
    (menu (len := len) (fun _ : Fin v => false))).2 (canonicalRows hs K F sat)
      (girthLift_subset hs K _) (canonicalRows_valid hs K F sat)
  have read : readBoard (width v len) (count ∅ F) (canonicalRows hs K F sat) = coverIndices F sat := by
    unfold canonicalRows girthLift
    rw [read_map _ (fun _ => rfl), mix_read]
  have eqSize : (coverIndices F sat).card = 2*slots v len := by
    have solves := PEqualNP.SparseTriples.selected_solves F (indexedSat F sat)
    have card := PEqualNP.SparseTriples.cover_card solves.2.1
    have mapped : (fromIndex ∅ F (coverIndices F sat)).card = (coverIndices F sat).card :=
      Finset.card_image_of_injective _ (fun x y eq => (enum ∅ F).injective (Subtype.ext eq))
    unfold coverIndices at mapped
    rw [PEqualNP.SparseDegree.from_to ∅ F _ solves.1] at mapped
    exact mapped.symm.trans card
  rw [read, eqSize] at size
  exact size.2

private noncomputable def canonicalFlags (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    {a : Fin v → Bool} (sat : Satisfies a (sourceCNF F)) (t : ↥(occurrenceBoard hs K F)) : Bool :=
  decide (t.val ∈ canonicalRows hs K F sat)

private theorem canonicalFlags_valid (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    {a : Fin v → Bool} (sat : Satisfies a (sourceCNF F)) :
    Satisfies (canonicalFlags hs K F sat) (perfectCNF (occurrenceBoard hs K F)) := by
  classical
  let B := occurrenceBoard hs K F
  let W := canonicalRows hs K F sat
  let f := canonicalFlags hs K F sat
  have support : ∀ p, incident B p ↔ coverDemand s F p :=
    trim_full_of_source_sat hs K F ⟨a,sat⟩
  apply (satisfies_cover_iff f (matchingFiber B) (incident B)).mpr
  intro p
  have same : ((matchingFiber B p).filter (fun t => f t = true)).image Subtype.val =
      W.filter (fun t => t p.1 = p.2) := by
    ext t
    constructor
    · intro ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨fiber, selected⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨of_decide_eq_true selected, mem_matchingFiber.mp fiber⟩
    · intro ht
      obtain ⟨selected, on⟩ := Finset.mem_filter.mp ht
      let u : ↥B := ⟨t, canonicalRows_trimmed hs K F sat selected⟩
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr
        ⟨mem_matchingFiber.mpr on,decide_eq_true selected⟩,rfl⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, same]
  have filterEq : W.filter (fun t => t p.1 = p.2) =
      @Finset.filter Triple (fun t => t p.1=p.2) (fun _ => Classical.propDecidable _) W := by
    ext t
    simp only [Finset.mem_filter]
  rw [filterEq]
  have countAt := canonicalRows_valid hs K F sat p.1 p.2
  exact countAt.trans (if_congr (support p).symm rfl rfl)

private theorem canonicalFlags_read (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    {a : Fin v → Bool} (sat : Satisfies a (sourceCNF F)) (i : Fin v) :
    canonicalFlags hs K F sat (tap hs K F i) = a i := by
  classical
  apply Bool.eq_iff_iff.mpr
  change decide (diagonal (width v len) (slotIndex F (.inl i) true) ∈
    girthLift (E := E ∅ F) hs K (coverIndices F sat)) = true ↔ a i = true
  rw [decide_eq_true_eq, mem_girthLift_diag]
  unfold coverIndices
  rw [PEqualNP.SparseDegree.mem_toIndex, slotIndex_row, PEqualNP.SparseTriples.selected_cycle_mem]
  exact eq_comm

private theorem flags_eq_canonical (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    (flags : ↥(occurrenceBoard hs K F) → Bool) (valid : Satisfies flags (perfectCNF (occurrenceBoard hs K F)))
    (sat : Satisfies (fun i => flags (tap hs K F i)) (sourceCNF F)) :
    flags = canonicalFlags hs K F sat := by
  obtain ⟨f, _, unique⟩ := source_lifts_perfect_unique hs K F _ sat
  exact (unique flags ⟨valid,fun _ => rfl⟩).trans
    (unique _ ⟨canonicalFlags_valid hs K F sat, canonicalFlags_read hs K F sat⟩).symm

theorem occurrence_cover_le_board (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    (possible : Satisfiable (sourceCNF F)) :
    occurrenceCoverSize s F ≤ (occurrenceBoard hs K F).card := by
  obtain ⟨_,sat⟩ := possible
  rw [← canonicalRows_card hs K F sat]
  exact Finset.card_le_card (canonicalRows_trimmed hs K F sat)

theorem occurrence_board_satisfiable (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    (possible : Satisfiable (sourceCNF F)) : Satisfiable (perfectCNF (occurrenceBoard hs K F)) := by
  obtain ⟨_,sat⟩ := possible
  exact ⟨canonicalFlags hs K F sat, canonicalFlags_valid hs K F sat⟩

section marked

variable {I : Type} [Fintype I]

private noncomputable def markedRow (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    (locations : I ↪ Slot v len) : (I × LocalTriple K) ↪ Triple := by
  refine ⟨fun p => piece hs K (occurrenceGadget F (locations p.1)) p.2, ?_⟩
  intro p q eq
  have tags : (Sum.inl (occurrenceGadget F (locations p.1),p.2) : EncTag (E ∅ F) K) =
      Sum.inl (occurrenceGadget F (locations q.1),q.2) :=
    (encodeEmb (E := E ∅ F) hs K).injective eq
  have pair := Sum.inl.inj tags
  exact Prod.ext (locations.injective (occurrenceGadget_injective F (congrArg Prod.fst pair)))
    (congrArg (fun t : Gadget (E ∅ F) × LocalTriple K => t.2) pair)

private noncomputable def expectedBit (K : Switch h s) (F : Formula v m len)
    (locations : I ↪ Slot v len) (p : I × LocalTriple K) : Bool := by
  classical
  exact if p.2.val ∈ K.active then occurrencePolarity F (locations p.1)
    else !(occurrencePolarity F (locations p.1))

omit [Fintype I] in
private theorem mode_eq_expected (K : Switch h s) (F : Formula v m len)
    (locations : I ↪ Slot v len) (p : I × LocalTriple K) (b : Bool) :
    p.2.val ∈ chosen K (b == occurrencePolarity F (locations p.1)) ↔
      b = expectedBit K F locations p := by
  classical
  have passive : p.2.val ∈ K.passive ↔ p.2.val ∉ K.active :=
    ⟨fun left right => Finset.disjoint_left.mp K.disjoint left right,
      fun absent => (Finset.mem_union.mp (K.partition.symm ▸ p.2.property)).resolve_right absent⟩
  by_cases active : p.2.val ∈ K.active
  · cases b <;> cases pol : occurrencePolarity F (locations p.1) <;>
      simp [chosen, expectedBit, active, passive, pol]
  · cases b <;> cases pol : occurrencePolarity F (locations p.1) <;>
      simp [chosen, expectedBit, active, passive, pol]

/-- One fixed literal for each tested row. The other rows always have weight one. -/
noncomputable def occurrenceWires (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    (locations : I ↪ Slot v len) (r : ↥(occurrenceBoard hs K F)) : Bool ⊕ (I × Bool) := by
  classical
  exact if h : ∃ p : I × LocalTriple K, markedRow hs K F locations p = r.val then
    .inr ((Classical.choose h).1, expectedBit K F locations (Classical.choose h))
  else .inl false

private noncomputable def preferredRows (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    (locations : I ↪ Slot v len) (z : I → Bool) : Finset Triple := by
  classical
  exact (Finset.univ.filter (fun p : I × LocalTriple K => z p.1 = expectedBit K F locations p)).map
    (markedRow hs K F locations)

private theorem probe_eq_weights (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    (locations : I ↪ Slot v len) (z : I → Bool) (r : ↥(occurrenceBoard hs K F)) :
    oneTwoProbe (occurrenceWires hs K F locations) (fun p : I × Bool => z p.1 == p.2) r =
      if r.val ∈ preferredRows hs K F locations z then 2 else 1 := by
  classical
  change 1 + (if (occurrenceWires hs K F locations r).elim id
    (fun p : I × Bool => z p.1 == p.2) then (1 : ℝ) else 0) = _
  unfold occurrenceWires
  by_cases marked : ∃ p : I × LocalTriple K, markedRow hs K F locations p = r.val
  · rw [dite_eq_left marked]
    let p := Classical.choose marked
    have eq : markedRow hs K F locations p = r.val := Classical.choose_spec marked
    have tested : r.val ∈ preferredRows hs K F locations z ↔
        z p.1 = expectedBit K F locations p := by
      rw [← eq]
      unfold preferredRows
      simp only [Finset.mem_map', Finset.mem_filter, Finset.mem_univ, true_and]
    change 1 + (if (z p.1 == expectedBit K F locations p) then 1 else 0) = _
    by_cases same : z p.1 = expectedBit K F locations p
    · have hit := tested.mpr same
      have yes : (z p.1 == expectedBit K F locations p) = true := beq_iff_eq.mpr same
      norm_num [yes, hit]
    · have miss : r.val ∉ preferredRows hs K F locations z := fun hit => same (tested.mp hit)
      have no : ¬ (z p.1 == expectedBit K F locations p) = true := fun yes => same (beq_iff_eq.mp yes)
      simp [no, miss]
  · rw [dite_eq_right marked]
    have miss : r.val ∉ preferredRows hs K F locations z := by
      intro hit
      obtain ⟨p,_,eq⟩ := Finset.mem_map.mp hit
      exact marked ⟨p,eq⟩
    simp [miss]

theorem occurrence_bonus_le_board (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    (locations : I ↪ Slot v len) : s * Fintype.card I ≤ (occurrenceBoard hs K F).card := by
  classical
  have contained : (Finset.univ.map (markedRow hs K F locations)) ⊆ occurrenceBoard hs K F := by
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp ht
    exact occurrence_piece_kept hs K F (locations p.1) p.2
  have cards := Finset.card_le_card contained
  rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, K.card_board] at cards
  calc
    _ ≤ (2*s)*Fintype.card I := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by simpa only [Nat.mul_comm] using cards

omit [Fintype I] in
private theorem phase_count (K : Switch h s) (F : Formula v m len)
    (locations : I ↪ Slot v len) (i : I) (b : Bool) :
    ((Finset.univ : Finset (LocalTriple K)).filter
      (fun u => b = expectedBit K F locations (i,u))).card = s := by
  classical
  let localSet := (Finset.univ : Finset (LocalTriple K)).filter
    (fun u => b = expectedBit K F locations (i,u))
  have underlying : localSet.image Subtype.val = chosen K (b == occurrencePolarity F (locations i)) := by
    ext t
    constructor
    · intro ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      exact (mode_eq_expected K F locations (i,u) b).mpr (Finset.mem_filter.mp hu).2
    · intro ht
      let u : LocalTriple K := ⟨t, chosen_subset K _ ht⟩
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(mode_eq_expected K F locations (i,u) b).mp ht⟩,rfl⟩
  change localSet.card = s
  rw [← Finset.card_image_of_injective localSet Subtype.val_injective, underlying]
  cases (b == occurrencePolarity F (locations i))
  · exact K.card_passive
  · exact K.card_active

omit [Fintype I] in
private theorem markedRow_selected (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    (locations : I ↪ Slot v len) {a : Fin v → Bool} (sat : Satisfies a (sourceCNF F))
    (p : I × LocalTriple K) :
    markedRow hs K F locations p ∈ canonicalRows hs K F sat ↔
      a (owner F (locations p.1)) = expectedBit K F locations p := by
  change piece hs K _ p.2 ∈ girthLift (E := E ∅ F) hs K (coverIndices F sat) ↔ _
  rw [mem_girthLift_piece]
  unfold coverIndices
  rw [occurrence_phase_of_selected]
  exact mode_eq_expected K F locations p _

private theorem marked_agreement_card (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    (locations : I ↪ Slot v len) (z : I → Bool) {a : Fin v → Bool}
    (sat : Satisfies a (sourceCNF F)) :
    (preferredRows hs K F locations z ∩ canonicalRows hs K F sat).card =
      s * (Finset.univ.filter (fun i => a (owner F (locations i)) = z i)).card := by
  classical
  let keep (p : I × LocalTriple K) := z p.1 = expectedBit K F locations p
  let fits (p : I × LocalTriple K) := a (owner F (locations p.1)) = expectedBit K F locations p
  have splitRows : preferredRows hs K F locations z ∩ canonicalRows hs K F sat =
      (Finset.univ.filter (fun p => keep p ∧ fits p)).map (markedRow hs K F locations) := by
    ext t
    constructor
    · intro ht
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp ht).1
      exact Finset.mem_map.mpr ⟨p,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2,
          (markedRow_selected hs K F locations sat p).mp (Finset.mem_inter.mp ht).2⟩,rfl⟩
    · intro ht
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp ht
      have both := (Finset.mem_filter.mp hp).2
      exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨p,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,both.1⟩,rfl⟩,(markedRow_selected hs K F locations sat p).mpr both.2⟩
  rw [splitRows, Finset.card_map, Finset.card_filter, Fintype.sum_prod_type, Finset.card_filter,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have row :
      (∑ u : LocalTriple K, if keep (i,u) ∧ fits (i,u) then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun u : LocalTriple K => keep (i,u) ∧ fits (i,u))).card :=
    (Finset.card_filter ..).symm
  rw [row]
  by_cases good : a (owner F (locations i)) = z i
  · rw [ite_eq_left good, Nat.mul_one]
    simpa only [keep, fits, good, and_self] using phase_count K F locations i (z i)
  · rw [ite_eq_right good, Nat.mul_zero]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have both := (Finset.mem_filter.mp hu).2
    exact good (both.2.trans both.1.symm)

private theorem score_of_flags_mask (B W H : Finset Triple) (sub : W ⊆ B) :
    weightedScore (fun t : ↥B => if t.val ∈ H then (2 : ℝ) else 1)
      (point (fun t : ↥B => decide (t.val ∈ W))) = W.card + ((H ∩ W).card : ℝ) := by
  classical
  let seen := (Finset.univ : Finset ↥B).filter (fun t => t.val ∈ W)
  let val : ↥B ↪ Triple := ⟨Subtype.val,Subtype.val_injective⟩
  have rows : seen.map val = W := by
    ext t
    constructor
    · intro ht
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ht
      exact (Finset.mem_filter.mp hu).2
    · intro ht
      exact Finset.mem_map.mpr ⟨⟨t,sub ht⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩
  unfold weightedScore
  calc
    _ = ∑ t ∈ seen, (if t.val ∈ H then (2 : ℝ) else 1) := by
      unfold seen
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t.val ∈ W <;> simp [point, ht]
    _ = ∑ t ∈ W, (if t ∈ H then (2 : ℝ) else 1) := by
      rw [← rows, Finset.sum_map]
      rfl
    _ = ∑ t ∈ W, (1 + if t ∈ H then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases tt : t ∈ H <;> norm_num [tt]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      have same : W.filter (fun t => t ∈ H) = H ∩ W := by
        ext t
        simp [and_comm]
      rw [same]
      simp

set_option maxHeartbeats 900000 in
/-- The chosen phase contributes one extra unit per switch row precisely when
the source assignment agrees with the requested bit at that slot. -/
theorem occurrence_agreement_score (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    (possible : Satisfiable (sourceCNF F)) (locations : I ↪ Slot v len) (z : I → Bool)
    (flags : ↥(occurrenceBoard hs K F) → Bool) (valid : Satisfies flags (perfectCNF (occurrenceBoard hs K F))) :
    weightedScore (oneTwoProbe (occurrenceWires hs K F locations) (fun p : I × Bool => z p.1 == p.2))
      (point flags) =
      (occurrenceCoverSize s F : ℝ) + (s : ℝ) *
        ((Finset.univ.filter (fun i => flags (tap hs K F (owner F (locations i))) = z i)).card : ℝ) := by
  classical
  let B := occurrenceBoard hs K F
  let a := fun i => flags (tap hs K F i)
  have sat : Satisfies a (sourceCNF F) := perfect_reads_source_of_sat hs K F possible flags valid
  let W := canonicalRows hs K F sat
  let H := preferredRows hs K F locations z
  let w : ↥B → ℝ := oneTwoProbe (occurrenceWires hs K F locations) (fun p : I × Bool => z p.1 == p.2)
  let w' : ↥B → ℝ := fun r => if r.val ∈ H then 2 else 1
  let f : ↥B → Bool := canonicalFlags hs K F sat
  have same : flags = f := flags_eq_canonical hs K F flags valid sat
  have weights : w = w' := funext (probe_eq_weights hs K F locations z)
  have covered : W.card = occurrenceCoverSize s F := canonicalRows_card hs K F sat
  have bonus : (H ∩ W).card = s * (Finset.univ.filter (fun i => a (owner F (locations i)) = z i)).card :=
    marked_agreement_card hs K F locations z sat
  change weightedScore w (point flags) = _
  calc
    weightedScore w (point flags) = weightedScore w' (point f) :=
      congrArg₂ weightedScore weights (congrArg point same)
    _ = (W.card : ℝ) + ((H ∩ W).card : ℝ) :=
      score_of_flags_mask B W H (canonicalRows_trimmed hs K F sat)
    _ = _ := by
      simpa only [Nat.cast_mul, a] using
        congrArg₂ (fun x y : ℕ => (x : ℝ) + (y : ℝ)) covered bonus

/-- The probe weights for all query words have the same total. Each marked
switch contributes exactly s rows of weight two. -/
theorem occurrence_probe_total (hs : 0 < s) (K : Switch h s) (F : Formula v m len)
    (locations : I ↪ Slot v len) (z : I → Bool) :
    (∑ t, oneTwoProbe (occurrenceWires hs K F locations) (fun p : I × Bool => z p.1 == p.2) t) =
      ((occurrenceBoard hs K F).card : ℝ) + (s : ℝ) * Fintype.card I := by
  classical
  let B := occurrenceBoard hs K F
  let H := preferredRows hs K F locations z
  have subset : H ⊆ B := by
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp ht
    exact occurrence_piece_kept hs K F (locations p.1) p.2
  have count : H.card = s*Fintype.card I := by
    change (preferredRows hs K F locations z).card = _
    unfold preferredRows
    rw [Finset.card_map, Finset.card_filter, Fintype.sum_prod_type]
    calc
      _ = ∑ i : I, s := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.card_filter, phase_count K F locations i (z i)]
      _ = _ := by simp [Nat.mul_comm]
  let w : ↥B → ℝ := fun t => if t.val ∈ H then 2 else 1
  have identity := score_of_flags_mask B B H (fun _ hit => hit)
  rw [Finset.inter_eq_left.mpr subset, count] at identity
  calc
    _ = weightedScore w (point (fun t : ↥B => decide (t.val ∈ B))) := by
      unfold weightedScore
      apply Finset.sum_congr rfl
      intro t _
      rw [probe_eq_weights hs K F locations z t]
      simp [w, H, point, t.property]
    _ = _ := by simpa only [Nat.cast_mul] using identity

end marked

end PEqualNP.ResolutionCover.PerfectCover
