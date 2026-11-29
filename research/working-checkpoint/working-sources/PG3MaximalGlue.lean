namespace PnpResearch.PG3Maximal

open PnpResearch.PG3MaskCounts

def decodeMask (mask : ℕ) : Finset Label :=
  Finset.univ.filter (fun p : Label => mask.testBit p.val)

@[simp] theorem mem_decodeMask (mask : ℕ) (p : Label) :
    p ∈ decodeMask mask ↔ mask.testBit p.val = true := by
  simp [decodeMask]

private theorem encode_bit (f : Label → Bool) (p : Label) :
    (encode f).testBit p.val = f p := by
  change (BitVec.ofBoolListLE (List.ofFn f)).getLsbD p.val = f p
  simp [List.getD_eq_getElem?_getD, p.isLt]

private theorem encode_lt (f : Label → Bool) : encode f < 2^13 := by
  simpa [encode] using (BitVec.ofBoolListLE (List.ofFn f)).isLt

private theorem decode_encode (S : Finset Label) :
    decodeMask (encode fun p => decide (p ∈ S)) = S := by
  ext p
  simp [encode_bit]

private theorem decodeMask_inj {s t : ℕ} (hs : s < 2^13) (ht : t < 2^13)
    (same : decodeMask s = decodeMask t) : s = t := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small : j < 13
  · have equiv : (s.testBit j = true ↔ t.testBit j = true) := by
      simpa only [mem_decodeMask] using
        (show (⟨j, small⟩ : Label) ∈ decodeMask s ↔ (⟨j, small⟩ : Label) ∈ decodeMask t by
          rw [same])
    cases hs' : s.testBit j <;> cases ht' : t.testBit j <;> simp_all
  · have pow := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 13 ≤ j by omega)
    rw [Nat.testBit_lt_two_pow (hs.trans_le pow), Nat.testBit_lt_two_pow (ht.trans_le pow)]

private theorem decode_and (s t : ℕ) :
    decodeMask (s &&& t) = decodeMask s ∩ decodeMask t := by
  ext p
  simp [Nat.testBit_and]

private theorem decode_zero : decodeMask 0 = ∅ := by
  ext p
  simp

private theorem and_zero_iff_disjoint (s t : ℕ) (ht : t < 2^13) :
    s &&& t = 0 ↔ Disjoint (decodeMask s) (decodeMask t) := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← decode_and, ← decode_zero]
  exact ⟨congrArg decodeMask, decodeMask_inj (Nat.and_lt_two_pow _ ht) (by decide)⟩

private theorem subset_iff_and (s t : ℕ) (hs : s < 2^13) (ht : t < 2^13) :
    (s &&& t == s) = true ↔ decodeMask s ⊆ decodeMask t := by
  rw [beq_iff_eq, ← Finset.inter_eq_left, ← decode_and]
  exact ⟨congrArg decodeMask, decodeMask_inj (Nat.and_lt_two_pow _ ht) hs⟩

private theorem lineMask_lt (l : Label) : lineMasks l < 2^13 := by
  rw [lineMasks_eq_encode]
  apply encode_lt

private theorem pointMask_lt (p : Label) : pointMasks p < 2^13 := by
  rw [pointMasks_eq_encode]
  apply encode_lt

private theorem mem_lineMask (p l : Label) :
    p ∈ decodeMask (lineMasks l) ↔ incident p l := by
  rw [lineMasks_eq_encode]
  simp [encode_bit]

private theorem mem_pointMask (p l : Label) :
    l ∈ decodeMask (pointMasks p) ↔ incident p l := by
  rw [pointMasks_eq_encode]
  simp [encode_bit]

theorem decode_available_lines (s : ℕ) :
    decodeMask (available lineMasks s) = avoidingLines (decodeMask s) := by
  ext l
  rw [mem_decodeMask, available, encode_bit, beq_iff_eq,
    and_zero_iff_disjoint _ _ (lineMask_lt l), Finset.disjoint_left, mem_avoidingLines]
  simp only [mem_lineMask]

theorem decode_available_points (s : ℕ) :
    decodeMask (available pointMasks s) = avoidingPoints (decodeMask s) := by
  ext p
  rw [mem_decodeMask, available, encode_bit, beq_iff_eq,
    and_zero_iff_disjoint _ _ (pointMask_lt p), Finset.disjoint_left, mem_avoidingPoints]
  simp only [mem_pointMask]

theorem closedMask_iff (s : ℕ) (hs : s < 2^13) :
    closedMask s = true ↔ closed (decodeMask s) := by
  unfold closedMask closed
  rw [beq_iff_eq, ← decode_available_lines, ← decode_available_points]
  exact ⟨congrArg decodeMask, decodeMask_inj (encode_lt _) hs⟩

theorem mem_closedMasks_iff (s : ℕ) :
    s ∈ closedMasks ↔ s < 2^13 ∧ closed (decodeMask s) := by
  simp only [closedMasks, List.mem_filter, List.mem_range]
  exact ⟨fun ⟨h, b⟩ => ⟨h, (closedMask_iff s h).mp b⟩,
    fun ⟨h, c⟩ => ⟨h, (closedMask_iff s h).mpr c⟩⟩

def maskTest (s : ℕ) : Assignment :=
  let l := available lineMasks s
  Fin.append (fun p : Label => s.testBit p.val) (fun i : Label => l.testBit i.val)

theorem maskTest_eq (s : ℕ) :
    maskTest s = assignment (decodeMask s) (avoidingLines (decodeMask s)) := by
  rw [← decode_available_lines]
  funext i
  refine Fin.addCases (m := 13) (n := 13) (motive := fun i =>
    maskTest s i = assignment (decodeMask s) (decodeMask (available lineMasks s)) i) ?_ ?_ i
  · intro p
    simp [maskTest, assignment]
  · intro l
    simp [maskTest, assignment]

theorem maskTest_inj {s t : ℕ} (hs : s < 2^13) (ht : t < 2^13)
    (same : maskTest s = maskTest t) : s = t := by
  rw [maskTest_eq, maskTest_eq] at same
  apply decodeMask_inj hs ht
  ext p
  rw [← assignment_point_true (decodeMask s) (avoidingLines (decodeMask s)),
    ← assignment_point_true (decodeMask t) (avoidingLines (decodeMask t))]
  exact Iff.of_eq (congrArg (fun x : Assignment => x (Fin.castAdd 13 p) = true) same)

/-- The masks are closed exactly when their tests occur in the maximal negative family. -/
theorem reject_closedMasks_iff (f : Assignment → Bool) :
    (∀ s ∈ closedMasks, f (maskTest s) = false) ↔
      (∀ P, closed P → f (assignment P (avoidingLines P)) = false) := by
  constructor
  · intro maskTests P h
    let s := encode (fun p : Label => decide (p ∈ P))
    have decodes : decodeMask s = P := decode_encode P
    have mem : s ∈ closedMasks :=
      (mem_closedMasks_iff s).mpr ⟨encode_lt _, decodes ▸ h⟩
    simpa [maskTest_eq, decodes] using maskTests s mem
  · intro tests s hs
    rw [maskTest_eq]
    exact tests _ ((mem_closedMasks_iff s).mp hs).2

theorem computes_iff_mask_tests (f : Assignment → Bool)
    (mono : ∀ x y : Assignment, (∀ i, x i = true → y i = true) →
      f x = true → f y = true) :
    (∀ x, f x = edgeFunction x) ↔
      (∀ p l, incident p l → f (assignment {p} {l}) = true) ∧
      (∀ s ∈ closedMasks, f (maskTest s) = false) := by
  rw [reject_closedMasks_iff]
  exact computes_iff_tests f mono

def degenerate (P : Finset Label) : Prop :=
  (∃ l : Label, ∀ p ∈ P, incident p l) ∨
    (∃ p : Label, ∀ l ∈ avoidingLines P, incident p l)

theorem degenerateMask_iff (s : ℕ) (hs : s < 2^13) :
    degenerateMask s = true ↔ degenerate (decodeMask s) := by
  have onLine (l : Label) :
      subsetMask s (lineMasks l) = true ↔ ∀ p ∈ decodeMask s, incident p l := by
    rw [subsetMask, subset_iff_and _ _ hs (lineMask_lt l)]
    exact forall_congr' (fun p => imp_congr_right fun _ => mem_lineMask p l)
  have throughPoint (p : Label) : subsetMask (available lineMasks s) (pointMasks p) = true ↔
      ∀ l ∈ avoidingLines (decodeMask s), incident p l := by
    rw [subsetMask, subset_iff_and _ _ (encode_lt _) (pointMask_lt p), decode_available_lines]
    exact forall_congr' (fun l => imp_congr_right fun _ => mem_pointMask p l)
  simp only [degenerateMask, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    degenerate, onLine, throughPoint]

/-- The degenerate masks are exactly the negative cases in the degenerate-only promise. -/
theorem reject_degenerateMasks_iff (f : Assignment → Bool) :
    (∀ s ∈ degenerateMasks, f (maskTest s) = false) ↔
      (∀ P, (∀ p ∉ P, ∃ l ∈ avoidingLines P, incident p l) →
        degenerate P → f (assignment P (avoidingLines P)) = false) := by
  constructor
  · intro tests P maximal shape
    let s := encode (fun p : Label => decide (p ∈ P))
    have decodes : decodeMask s = P := decode_encode P
    have bound : s < 2^13 := encode_lt _
    have mem : s ∈ degenerateMasks := by
      refine List.mem_filter.mpr ⟨(mem_closedMasks_iff s).mpr ⟨bound, ?_⟩,
        (degenerateMask_iff s bound).mpr ?_⟩
      · rw [decodes]
        exact (closed_iff_maximal P).mpr maximal
      · simpa only [decodes] using shape
    simpa [maskTest_eq, decodes] using tests s mem
  · intro tests s mem
    obtain ⟨a, b⟩ := List.mem_filter.mp mem
    obtain ⟨bound, closedSet⟩ := (mem_closedMasks_iff s).mp a
    rw [maskTest_eq]
    exact tests _ ((closed_iff_maximal _).mp closedSet) ((degenerateMask_iff s bound).mp b)

theorem incidentPair_count :
    ((Finset.univ : Finset (Label × Label)).filter
      (fun pair => incident pair.1 pair.2)).card = 52 := by
  decide +kernel

end PnpResearch.PG3Maximal
