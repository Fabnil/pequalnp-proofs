import PEqualNP.Defs
import PEqualNP.MetaComplexity.Helpers.LineDegTest
import PG3MaximalMaskCounts

namespace PnpResearch.PG3Maximal

abbrev Label := Fin 13
abbrev Assignment := Fin 26 → Bool

abbrev incident (p l : Label) : Prop := p = l ∨ p = l + 1 ∨ p = l + 3 ∨ p = l + 9

def avoidingLines (P : Finset Label) : Finset Label :=
  Finset.univ.filter fun l => ∀ p ∈ P, ¬incident p l

def avoidingPoints (L : Finset Label) : Finset Label :=
  Finset.univ.filter fun p => ∀ l ∈ L, ¬incident p l

def assignment (P L : Finset Label) : Assignment :=
  Fin.append (fun p : Label => decide (p ∈ P)) (fun l : Label => decide (l ∈ L))

def closed (P : Finset Label) : Prop := avoidingPoints (avoidingLines P) = P

def edgeFunction (x : Assignment) : Bool :=
  decide (∃ p l : Label, incident p l ∧ x (Fin.castAdd 13 p) = true ∧ x (Fin.natAdd 13 l) = true)

theorem mem_avoidingLines {P : Finset Label} {l : Label} :
    l ∈ avoidingLines P ↔ ∀ p ∈ P, ¬incident p l := by
  simp [avoidingLines]

theorem mem_avoidingPoints {L : Finset Label} {p : Label} :
    p ∈ avoidingPoints L ↔ ∀ l ∈ L, ¬incident p l := by
  simp [avoidingPoints]

theorem assignment_point_true (P L : Finset Label) (p : Label) :
    assignment P L (Fin.castAdd 13 p) = true ↔ p ∈ P := by
  simp [assignment]

theorem assignment_line_true (P L : Finset Label) (l : Label) :
    assignment P L (Fin.natAdd 13 l) = true ↔ l ∈ L := by
  simp only [assignment, Fin.append_right, decide_eq_true_eq]

theorem subset_closure (P : Finset Label) : P ⊆ avoidingPoints (avoidingLines P) := by
  intro p hp
  exact mem_avoidingPoints.mpr fun l hl => mem_avoidingLines.mp hl p hp

theorem avoidingLines_closure (P : Finset Label) :
    avoidingLines (avoidingPoints (avoidingLines P)) = avoidingLines P := by
  ext l
  constructor
  · intro used
    exact mem_avoidingLines.mpr fun p hp => mem_avoidingLines.mp used p (subset_closure P hp)
  · intro initial
    exact mem_avoidingLines.mpr fun p hp => mem_avoidingPoints.mp hp l initial

theorem closure_closed (P : Finset Label) : closed (avoidingPoints (avoidingLines P)) := by
  unfold closed
  rw [avoidingLines_closure]

theorem closed_iff_maximal (P : Finset Label) :
    closed P ↔ ∀ p ∉ P, ∃ l ∈ avoidingLines P, incident p l := by
  classical
  constructor
  · intro h p omitted
    by_contra! avoid
    have added : p ∈ avoidingPoints (avoidingLines P) :=
      mem_avoidingPoints.mpr (by simpa [incident] using avoid)
    exact omitted (h ▸ added)
  · intro maximal
    apply Finset.Subset.antisymm _ (subset_closure P)
    intro p available
    by_contra omitted
    obtain ⟨l, hl, edge⟩ := maximal p omitted
    exact mem_avoidingPoints.mp available l hl edge

theorem edgeFunction_assignment_eq_false {P L : Finset Label} (h : L ⊆ avoidingLines P) :
    edgeFunction (assignment P L) = false := by
  apply decide_eq_false_iff_not.mpr
  rintro ⟨p, l, edge, hp, hl⟩
  exact mem_avoidingLines.mp (h ((assignment_line_true P L l).mp hl))
    p ((assignment_point_true P L p).mp hp) edge

theorem edgeFunction_pair_eq_true {p l : Label} (h : incident p l) :
    edgeFunction (assignment {p} {l}) = true := by
  exact decide_eq_true ⟨p, l, h, (assignment_point_true {p} {l} p).mpr (Finset.mem_singleton_self p),
    (assignment_line_true {p} {l} l).mpr (Finset.mem_singleton_self l)⟩

/-- Every negative input is contained in a closed point-line rectangle with no incidence. -/
theorem below_closed_of_false (x : Assignment) (negative : edgeFunction x = false) :
    ∃ P : Finset Label, closed P ∧
      ∀ i, x i = true → assignment P (avoidingLines P) i = true := by
  let P : Finset Label := Finset.univ.filter fun p => x (Fin.castAdd 13 p) = true
  let L : Finset Label := Finset.univ.filter fun l => x (Fin.natAdd 13 l) = true
  have noEdge : ¬ ∃ p l : Label, incident p l ∧
      x (Fin.castAdd 13 p) = true ∧ x (Fin.natAdd 13 l) = true :=
    decide_eq_false_iff_not.mp negative
  have noHit : L ⊆ avoidingLines P := by
    intro l hl
    apply mem_avoidingLines.mpr
    intro p hp edge
    exact noEdge ⟨p, l, edge, (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hl).2⟩
  let Q := avoidingPoints (avoidingLines P)
  refine ⟨Q, closure_closed P, ?_⟩
  intro i
  refine Fin.addCases (m := 13) (n := 13)
    (motive := fun j => x j = true → assignment Q (avoidingLines Q) j = true) ?_ ?_ i
  · intro p on
    have selected : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, on⟩
    exact (assignment_point_true Q (avoidingLines Q) p).mpr (subset_closure P selected)
  · intro l on
    have selected : l ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, on⟩
    exact (assignment_line_true Q (avoidingLines Q) l).mpr
      ((avoidingLines_closure P).symm ▸ noHit selected)

/-- Monotone incidence recognition is equivalent to the incident pairs and the closed negative inputs. -/
theorem computes_iff_tests (f : Assignment → Bool)
    (mono : ∀ x y : Assignment, (∀ i, x i = true → y i = true) → f x = true → f y = true) :
    (∀ x : Assignment, f x = edgeFunction x) ↔
      (∀ p l : Label, incident p l → f (assignment {p} {l}) = true) ∧
      (∀ P : Finset Label, closed P → f (assignment P (avoidingLines P)) = false) := by
  constructor
  · intro computes
    exact ⟨fun p l edge => (computes _).trans (edgeFunction_pair_eq_true edge),
      fun P _ => (computes _).trans (edgeFunction_assignment_eq_false (Finset.Subset.rfl))⟩
  · rintro ⟨accepts, rejects⟩ x
    cases status : edgeFunction x with
    | false =>
      obtain ⟨P, hP, hu⟩ := below_closed_of_false x status
      cases value : f x with
      | false => rfl
      | true =>
        have contradiction := mono _ _ hu value
        rw [rejects P hP] at contradiction
        contradiction
    | true =>
      obtain ⟨p, l, edge, hp, hl⟩ := of_decide_eq_true status
      have below (i : Fin 26) : assignment {p} {l} i = true → x i = true := by
        refine Fin.addCases (m := 13) (n := 13)
          (motive := fun j => assignment {p} {l} j = true → x j = true) ?_ ?_ i
        · intro p' same
          have equal : p' = p := Finset.mem_singleton.mp ((assignment_point_true {p} {l} p').mp same)
          exact equal.symm ▸ hp
        · intro l' same
          have equal : l' = l := Finset.mem_singleton.mp ((assignment_line_true {p} {l} l').mp same)
          exact equal.symm ▸ hl
      exact mono _ _ below (accepts p l edge)

end PnpResearch.PG3Maximal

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
  simp only [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dif_pos p.isLt, Option.getD_some]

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
    have small : available lineMasks s < 2^13 := encode_lt _
    rw [subsetMask, subset_iff_and (available lineMasks s) (pointMasks p) small (pointMask_lt p),
      decode_available_lines]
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

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private theorem circuitEvalMono (C : Circuit) (mono : Monotone2 C) (x y : Assignment)
    (below : ∀ i, x i = true → y i = true)
    (acceptsX : C.eval (List.ofFn x) = true) : C.eval (List.ofFn y) = true := by
  refine LineDegTest.W_mono C.gates (fun g hg => (mono g hg).1) _ _ (by simp) ?_ C.output acceptsX
  intro i present
  have index : i < 26 := by simpa using LineDegTest.getD_false_lt present
  rw [List.getD_eq_getElem _ _ (by simpa using index)] at present ⊢
  simp only [List.getElem_ofFn] at present ⊢
  exact below ⟨i, index⟩ present

/-- A monotone gate list is correct on every input exactly when it passes these finite tests. -/
theorem circuit_computes_iff_tests (C : Circuit) (mono : Monotone2 C) :
    (∀ x, C.eval (List.ofFn x) = edgeFunction x) ↔
      (∀ p l, incident p l → C.eval (List.ofFn (assignment {p} {l})) = true) ∧
      (∀ s ∈ closedMasks, C.eval (List.ofFn (maskTest s)) = false) :=
  computes_iff_mask_tests (fun x => C.eval (List.ofFn x)) (circuitEvalMono C mono)

end PnpResearch.PG3Maximal

#print axioms PnpResearch.PG3Maximal.closed_iff_maximal
#print axioms PnpResearch.PG3Maximal.maskTest_inj
#print axioms PnpResearch.PG3Maximal.circuit_computes_iff_tests
#print axioms PnpResearch.PG3Maximal.reject_degenerateMasks_iff
#print axioms PnpResearch.PG3Maximal.incidentPair_count
#print axioms PnpResearch.PG3MaskCounts.closedMasks_length
#print axioms PnpResearch.PG3MaskCounts.degenerateMasks_length
#print axioms PnpResearch.PG3MaskCounts.genericMasks_length
