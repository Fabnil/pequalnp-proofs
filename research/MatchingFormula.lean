import CrownForks
import MatchingFormulaCertificate

namespace MatchingFormula

open PnpResearch CrownForks

abbrev Mask := BitVec 6

def matching (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 4 && x 8) || (x 0 && x 5 && x 7) || (x 1 && x 3 && x 8) ||
  (x 1 && x 5 && x 6) || (x 2 && x 3 && x 7) || (x 2 && x 4 && x 6)

def positiveSample (i : Fin 6) (a : Fin 9) : Bool :=
  (([84, 98, 140, 161, 266, 273] : List Nat).getD i.val 0).testBit a.val

def negativeSample (i : Fin 6) (a : Fin 9) : Bool :=
  (([79, 121, 151, 186, 295, 316] : List Nat).getD i.val 0).testBit a.val

private def column (sample : Fin 6 → Fin 9 → Bool) (a : Fin 9) : Mask :=
  BitVec.ofNat 6 ((List.finRange 6).foldl (fun acc i => acc + (sample i a).toNat * 2^i.val) 0)

private theorem positiveColumn : ∀ (a : Fin 9) (i : Fin 6),
    (column positiveSample a).getLsbD i.val = positiveSample i a := by decide +kernel

private theorem negativeColumn : ∀ (a : Fin 9) (i : Fin 6),
    (column negativeSample a).getLsbD i.val = negativeSample i a := by decide +kernel

private def evaluation (f : Formula (Fin 9)) (cols : Fin 9 → Mask) : Mask :=
  match f with
  | .var a => cols a
  | .conj l r => evaluation l cols &&& evaluation r cols
  | .disj l r => evaluation l cols ||| evaluation r cols

private theorem evaluationBit (f : Formula (Fin 9)) (cols : Fin 9 → Mask)
    (x : Fin 9 → Bool) (i : Fin 6) (h : ∀ a, (cols a).getLsbD i.val = x a) :
    (evaluation f cols).getLsbD i.val = f.evalWith x := by
  induction f <;> simp_all [evaluation, Formula.evalWith]

private def bound (p n : Mask) : Nat :=
  (MatchingFormulaCertificate.rows.getD p.toNat 0 >>> (4 * n.toNat)) % 16

private def masks : List Mask := (List.finRange 64).map (fun i => BitVec.ofFin i)

private theorem memMasks (p : Mask) : p ∈ masks := by
  exact List.mem_map.mpr ⟨p.toFin, List.mem_finRange _, rfl⟩

private def leafChecks (p : Mask) : Bool := masks.all fun n => (List.finRange 9).all fun a =>
  if (p &&& column positiveSample a == p) && (n &&& column negativeSample a == 0) then
    decide (bound p n ≤ 1)
  else true

private def splitChecks (p : Mask) : Bool := masks.all fun n => masks.all fun q =>
  if p &&& q == q then
    decide (bound p n ≤ bound q n + bound (p ^^^ q) n) &&
    decide (bound n p ≤ bound n q + bound n (p ^^^ q))
  else true

set_option maxRecDepth 32000 in
private theorem allLeaves : ∀ p : Fin 64, leafChecks (BitVec.ofFin p) = true := by decide +kernel

set_option maxRecDepth 32000 in
private theorem allSplits : ∀ p : Fin 64, splitChecks (BitVec.ofFin p) = true := by decide +kernel

private theorem leafBound (p n : Mask) (a : Fin 9)
    (on : p &&& column positiveSample a = p) (off : n &&& column negativeSample a = 0) :
    bound p n ≤ 1 := by
  have h : leafChecks p = true := allLeaves p.toFin
  have h := List.all_eq_true.mp h n (memMasks n)
  have h := List.all_eq_true.mp h a (List.mem_finRange a)
  simpa [on, off] using h

private theorem splitBound (p n q : Mask) (sub : p &&& q = q) :
    bound p n ≤ bound q n + bound (p ^^^ q) n ∧
    bound n p ≤ bound n q + bound n (p ^^^ q) := by
  have h : splitChecks p = true := allSplits p.toFin
  have h := List.all_eq_true.mp h n (memMasks n)
  have h := List.all_eq_true.mp h q (memMasks q)
  simpa [sub] using h

private theorem intersectionSubset (p s : Mask) : p &&& (p &&& s) = p &&& s := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  simp only [BitVec.getLsbD_and]
  cases p.getLsbD i <;> rfl

private theorem intersectionComplement (p s : Mask) : p ^^^ (p &&& s) = p &&& ~~~s := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases p.getLsbD i <;> cases s.getLsbD i <;> rfl

private theorem intersection_eq (p s : Mask) (b : Bool)
    (h : ∀ i : Fin 6, p.getLsbD i.val = true → s.getLsbD i.val = b) :
    p &&& s = (if b then p else 0) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  by_cases bit : p.getLsbD i = true
  · have hs := h ⟨i, hi⟩ bit
    cases b <;> simp [bit, show s.getLsbD i = _ from hs]
  · have hf : p.getLsbD i = false := Bool.eq_false_of_not_eq_true bit
    cases b <;> simp [hf]

private def On (f : Formula (Fin 9)) (p : Mask) : Prop :=
  ∀ i : Fin 6, p.getLsbD i.val = true → f.evalWith (positiveSample i) = true

private def Off (f : Formula (Fin 9)) (n : Mask) : Prop :=
  ∀ i : Fin 6, n.getLsbD i.val = true → f.evalWith (negativeSample i) = false

private theorem formulaBound (f : Formula (Fin 9)) (p n : Mask) (on : On f p) (off : Off f n) :
    bound p n ≤ leafWeight f (fun _ => 1) := by
  induction f generalizing p n with
  | var a =>
    have hp := intersection_eq p (column positiveSample a) true
      (fun i hi => (positiveColumn a i).trans (on i hi))
    have hn := intersection_eq n (column negativeSample a) false
      (fun i hi => (negativeColumn a i).trans (off i hi))
    exact leafBound p n a hp hn
  | conj l r hl hr =>
    let s := evaluation l (column negativeSample)
    have hs (i : Fin 6) := evaluationBit l (column negativeSample) (negativeSample i) i
      (fun a => negativeColumn a i)
    have onl : On l p := fun i hi => (Bool.and_eq_true_iff.mp (on i hi)).1
    have onr : On r p := fun i hi => (Bool.and_eq_true_iff.mp (on i hi)).2
    have offl : Off l (n &&& ~~~s) := by
      intro i hi
      have pair : n.getLsbD i.val = true ∧ s.getLsbD i.val = false := by
        simpa [i.isLt] using hi
      exact (hs i).symm.trans pair.2
    have offr : Off r (n &&& s) := by
      intro i hi
      have pair : n.getLsbD i.val = true ∧ s.getLsbD i.val = true := by simpa using hi
      have ht := (hs i).symm.trans pair.2
      simpa [Formula.evalWith, ht] using off i pair.1
    have cut := (splitBound n p (n &&& s) (intersectionSubset n s)).2
    rw [intersectionComplement] at cut
    have children := Nat.add_le_add (hr p (n &&& s) onr offr) (hl p (n &&& ~~~s) onl offl)
    exact le_trans cut (by simpa only [leafWeight, Nat.add_comm] using children)
  | disj l r hl hr =>
    let s := evaluation l (column positiveSample)
    have hs (i : Fin 6) := evaluationBit l (column positiveSample) (positiveSample i) i
      (fun a => positiveColumn a i)
    have offl : Off l n := fun i hi => (Bool.or_eq_false_iff.mp (off i hi)).1
    have offr : Off r n := fun i hi => (Bool.or_eq_false_iff.mp (off i hi)).2
    have onl : On l (p &&& s) := by
      intro i hi
      have pair : p.getLsbD i.val = true ∧ s.getLsbD i.val = true := by simpa using hi
      exact (hs i).symm.trans pair.2
    have onr : On r (p &&& ~~~s) := by
      intro i hi
      have pair : p.getLsbD i.val = true ∧ s.getLsbD i.val = false := by
        simpa [i.isLt] using hi
      have ht := (hs i).symm.trans pair.2
      simpa [Formula.evalWith, ht] using on i pair.1
    have cut := (splitBound p n (p &&& s) (intersectionSubset p s)).1
    rw [intersectionComplement] at cut
    exact le_trans cut (Nat.add_le_add (hl (p &&& s) n onl offl) (hr (p &&& ~~~s) n onr offr))

theorem leavesAtLeastFifteen (f : Formula (Fin 9)) (h : ∀ x, f.evalWith x = matching x) :
    15 ≤ leafWeight f (fun _ => 1) := by
  have hp : ∀ i : Fin 6, matching (positiveSample i) = true := by decide +kernel
  have hn : ∀ i : Fin 6, matching (negativeSample i) = false := by decide +kernel
  have lo := formulaBound f 63 63 (fun i _ => (h _).trans (hp i)) (fun i _ => (h _).trans (hn i))
  exact lo

def expansion : Formula (Fin 9) :=
  let a : Fin 9 → Formula (Fin 9) := Formula.var
  .disj (.disj (.conj (a 0) (.disj (.conj (a 4) (a 8)) (.conj (a 5) (a 7))))
    (.conj (a 1) (.disj (.conj (a 3) (a 8)) (.conj (a 5) (a 6)))))
    (.conj (a 2) (.disj (.conj (a 3) (a 7)) (.conj (a 4) (a 6))))

theorem expansionCorrect (x : Fin 9 → Bool) : expansion.evalWith x = matching x := by
  simp only [expansion, Formula.evalWith, matching, Bool.and_or_distrib_left, Bool.and_assoc,
    Bool.or_assoc]

theorem minimumFormulaLeaves :
    (∃ f : Formula (Fin 9), leafWeight f (fun _ => 1) = 15 ∧ ∀ x, f.evalWith x = matching x) ∧
    ∀ f : Formula (Fin 9), (∀ x, f.evalWith x = matching x) → 15 ≤ leafWeight f (fun _ => 1) :=
  ⟨⟨expansion, by decide, expansionCorrect⟩, leavesAtLeastFifteen⟩

end MatchingFormula
