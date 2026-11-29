import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.IntervalCases

namespace PnpResearch.L54243Prefilter

abbrev Word := BitVec 9
abbrev Labels := Finset (Fin 6)

def rawWord (i : Fin 6) : Word :=
  ([7, 56, 448, 73, 146, 292] : List Word).getD i.val 0

def maskSupport (s : Nat) : Labels := Finset.univ.filter fun i => s.testBit i.val

def cases : List (Nat × Nat) :=
  [(0, 0), (0, 511), (1, 7), (2, 56), (4, 448), (8, 73), (10, 121),
    (16, 146), (17, 151), (18, 186), (32, 292), (36, 484), (63, 229)]

def OrderedOn (S : Labels) (marker out : Word) : Prop :=
  ∀ p q : Fin 9, (∀ j ∈ S, (rawWord j).getLsbD p.val ≤ (rawWord j).getLsbD q.val) →
    marker.getLsbD p.val ≤ marker.getLsbD q.val → out.getLsbD p.val ≤ out.getLsbD q.val

private def test (i : Fin 9) : BitVec 6 :=
  ([9, 17, 33, 10, 18, 34, 12, 20, 36] : List (BitVec 6)).getD i.val 0

private theorem test_bit : ∀ (p : Fin 9) (i : Fin 6),
    (test p).getLsbD i.val = (rawWord i).getLsbD p.val := by
  decide +kernel

private def canRaise (s : BitVec 6) (p q : Fin 9) : Bool :=
  ((test p &&& ~~~(test q)) &&& s) == 0

private theorem canRaise_sound {s : BitVec 6} {p q : Fin 9} (le : canRaise s p q = true)
    (j : Fin 6) (mem : j ∈ maskSupport s.toNat) :
    (rawWord j).getLsbD p.val ≤ (rawWord j).getLsbD q.val := by
  have bits : (test p &&& ~~~(test q)) &&& s = 0 := beq_iff_eq.mp le
  have bit := congrArg (fun w : BitVec 6 => w.getLsbD j.val) bits
  have on : s.getLsbD j.val = true := (Finset.mem_filter.mp mem).2
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, test_bit, on, Bool.and_true] at bit
  cases hp : (rawWord j).getLsbD p.val <;> cases hq : (rawWord j).getLsbD q.val <;>
    simp_all [j.isLt]

private theorem mask_complement (s : BitVec 6) :
    maskSupport (~~~s).toNat = Finset.univ \ maskSupport s.toNat := by
  ext j
  simp only [maskSupport, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  change (~~~s).getLsbD j.val = true ↔ ¬ s.getLsbD j.val = true
  simp [j.isLt]

private def directOn (s : BitVec 6) (p : Fin 9) : Bool :=
  (229 : Word).getLsbD p.val && (List.finRange 9).any
    (fun q => !(229 : Word).getLsbD q.val && canRaise (~~~s) p q)

private def directOff (s : BitVec 6) (q : Fin 9) : Bool :=
  !(229 : Word).getLsbD q.val && (List.finRange 9).any
    (fun p => (229 : Word).getLsbD p.val && canRaise (~~~s) p q)

private def forceOn (s : BitVec 6) (q : Fin 9) : Bool :=
  (List.finRange 9).any fun p => directOn s p && canRaise s p q

private def forceOff (s : BitVec 6) (p : Fin 9) : Bool :=
  (List.finRange 9).any fun q => directOff s q && canRaise s p q

private theorem booleans {p q : Bool} (h : p && q = true) : p = true ∧ q = true := by
  cases p <;> cases q <;> simp_all

private theorem directOn_sound {s : BitVec 6} {t : Word} {p : Fin 9}
    (outer : OrderedOn (Finset.univ \ maskSupport s.toNat) t 229)
    (necessary : directOn s p = true) : t.getLsbD p.val = true := by
  let rejects (q : Fin 9) : Bool := !(229 : Word).getLsbD q.val && canRaise (~~~s) p q
  change ((229 : Word).getLsbD p.val && (List.finRange 9).any rejects) = true at necessary
  obtain ⟨hp, rest⟩ := @booleans ((229 : Word).getLsbD p.val) ((List.finRange 9).any rejects) necessary
  obtain ⟨q, _, rule⟩ := (List.any_eq_true (l := List.finRange 9) (p := rejects)).mp rest
  change (!(229 : Word).getLsbD q.val && canRaise (~~~s) p q) = true at rule
  obtain ⟨negative, compare⟩ := booleans rule
  have hq : (229 : Word).getLsbD q.val = false := by simpa using negative
  have within : ∀ j ∈ Finset.univ \ maskSupport s.toNat,
      (rawWord j).getLsbD p.val ≤ (rawWord j).getLsbD q.val := by
    rw [← mask_complement s]
    exact canRaise_sound compare
  cases bit : t.getLsbD p.val with
  | true => rfl
  | false =>
    have impossible := outer p q within (by rw [bit]; exact Bool.false_le _)
    change (229 : Word).getLsbD p.val ≤ (229 : Word).getLsbD q.val at impossible
    rw [hp, hq] at impossible
    exact ((show ¬ (true ≤ false) by decide) impossible).elim

private theorem directOff_sound {s : BitVec 6} {t : Word} {q : Fin 9}
    (outer : OrderedOn (Finset.univ \ maskSupport s.toNat) t 229)
    (necessary : directOff s q = true) : t.getLsbD q.val = false := by
  let accepts (p : Fin 9) : Bool := (229 : Word).getLsbD p.val && canRaise (~~~s) p q
  change (!(229 : Word).getLsbD q.val && (List.finRange 9).any accepts) = true at necessary
  obtain ⟨negative, rest⟩ := @booleans (!(229 : Word).getLsbD q.val) ((List.finRange 9).any accepts) necessary
  obtain ⟨p, _, rule⟩ := (List.any_eq_true (l := List.finRange 9) (p := accepts)).mp rest
  change ((229 : Word).getLsbD p.val && canRaise (~~~s) p q) = true at rule
  obtain ⟨hp, compare⟩ := booleans rule
  have hq : (229 : Word).getLsbD q.val = false := by simpa using negative
  have within : ∀ j ∈ Finset.univ \ maskSupport s.toNat,
      (rawWord j).getLsbD p.val ≤ (rawWord j).getLsbD q.val := by
    rw [← mask_complement s]
    exact canRaise_sound compare
  cases bit : t.getLsbD q.val with
  | false => rfl
  | true =>
    have impossible := outer p q within (by rw [bit]; exact Bool.le_true _)
    change (229 : Word).getLsbD p.val ≤ (229 : Word).getLsbD q.val at impossible
    rw [hp, hq] at impossible
    exact ((show ¬ (true ≤ false) by decide) impossible).elim

private theorem forceOn_sound {s : BitVec 6} {t : Word} {q : Fin 9}
    (shared : OrderedOn (maskSupport s.toNat) 0 t)
    (outer : OrderedOn (Finset.univ \ maskSupport s.toNat) t 229)
    (necessary : forceOn s q = true) : t.getLsbD q.val = true := by
  obtain ⟨p, _, rule⟩ := List.any_eq_true.mp necessary
  obtain ⟨on, compare⟩ := booleans rule
  have value : t.getLsbD p.val ≤ t.getLsbD q.val :=
    shared p q (canRaise_sound compare) (by simp)
  rw [directOn_sound outer on] at value
  exact Bool.eq_true_of_true_le value

private theorem forceOff_sound {s : BitVec 6} {t : Word} {p : Fin 9}
    (shared : OrderedOn (maskSupport s.toNat) 0 t)
    (outer : OrderedOn (Finset.univ \ maskSupport s.toNat) t 229)
    (necessary : forceOff s p = true) : t.getLsbD p.val = false := by
  obtain ⟨q, _, rule⟩ := List.any_eq_true.mp necessary
  obtain ⟨off, compare⟩ := booleans rule
  have value : t.getLsbD p.val ≤ t.getLsbD q.val :=
    shared p q (canRaise_sound compare) (by simp)
  rw [directOff_sound outer off] at value
  exact Bool.eq_false_of_le_false value

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem profiles (s : Nat) (small : s < 64) :
    let w := BitVec.ofNat 6 s
    s = 0 ∨ (∃ j : Fin 9, forceOn w j = true ∧ forceOff w j = true) ∨
      (∃ p ∈ cases, p.1 = s ∧ ∀ j : Fin 9,
        forceOn w j = (BitVec.ofNat 9 p.2).getLsbD j.val ∧
        forceOff w j = !(BitVec.ofNat 9 p.2).getLsbD j.val) := by
  interval_cases s <;> decide +kernel

private def encodeSupport (S : Labels) : BitVec 6 :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 6 => decide (i ∈ S))).cast List.length_ofFn

private theorem mask_encode (S : Labels) : maskSupport (encodeSupport S).toNat = S := by
  ext i
  simp only [maskSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  change (encodeSupport S).getLsbD i.val = true ↔ i ∈ S
  simp only [encodeSupport, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

private theorem empty_constant {t : Word} (h : OrderedOn ∅ 0 t) : t = 0 ∨ t = 511 := by
  cases bit : t.getLsbD 0 with
  | false =>
    left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have value := h ⟨i,hi⟩ 0 (by simp) (by simp)
    change t.getLsbD i ≤ t.getLsbD 0 at value
    rw [bit] at value
    exact (Bool.eq_false_of_le_false value).trans (by simp [BitVec.getLsbD])
  | true =>
    right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have value := h 0 ⟨i,hi⟩ (by simp) (by simp)
    have out : (511 : Word).getLsbD i = true := by
      have test : ∀ i : Fin 9, (511 : Word).getLsbD i.val = true := by decide +kernel
      exact test ⟨i, hi⟩
    change t.getLsbD 0 ≤ t.getLsbD i at value
    rw [bit] at value
    rw [out]
    exact Bool.eq_true_of_true_le value

theorem classify (S : Labels) (t : Word) (shared : OrderedOn S 0 t)
    (outer : OrderedOn (Finset.univ \ S) t 229) :
    ∃ p ∈ cases, S = maskSupport p.1 ∧ t = BitVec.ofNat 9 p.2 := by
  let s := encodeSupport S
  have hs : maskSupport s.toNat = S := mask_encode S
  have left : OrderedOn (maskSupport s.toNat) 0 t := by simpa only [hs] using shared
  have right : OrderedOn (Finset.univ \ maskSupport s.toNat) t 229 := by
    simpa only [hs] using outer
  have data := profiles s.toNat s.isLt
  change s.toNat = 0 ∨ _ at data
  simp only [BitVec.ofNat_toNat] at data
  rcases data with zero | clash | allowed
  · have empty : S = ∅ := by rw [← hs, zero]; ext j; simp [maskSupport]
    rcases empty_constant (empty ▸ shared) with off | on
    · exact ⟨(0,0), by simp [cases], by rw [← hs, zero], off⟩
    · exact ⟨(0,511), by simp [cases], by rw [← hs, zero], on⟩
  · obtain ⟨j, on, off⟩ := clash
    have a := forceOn_sound left right on
    have b := forceOff_sound left right off
    rw [a] at b
    contradiction
  · obtain ⟨p, mem, eq, fits⟩ := allowed
    refine ⟨p, mem, ?_, ?_⟩
    · rw [eq, hs]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      let j : Fin 9 := ⟨i, hi⟩
      obtain ⟨on, off⟩ := fits j
      cases value : (BitVec.ofNat 9 p.2).getLsbD j.val with
      | false =>
        exact forceOff_sound left right (off.trans (congrArg Bool.not value))
      | true =>
        exact forceOn_sound left right (on.trans value)

end PnpResearch.L54243Prefilter
