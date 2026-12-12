import Mathlib

namespace PEqualNP.Research.AliasStackKernelCertificate

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

structure Interface where
  fail : ℕ
  pending : ℕ
  accept : ℕ
  retainScratch : Bool

def Interface.width (s : Interface) : ℕ := if s.retainScratch then 8 else 4
def Interface.high (s : Interface) (x : ℕ) : ℕ := if s.retainScratch then x / 2 else x

def requirements (s : Interface) (phase i value : ℕ) : Bool :=
  let flush := 2 ≤ phase
  let innerLatch := phase % 2 = 1
  let q := i / 4
  let a := i % 4 / 2
  let b := i % 2
  let high := s.high value
  let checkScratch := fun bit => if s.retainScratch then value % 2 == bit else true
  if q = s.accept then high == s.accept
  else if q = s.fail then
    if flush then (high == s.pending) && checkScratch 0 else high == s.fail
  else if q = s.pending then
    if flush then
      if a = 0 ∧ b = 0 then (high == s.pending) && checkScratch 0
      else if a = 1 ∧ b = 0 ∧ ¬ innerLatch then high == s.accept
      else true
    else if ¬ innerLatch then (high == s.pending) && checkScratch (a * b)
    else if a = 1 then (high == s.pending) && checkScratch 1
    else if b = 0 then high == s.fail
    else true
  else true

def validNext (s : Interface) (phase i prior value : ℕ) : Bool :=
  let orderOk := if 4 * s.fail < i ∧ i ≤ 4 * s.accept + 3 then decide (prior ≤ value) else true
  let upperOk := if i % 2 = 1 then s.high prior / 2 == s.high value / 2 else true
  orderOk && upperOk && requirements s phase i value

def Admissible (s : Interface) (phase i prior : ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => x < s.width ∧ validNext s phase i prior x = true ∧
      Admissible s phase (i + 1) x xs

def enumerate (s : Interface) (phase i prior : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | length + 1 =>
    (List.range s.width).flatMap fun x =>
      if validNext s phase i prior x then
        (enumerate s phase (i + 1) x length).map (List.cons x)
      else []

theorem enumerate_complete (s : Interface) (phase i prior : ℕ) (table : List ℕ)
    (valid : Admissible s phase i prior table) : table ∈ enumerate s phase i prior table.length := by
  induction table generalizing i prior with
  | nil => simp [enumerate]
  | cons x xs ih =>
    obtain ⟨hwidth, hnext, rest⟩ := valid
    simp only [List.length_cons, enumerate, List.mem_flatMap]
    exact ⟨x, List.mem_range.mpr hwidth, by simpa [hnext] using ih (i + 1) x rest⟩

def anf (r0 : ℕ) : ℕ :=
  let r1 := r0 ^^^ ((r0 <<< 1) &&& 0xaaaa)
  let r2 := r1 ^^^ ((r1 <<< 2) &&& 0xcccc)
  let r3 := r2 ^^^ ((r2 <<< 4) &&& 0xf0f0)
  r3 ^^^ ((r3 <<< 8) &&& 0xff00)

def row (table : List ℕ) (bit : ℕ) : ℕ :=
  table.foldr (fun value tail => (tail <<< 1) + (value.testBit bit).toNat) 0

abbrev Signature := ℕ × ℕ

def signature (s : Interface) (table : List ℕ) : Option Signature :=
  let bits := if s.retainScratch then [0, 1, 2] else [0, 1]
  let polys := bits.map (fun bit => anf (row table bit))
  if polys.any (fun p => p.testBit 15) then none
  else
    let pack := fun mask => polys.foldr (fun p rest => (rest <<< 16) + (p &&& mask)) 0
    some (pack 0x6880, pack 0x1668)

def bank (s : Interface) (phase : ℕ) : List Signature :=
  (enumerate s phase 0 0 16).filterMap (signature s)

private theorem bank_complete (s : Interface) (phase : ℕ) (table : List ℕ)
    (hlen : table.length = 16) (valid : Admissible s phase 0 0 table)
    {code : Signature} (hsig : signature s table = some code) : code ∈ bank s phase := by
  refine List.mem_filterMap.mpr ⟨table, ?_, hsig⟩
  simpa [hlen] using enumerate_complete s phase 0 0 table valid

def join (left right : List Signature) : List Signature :=
  left.flatMap fun x => right.filterMap fun y =>
    if x.1 = y.1 then some (x.1, x.2 ^^^ y.2) else none

def noJoin (s : Interface) : Bool :=
  let short := (join (bank s 1) (bank s 2)).eraseDups
  (join (bank s 0) (bank s 3)).all fun code => !short.contains code

theorem noJoin_excludes (s : Interface) (h : noJoin s = true) (tables : Fin 4 → List ℕ)
    (len : ∀ i, (tables i).length = 16)
    (valid : ∀ i, Admissible s i.val 0 0 (tables i))
    (cubic : ℕ) (quadratic : Fin 4 → ℕ)
    (sig : ∀ i, signature s (tables i) = some (cubic, quadratic i))
    (matchSquare : quadratic 0 ^^^ quadratic 3 = quadratic 1 ^^^ quadratic 2) : False := by
  have belongs (i : Fin 4) : (cubic, quadratic i) ∈ bank s i.val :=
    bank_complete s i.val (tables i) (len i) (valid i) (sig i)
  have joinMem (i j : Fin 4) : (cubic, quadratic i ^^^ quadratic j) ∈ join (bank s i.val) (bank s j.val) := by
    refine List.mem_flatMap.mpr ⟨(cubic, quadratic i), belongs i, ?_⟩
    exact List.mem_filterMap.mpr ⟨(cubic, quadratic j), belongs j, by simp⟩
  have hin := joinMem 0 3
  have hin' := joinMem 1 2
  simp only [noJoin, List.all_eq_true] at h
  have hnot := h _ hin
  simp [matchSquare] at hnot
  exact hnot hin'

theorem no_join_0_1_2 : noJoin ⟨0, 1, 2, false⟩ = true := by decide +kernel
theorem no_join_0_2_3 : noJoin ⟨0, 2, 3, false⟩ = true := by decide +kernel
theorem no_join_1_2_3 : noJoin ⟨1, 2, 3, false⟩ = true := by decide +kernel
theorem no_join_0_1_3 : noJoin ⟨0, 1, 3, true⟩ = true := by decide +kernel

#print axioms noJoin_excludes
#print axioms no_join_0_1_2
#print axioms no_join_0_2_3
#print axioms no_join_1_2_3
#print axioms no_join_0_1_3

end PEqualNP.Research.AliasStackKernelCertificate
