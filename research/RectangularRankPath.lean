import Mathlib
import WidthThreeSuffixSelector

namespace RectangularRankPath

section Balance

variable {TypeName : Type} [DecidableEq TypeName]

structure Edge (TypeName : Type) where
  incoming : TypeName
  outgoing : TypeName

def mark (c x : TypeName) : ℤ := if c = x then 1 else 0

def balance (c : TypeName) : List (Edge TypeName) → ℤ
  | [] => 0
  | edge :: rest => mark c edge.outgoing - mark c edge.incoming + balance c rest

def Walk : TypeName → List (Edge TypeName) → Prop
  | _, [] => True
  | start, edge :: rest => edge.incoming = start ∧ Walk edge.outgoing rest

/-- Every prefix balance identifies the type required at the next step. -/
theorem walk_iff_prefix_balance (start : TypeName) (word : List (Edge TypeName)) :
    Walk start word ↔ ∀ pre edge post, word = pre ++ edge :: post → ∀ c,
      balance c pre = mark c edge.incoming - mark c start := by
  induction word generalizing start with
  | nil =>
    constructor
    · intro _ pre edge post heq
      cases pre <;> simp at heq
    · intro _; trivial
  | cons first rest ih =>
    constructor
    · rintro ⟨incoming, tail⟩ pre edge post heq c
      cases pre with
      | nil =>
        have first_eq : first = edge := (List.cons.inj heq).1
        subst edge
        simp [balance, incoming]
      | cons a pre =>
        have he := List.cons.inj heq
        rw [← he.1]
        have hpre := (ih first.outgoing).1 tail pre edge post he.2 c
        simp only [balance, incoming]
        omega
    · intro all
      have incoming : first.incoming = start := by
        by_contra wrong
        have h := all [] first rest rfl first.incoming
        simp [balance, mark, wrong] at h
      refine ⟨incoming, (ih first.outgoing).2 ?_⟩
      intro pre edge post heq c
      have h := all (first :: pre) edge post (congrArg (first :: ·) heq) c
      simp only [balance, incoming] at h
      omega

theorem sum_square_eq_zero_iff {X : Type} (s : Finset X) (f : X → ℤ) :
    (∑ x ∈ s, f x ^ 2) = 0 ↔ ∀ x ∈ s, f x = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (f x))]
  simp

theorem common_neighbor_equal_rows {X : Type} (R : X → X → Prop)
    (rectangular : ∀ a c d b, R a c → R d c → R d b → R a b)
    {a d c : X} (ha : R a c) (hd : R d c) (b : X) : R a b ↔ R d b :=
  ⟨rectangular d c a b hd ha, rectangular a c d b ha hd⟩

end Balance

namespace UniqueMarker

open WidthThreeSuffixSelector

def scan (a : Letter) (flags : List Bool) : List Letter :=
  flags.map fun b => if b then a else .ident

theorem scan_none (a : Letter) (flags : List Bool) (none : flags.any id = false) (q : State) :
    run (scan a flags) q = q := by
  induction flags with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simpa [scan] using ih (by simpa using none)
    · simp at none

theorem scan_unique (a : Letter) (flags : List Bool) (unique : flags.count true ≤ 1) (q : State) :
    run (scan a flags) q = if flags.any id then a.eval q else q := by
  induction flags with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simpa [scan] using ih (by simpa using unique)
    · have zero : rest.count true = 0 := by simpa using unique
      have none : rest.any id = false := by
        rw [List.any_eq_false]
        intro x hx
        cases x
        · simp
        · exact False.elim ((List.count_eq_zero.mp zero) hx)
      simpa [scan] using scan_none a rest none (a.eval q)

def setWord (flags : List Bool) : List Letter := [.a011] ++ scan .a122 flags
def clearWord (flags : List Bool) : List Letter := scan .a001 flags
def block (flags : List Bool) : List Letter := setWord flags ++ clearWord flags
def blocks (rows : List (List Bool)) : List Letter := rows.flatMap block

theorem set_run (flags : List Bool) (unique : flags.count true ≤ 1) (q : State) :
    run (setWord flags) q = if flags.any id then Letter.a122.eval (Letter.a011.eval q)
      else Letter.a011.eval q := by
  simp only [setWord, run_append, run_cons, run_nil]
  exact scan_unique .a122 flags unique (Letter.a011.eval q)

theorem block_fixes (flags : List Bool) (unique : flags.count true ≤ 1) :
    run (block flags) 0 = 0 ∧ run (block flags) 1 = 1 := by
  simp only [block, run_append, clearWord, scan_unique .a001 flags unique, set_run flags unique]
  cases flags.any id <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> decide

theorem blocks_fixes (rows : List (List Bool)) (unique : ∀ flags ∈ rows, flags.count true ≤ 1) :
    run (blocks rows) 0 = 0 ∧ run (blocks rows) 1 = 1 := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons flags rest ih =>
    have localFix := block_fixes flags (unique flags List.mem_cons_self)
    have tailFix := ih fun q hq => unique q (List.mem_cons_of_mem _ hq)
    simpa [blocks, run_append, localFix.1, localFix.2] using tailFix

def probePrefix (before : List (List Bool)) (flags : List Bool) : List Letter :=
  blocks before ++ setWord flags

def probeSuffix (flags : List Bool) (after : List (List Bool)) : List Letter :=
  clearWord flags ++ blocks after

/-- One marker switches the accepted and forbidden trajectories to a new image and back. -/
theorem probe_forced (before after : List (List Bool)) (flags : List Bool)
    (beforeUnique : ∀ row ∈ before, row.count true ≤ 1)
    (afterUnique : ∀ row ∈ after, row.count true ≤ 1) (unique : flags.count true ≤ 1)
    (cut : ℕ → State → Prop)
    (valid : IsCut (probePrefix before flags ++ probeSuffix flags after) (· != 1) 0 cut) :
    cut (probePrefix before flags).length 1 ↔ flags.any id = true := by
  have split := (propagates_append cut (probePrefix before flags) (probeSuffix flags after) 0).1
    valid.2.2
  cases h : flags.any id
  · have reject : ¬ cut (probePrefix before flags).length 1 := by
      intro accepted
      have follows := follows_word (by simpa using split.2) accepted
      have atEnd : run (probeSuffix flags after) 1 = 1 := by
        simp [probeSuffix, clearWord, run_append, scan_none .a001 flags h,
          (blocks_fixes after afterUnique).2]
      rw [atEnd, ← List.length_append] at follows
      exact (by decide : ¬ ((1 : State) != 1) = true) (valid.2.1 1 follows)
    simp [reject]
  · have follows := follows_word split.1 valid.1
    have atProbe : run (probePrefix before flags) 0 = 1 := by
      simp only [probePrefix, run_append, (blocks_fixes before beforeUnique).1, set_run,
        unique, h, ite_true]
      decide
    simpa [atProbe] using follows

def alphabet : Finset Letter := {.a011, .a122, .a001}

def incoming : Letter → Bool := (· == .a001)
def outgoing : Letter → Bool := (· == .a122)

theorem compatible_types (a b : Letter) (ha : a ∈ alphabet) (hb : b ∈ alphabet) :
    badPair a b = false ↔ outgoing a = incoming b := by
  have table : ∀ a b : Letter, a ∈ alphabet → b ∈ alphabet →
      (badPair a b = false ↔ outgoing a = incoming b) := by decide
  exact table a b ha hb

end UniqueMarker

end RectangularRankPath
