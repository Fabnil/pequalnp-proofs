import RawCliqueGraph
import FiniteScan

namespace PEqualNP.PaddedClique.BoundedCursor

open PEqualNP.Outside.L_lib_823
open CanonicalSlots FiniteScan

abbrev FullState := Cursor × Option Bool
abbrev State (n : ℕ) := Fin (n+2) × Fin (n+2) × Bool × Option Bool

def start : FullState := (⟨0, 0, true⟩, none)
def initial (n : ℕ) : State n := (0, 0, true, none)

def rawStep (q : FullState) (bit : Bool) : FullState :=
  match q.2 with
  | none => (q.1, some bit)
  | some first => (advance q.1 (first, bit), none)

def unpack {n : ℕ} (s : State n) : FullState :=
  (⟨s.1.val, s.2.1.val, s.2.2.1⟩, s.2.2.2)

theorem unpack_injective (n : ℕ) : Function.Injective (@unpack n) := by
  rintro ⟨r₁, j₁, b₁, p₁⟩ ⟨r₂, j₂, b₂, p₂⟩ equal
  simp only [unpack, Prod.mk.injEq, Cursor.mk.injEq, Fin.ext_iff] at equal ⊢
  exact ⟨equal.1.1, equal.1.2.1, equal.1.2.2, equal.2⟩

private def clip (n i : ℕ) : Fin (n+2) := ⟨min (n+1) i, (Nat.min_le_left _ _).trans_lt (by omega)⟩

def pack (n : ℕ) (q : FullState) : State n :=
  (clip n q.1.row, clip n q.1.slot, q.1.boundary, q.2)

theorem unpack_pack (n : ℕ) (q : FullState) (row : q.1.row ≤ n+1) (slot : q.1.slot ≤ n+1) :
    unpack (pack n q) = q := by
  obtain ⟨⟨r, j, boundary⟩, pending⟩ := q
  change r ≤ n+1 at row
  change j ≤ n+1 at slot
  simp [unpack, pack, clip, Nat.min_eq_right row, Nat.min_eq_right slot]

def step (n : ℕ) (s : State n) (bit : Bool) : State n := pack n (rawStep (unpack s) bit)

theorem step_bounds (q : FullState) (bit : Bool) (i : ℕ)
    (row : q.1.row ≤ i) (slot : q.1.slot ≤ i) :
    (rawStep q bit).1.row ≤ i+1 ∧ (rawStep q bit).1.slot ≤ i+1 := by
  cases pending : q.2 with
  | none => exact ⟨by simpa [rawStep, pending] using Nat.le_succ_of_le row,
      by simpa [rawStep, pending] using Nat.le_succ_of_le slot⟩
  | some first =>
    cases first <;> cases bit <;> simp [rawStep, pending, advance] <;> omega

/-- Saturation cannot affect any prefix of an n-bit word. -/
theorem before_agrees {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : i ≤ n) :
    unpack (before (step n) (initial n) x i) = before rawStep start x i ∧
      (before rawStep start x i).1.row ≤ i ∧ (before rawStep start x i).1.slot ≤ i := by
  induction i with
  | zero => exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
  | succ i ih =>
    have h : i < n := by omega
    obtain ⟨agree, row, slot⟩ := ih h.le
    have next := step_bounds (before rawStep start x i) (x ⟨i, h⟩) i row slot
    rw [before_succ (step n) (initial n) x h, before_succ rawStep start x h]
    refine ⟨?_, next⟩
    change unpack (pack n (rawStep (unpack (before (step n) (initial n) x i)) (x ⟨i,h⟩))) = _
    rw [agree]
    exact unpack_pack n _ (next.1.trans (by omega)) (next.2.trans (by omega))

def pendingBit : List Bool → Option Bool
  | _ :: _ :: rest => pendingBit rest
  | [a] => some a
  | [] => none

theorem fold_rawStep : ∀ (word : List Bool) (cur : Cursor),
    word.foldl rawStep (cur, none) = ((tokens word).foldl advance cur, pendingBit word)
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, cur =>
    fold_rawStep rest (advance cur (a, b))

theorem tokens_take_two : ∀ (word : List Bool) (t : ℕ),
    tokens (word.take (2*t)) = (tokens word).take t
  | [], _ => by simp [tokens]
  | [_], 0 => rfl
  | [_], t+1 => by
    have count : 2*(t+1) = (2*t+1)+1 := by omega
    simp [count, tokens]
  | _ :: _ :: _, 0 => rfl
  | a :: b :: rest, t+1 => by
    have count : 2*(t+1) = (2*t+1)+1 := by omega
    simpa only [count, List.take_succ_cons, tokens] using
      congrArg (List.cons (a,b)) (tokens_take_two rest t)

theorem pending_take_two : ∀ (word : List Bool) (t : ℕ), 2*t ≤ word.length →
    pendingBit (word.take (2*t)) = none
  | [], _, _ => by simp [pendingBit]
  | [_], t, enough => by
    have zero : t = 0 := by simp only [List.length_cons, List.length_nil] at enough; omega
    subst t
    rfl
  | _ :: _ :: _, 0, _ => rfl
  | a :: b :: rest, t+1, enough => by
    have count : 2*(t+1) = (2*t+1)+1 := by omega
    have left : 2*t ≤ rest.length := by simp only [List.length_cons] at enough; omega
    simpa only [count, List.take_succ_cons, pendingBit] using pending_take_two rest t left

theorem before_at_token {n : ℕ} (x : Fin n → Bool) (t : ℕ) (ht : 2*t ≤ n) :
    unpack (before (step n) (initial n) x (2*t)) =
      ((((tokens (List.ofFn x)).take t).foldl advance start.1), none) := by
  rw [(before_agrees x (2*t) ht).1, before]
  change ((List.ofFn x).take (2*t)).foldl rawStep (start.1, none) = _
  rw [fold_rawStep, tokens_take_two, pending_take_two]
  simpa using ht

theorem fold_row (ts : List Token) (cur : Cursor) :
    (ts.foldl advance cur).row = cur.row + RawCliqueGraph.clauseEnds ts := by
  induction ts generalizing cur with
  | nil => simp [RawCliqueGraph.clauseEnds]
  | cons t tail ih =>
    obtain ⟨a,b⟩ := t
    cases a <;> cases b <;>
      simp [advance, RawCliqueGraph.clauseEnds, ih, Nat.add_assoc]

theorem before_final_row {n : ℕ} (x : Fin n → Bool) :
    (before (step n) (initial n) x n).1.val = RawCliqueGraph.clauseEnds (tokens (List.ofFn x)) := by
  have equal := congrArg (fun q : FullState => q.1.row) ((before_agrees x n (Nat.le_refl _)).1)
  change (before (step n) (initial n) x n).1.val = (before rawStep start x n).1.row at equal
  rw [equal]
  unfold before
  rw [List.take_of_length_le (by simp)]
  change ((List.ofFn x).foldl rawStep (start.1, none)).1.row = _
  rw [fold_rawStep]
  simp [fold_row, start]

theorem cmp_states (n : ℕ) : Cmp (Fin n) (Fin (n+1) × State n) ((n+1)*stepCost (State n))
    (fun x p => oneHot (before (step n) (initial n) x p.1.val) p.2) :=
  cmp_prefixes n (step n) (initial n)

end PEqualNP.PaddedClique.BoundedCursor
