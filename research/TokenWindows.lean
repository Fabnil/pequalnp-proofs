import CanonicalSlots
import FiniteScan

namespace PEqualNP.PaddedClique.TokenWindows

open PEqualNP.Outside.L_lib_823
open CanonicalSlots

theorem token_lookup : ∀ (word : List Bool) (i : ℕ),
    (tokens word)[i]? = (word[2*i]?).bind (fun a => (word[2*i+1]?).map (a, ·))
  | [], i => by simp [tokens]
  | [a], 0 => rfl
  | [a], i+1 => by
    have shift : 2 * (i + 1) = (2*i+1)+1 := by omega
    simp [tokens, shift]
  | a :: b :: rest, 0 => rfl
  | a :: b :: rest, i+1 => by
    have shift : 2 * (i + 1) = (2*i+1)+1 := by omega
    simpa only [tokens, shift, List.getElem?_cons_succ] using token_lookup rest i

def readPair {n : ℕ} (x : Fin n → Bool) (i : Fin (n / 2)) : Token :=
  (x ⟨2*i.val, by have := i.isLt; omega⟩, x ⟨2*i.val+1, by have := i.isLt; omega⟩)

theorem tokens_ofFn {n : ℕ} (x : Fin n → Bool) : tokens (List.ofFn x) = List.ofFn (readPair x) := by
  apply List.ext_getElem?
  intro i
  rw [token_lookup]
  by_cases small : i < n / 2
  · have first : 2*i < n := by omega
    have second : 2*i+1 < n := by omega
    simp [small, first, second, readPair]
  · have second : ¬2*i+1 < n := by omega
    by_cases first : 2*i < n <;> simp [small, first, second]

theorem drop_tokens_at {n : ℕ} (x : Fin n → Bool) (i : Fin (n / 2)) :
    (tokens (List.ofFn x)).drop i.val = readPair x i :: (tokens (List.ofFn x)).drop (i.val+1) := by
  rw [tokens_ofFn]
  have hi : i.val < (List.ofFn (readPair x)).length := by simp
  rw [List.drop_eq_getElem_cons hi]
  simp

theorem drop_tokens_empty {n : ℕ} (x : Fin n → Bool) (i : ℕ) (hi : n / 2 ≤ i) :
    (tokens (List.ofFn x)).drop i = [] := by
  rw [tokens_ofFn]
  exact List.drop_eq_nil_of_le (by simpa using hi)

/-- A digit position is usable exactly when all tokens through that position
are digit tokens. Missing positions and terminators contribute zero. -/
def digit : List Token → ℕ → Bool
  | [], _ => false
  | t :: _, 0 => t.1 && t.2
  | t :: rest, a + 1 => t.1 && digit rest a

theorem digit_eq_varDigits (ts : List Token) (a : ℕ) :
    digit ts a = (varDigits ts).getD a false := by
  induction ts generalizing a with
  | nil => cases a <;> rfl
  | cons t rest ih =>
    obtain ⟨f, b⟩ := t
    cases f <;> cases a <;>
      simp [digit, varDigits, ih]

def digitAt {n : ℕ} (x : Fin n → Bool) (i a : ℕ) : Bool :=
  digit ((tokens (List.ofFn x)).drop i) a

theorem digitAt_eq {n : ℕ} (x : Fin n → Bool) (i a : ℕ) :
    digitAt x i a = (varDigits ((tokens (List.ofFn x)).drop i)).getD a false :=
  digit_eq_varDigits _ _

theorem cb_digitAt (n i a : ℕ) : Cb (Fin n) (a + 1) (fun x => digitAt x i a) := by
  induction a generalizing i with
  | zero =>
    by_cases hs : i < n / 2
    · let first : Fin n := ⟨2*i, by omega⟩
      let second : Fin n := ⟨2*i+1, by omega⟩
      refine Cb.congr (Cb.and (Cb.var first) (Cb.var second)) ?_
      intro x
      rw [digitAt, drop_tokens_at x ⟨i, hs⟩]
      rfl
    · refine Cb.congr (Cb.const (ι := Fin n) false) ?_
      intro x
      rw [digitAt, drop_tokens_empty x i (by omega)]
      rfl
  | succ a ih =>
    by_cases hs : i < n / 2
    · let first : Fin n := ⟨2*i, by omega⟩
      refine Cb.congr ((Cb.and (Cb.var first) (ih (i+1))).mono (by omega)) ?_
      intro x
      simp only [digitAt]
      rw [drop_tokens_at x ⟨i, hs⟩]
      rfl
    · refine Cb.congr ((Cb.const (ι := Fin n) false).mono (by omega : 1 ≤ a+1+1)) ?_
      intro x
      rw [digitAt, drop_tokens_empty x i (by omega)]
      rfl

theorem scan_lookup (q : Cursor) (ts : List Token) (i : ℕ) :
    (scan q ts)[i]? = (ts[i]?).map (fun tok =>
      let cur := (ts.take i).foldl advance q
      if cur.boundary && tok.1 then some ⟨cur.row, cur.slot, tok.2, varDigits (ts.drop (i+1))⟩
      else none) := by
  induction ts generalizing q i with
  | nil => simp [scan]
  | cons t rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [scan, List.getElem?_cons_succ, List.take_succ_cons, List.foldl_cons,
        List.drop_succ_cons] using ih (advance q t) i

end PEqualNP.PaddedClique.TokenWindows
