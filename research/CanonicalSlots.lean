import PaddedFormula

namespace PEqualNP.PaddedClique.CanonicalSlots

open PEqualNP.Search

abbrev Token := Bool × Bool

def tokens : List Bool → List Token
  | a :: b :: rest => (a, b) :: tokens rest
  | _ => []

def bits : List Token → List Bool
  | [] => []
  | t :: rest => t.1 :: t.2 :: bits rest

@[simp] theorem tokens_bits (ts : List Token) : tokens (bits ts) = ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp [bits, tokens, ih]

@[simp] theorem bits_append (a b : List Token) : bits (a ++ b) = bits a ++ bits b := by
  induction a <;> simp [bits, *]

def digits (ds : List Bool) : List Token := ds.map fun d => (true, d)

def literalTokens (l : Literal) : List Token :=
  (true, l.2) :: (digits l.1.bits ++ [(false, true)])

def clauseTokens (c : Clause) : List Token := c.flatMap literalTokens ++ [(false, false)]

def formulaTokens (φ : CNF) : List Token := φ.flatMap clauseTokens

private theorem bits_digits (ds : List Bool) : bits (digits ds) = ds.flatMap (fun d => [true, d]) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change true :: d :: bits (digits ds) = true :: d :: ds.flatMap (fun b => [true, b])
    rw [ih]

@[simp] theorem bits_literal (l : Literal) : bits (literalTokens l) = encodeLiteral l := by
  simp [literalTokens, bits, bits_digits, encodeLiteral]

@[simp] theorem clauseTokens_cons (l : Literal) (c : Clause) :
    clauseTokens (l :: c) = literalTokens l ++ clauseTokens c := by
  simp [clauseTokens, List.append_assoc]

@[simp] theorem bits_clause (c : Clause) : bits (clauseTokens c) = encodeClause c := by
  induction c with
  | nil => rfl
  | cons l c ih => simp [ih, encodeClause, List.append_assoc]

@[simp] theorem bits_formula (φ : CNF) : bits (formulaTokens φ) = encodeCNF φ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    change bits (clauseTokens c ++ formulaTokens φ) = encodeClause c ++ encodeCNF φ
    rw [bits_append, bits_clause, ih]

theorem tokens_encodeCNF (φ : CNF) : tokens (encodeCNF φ) = formulaTokens φ := by
  rw [← bits_formula, tokens_bits]

structure Cursor where
  row : ℕ
  slot : ℕ
  boundary : Bool

def advance (q : Cursor) : Token → Cursor
  | (true, _) => ⟨q.row, q.slot, false⟩
  | (false, true) => ⟨q.row, q.slot + 1, true⟩
  | (false, false) => ⟨q.row + 1, 0, true⟩

structure Entry where
  row : ℕ
  slot : ℕ
  polarity : Bool
  code : List Bool
  deriving DecidableEq

def varDigits (afterStart : List Token) : List Bool :=
  (afterStart.takeWhile Prod.fst).map Prod.snd

/-- Emit a literal only at its first token. Variable digits are read up to the
first terminator, so they never include the polarity bit or following slots. -/
def scan (q : Cursor) : List Token → List (Option Entry)
  | [] => []
  | t :: rest =>
    (if q.boundary && t.1 then some ⟨q.row, q.slot, t.2, varDigits rest⟩ else none) ::
      scan (advance q t) rest

def entry (r j : ℕ) (l : Literal) : Entry := ⟨r, j, l.2, l.1.bits⟩

def clauseDescription (r j : ℕ) : Clause → List (Option Entry)
  | [] => [none]
  | l :: rest => some (entry r j l) ::
    (List.replicate (l.1.bits.length + 1) none ++ clauseDescription r (j + 1) rest)

def formulaDescription (r : ℕ) : CNF → List (Option Entry)
  | [] => []
  | c :: rest => clauseDescription r 0 c ++ formulaDescription (r + 1) rest

private theorem varDigits_until_terminator (ds : List Bool) (rest : List Token) :
    varDigits (digits ds ++ (false, true) :: rest) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change varDigits ((true, d) :: (digits ds ++ (false, true) :: rest)) = d :: ds
    simpa [varDigits] using congrArg (List.cons d) ih

private theorem scan_continuation (r j : ℕ) (ds : List Bool) (rest : List Token) :
    scan ⟨r, j, false⟩ (digits ds ++ (false, true) :: rest) =
      List.replicate (ds.length + 1) none ++ scan ⟨r, j + 1, true⟩ rest := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change scan ⟨r, j, false⟩ ((true, d) :: (digits ds ++ (false, true) :: rest)) = _
    simp [scan, advance, ih, List.replicate_succ]

theorem scan_literal (r j : ℕ) (l : Literal) (rest : List Token) :
    scan ⟨r, j, true⟩ (literalTokens l ++ rest) = some (entry r j l) ::
      (List.replicate (l.1.bits.length + 1) none ++ scan ⟨r, j + 1, true⟩ rest) := by
  simp [literalTokens, scan, advance, List.append_assoc, varDigits_until_terminator,
    scan_continuation, entry]

theorem scan_clause (r j : ℕ) (c : Clause) (rest : List Token) :
    scan ⟨r, j, true⟩ (clauseTokens c ++ rest) =
      clauseDescription r j c ++ scan ⟨r + 1, 0, true⟩ rest := by
  induction c generalizing j with
  | nil => rfl
  | cons l c ih =>
    simp [List.append_assoc, scan_literal, ih, clauseDescription]

theorem scan_formula (r : ℕ) (φ : CNF) :
    scan ⟨r, 0, true⟩ (formulaTokens φ) = formulaDescription r φ := by
  induction φ generalizing r with
  | nil => rfl
  | cons c rest ih =>
    change scan ⟨r, 0, true⟩ (clauseTokens c ++ formulaTokens rest) = _
    rw [scan_clause, ih]
    rfl

theorem scan_encodeCNF (φ : CNF) :
    scan ⟨0, 0, true⟩ (tokens (encodeCNF φ)) = formulaDescription 0 φ := by
  rw [tokens_encodeCNF, scan_formula]

private theorem mem_clauseDescription {e : Entry} (r j : ℕ) (C : Clause) :
    some e ∈ clauseDescription r j C ↔
      ∃ (i : ℕ) (l : Literal), C[i]? = some l ∧ e = entry r (j + i) l := by
  induction C generalizing j with
  | nil => simp [clauseDescription]
  | cons l rest ih =>
    have tail : some e ∈ (List.replicate (l.1.bits.length + 1) none : List (Option Entry)) ↔ False := by
      simp
    simp only [clauseDescription, List.mem_cons, Option.some.injEq, List.mem_append,
      tail, false_or, ih]
    constructor
    · rintro (he | ⟨i, a, ha, he⟩)
      · exact ⟨0, l, rfl, by simpa using he⟩
      · exact ⟨i + 1, a, by simpa using ha, by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using he⟩
    · rintro ⟨i, a, ha, he⟩
      cases i with
      | zero =>
        have eq : l = a := Option.some.inj ha
        exact Or.inl (by simpa [← eq] using he)
      | succ i =>
        exact Or.inr ⟨i, a, by simpa using ha,
          by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using he⟩

private theorem mem_formulaDescription {e : Entry} (r : ℕ) (φ : CNF) :
    some e ∈ formulaDescription r φ ↔
      ∃ (i : ℕ) (C : Clause) (j : ℕ) (l : Literal),
        φ[i]? = some C ∧ C[j]? = some l ∧ e = entry (r + i) j l := by
  induction φ generalizing r with
  | nil => simp [formulaDescription]
  | cons c rest ih =>
    simp only [formulaDescription, List.mem_append, mem_clauseDescription, Nat.zero_add, ih]
    constructor
    · rintro (⟨j, l, hl, he⟩ | ⟨i, b, j, l, hb, hl, he⟩)
      · exact ⟨0, c, j, l, rfl, hl, by simpa using he⟩
      · exact ⟨i + 1, b, j, l, by simpa using hb, hl,
          by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using he⟩
    · rintro ⟨i, b, j, l, hb, hl, he⟩
      cases i with
      | zero =>
        have eq : c = b := Option.some.inj hb
        exact Or.inl ⟨j, l, eq.symm ▸ hl, by simpa using he⟩
      | succ i =>
        exact Or.inr ⟨i, b, j, l, by simpa using hb, hl,
          by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using he⟩

/-- An emitted record describes exactly one genuine literal position in the
project's canonical input encoding. A slot absent from the encoded clause
has no record. -/
theorem mem_scan_encodeCNF {e : Entry} (φ : CNF) :
    some e ∈ scan ⟨0, 0, true⟩ (tokens (encodeCNF φ)) ↔
      ∃ (C : Clause) (l : Literal), φ[e.row]? = some C ∧ C[e.slot]? = some l ∧
        e.polarity = l.2 ∧ e.code = l.1.bits := by
  rw [scan_encodeCNF, mem_formulaDescription]
  constructor
  · rintro ⟨i, c, j, l, hc, hl, rfl⟩
    exact ⟨c, l, by simpa [entry] using hc, hl, rfl, rfl⟩
  · rintro ⟨c, l, hc, hl, pol, var⟩
    refine ⟨e.row, c, e.slot, l, hc, hl, ?_⟩
    cases e
    simp_all [entry]

end PEqualNP.PaddedClique.CanonicalSlots
