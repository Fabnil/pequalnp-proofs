import PEqualNP.Library.L026

/-!
The word grammar and width check are the corresponding machine-free portions of
`SatVerifierDefs`, `SatVerifier`, and `KSatNP`. The namespace is local because this
module needs neither the SAT verifier nor the transducer simulation.
-/

namespace PEqualNP.PaddedClique.CanonicalGuard

open PEqualNP.Search

namespace WellFormed

/-- The code of a variable as an item: its binary digits as digit pairs, then `[false, true]`.
A literal `(i, b)` is encoded as `true :: b :: vcode i`. -/
def vcode (i : ℕ) : List Bool := (i.bits.flatMap fun d => [true, d]) ++ [false, true]

/-! ### Well-formedness: a finite-state acceptor -/

/-- States of the acceptor. `a`: at a pair boundary with no clause open. `b`: at a pair boundary
after a literal. `c`: at a pair boundary inside a literal whose digits so far are canonical.
`d`: the same, the last digit being `false`. `abT`, `abF`, `cT`, `cF`: inside a pair whose first
symbol was `true` or `false`, coming from `a` or `b`, or from `c` or `d`. `dead`: rejected. -/
inductive WS : Type
  | a | b | c | d | abT | abF | cT | cF | dead
  deriving DecidableEq

instance : Fintype WS :=
  ⟨{.a, .b, .c, .d, .abT, .abF, .cT, .cF, .dead}, fun q => by cases q <;> simp⟩

/-- Transition of the acceptor. -/
def wfD : WS → Bool → WS
  | .a, true => .abT
  | .a, false => .abF
  | .b, true => .abT
  | .b, false => .abF
  | .abT, _ => .c
  | .abF, false => .a
  | .abF, true => .dead
  | .c, true => .cT
  | .c, false => .cF
  | .d, true => .cT
  | .d, false => .dead
  | .cT, true => .c
  | .cT, false => .d
  | .cF, true => .b
  | .cF, false => .dead
  | .dead, _ => .dead

/-- The string is the encoding of a CNF formula. -/
def wfB (x : List Bool) : Bool := decide (x.foldl wfD .a = .a)

theorem encodeLiteral_eq (l : Literal) : encodeLiteral l = true :: l.2 :: vcode l.1 := by
  simp [encodeLiteral, vcode]

theorem vcode_bit (b : Bool) (n : ℕ) (h : n = 0 → b = true) :
    vcode (Nat.bit b n) = true :: b :: vcode n := by
  simp [vcode, Nat.bits_append_bit n b h]

theorem vcode_zero : vcode 0 = [false, true] := by simp [vcode]

theorem foldl_dead (s : List Bool) : s.foldl wfD .dead = .dead := by
  induction s with
  | nil => rfl
  | cons x s ih => simpa [wfD] using ih

/-- Reading a canonical variable code from inside a literal. -/
theorem foldl_vcode (n : ℕ) : ∀ r : List Bool,
    (vcode n ++ r).foldl wfD .c = r.foldl wfD .b ∧
      (n ≠ 0 → (vcode n ++ r).foldl wfD .d = r.foldl wfD .b) := by
  induction n using Nat.binaryRec' with
  | zero => intro r; simp [vcode_zero, wfD]
  | bit b n h ih =>
    intro r
    obtain ⟨ih1, ih2⟩ := ih r
    rw [vcode_bit b n h]
    cases b
    · have hn : n ≠ 0 := fun h0 => by simpa using h h0
      simp [wfD, ih2 hn]
    · simp [wfD, ih1]

theorem foldl_lit (l : Literal) (r : List Bool) :
    (encodeLiteral l ++ r).foldl wfD .a = r.foldl wfD .b ∧
      (encodeLiteral l ++ r).foldl wfD .b = r.foldl wfD .b := by
  simp [encodeLiteral_eq, wfD, (foldl_vcode l.1 r).1]

theorem foldl_clause (c : Clause) (r : List Bool) :
    (encodeClause c ++ r).foldl wfD .a = r.foldl wfD .a ∧
      (encodeClause c ++ r).foldl wfD .b = r.foldl wfD .a := by
  induction c with
  | nil => simp [encodeClause, wfD]
  | cons l c ih =>
    have e : encodeClause (l :: c) ++ r = encodeLiteral l ++ (encodeClause c ++ r) := by
      simp [encodeClause]
    rw [e, (foldl_lit l _).1, (foldl_lit l _).2, ih.2]
    exact ⟨rfl, rfl⟩

theorem foldl_cnf (φ : CNF) : (encodeCNF φ).foldl wfD .a = .a := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    have e : encodeCNF (c :: φ) = encodeClause c ++ encodeCNF φ := by simp [encodeCNF]
    rw [e, (foldl_clause c _).1, ih]

/-- What a string accepted from a state at a pair boundary looks like. -/
def Good : WS → List Bool → Prop
  | .a, s => ∃ φ : CNF, s = encodeCNF φ
  | .b, s => ∃ (c : Clause) (φ : CNF), s = encodeClause c ++ encodeCNF φ
  | .c, s => ∃ (n : ℕ) (c : Clause) (φ : CNF), s = vcode n ++ (encodeClause c ++ encodeCNF φ)
  | .d, s => ∃ (n : ℕ) (c : Clause) (φ : CNF),
      n ≠ 0 ∧ s = vcode n ++ (encodeClause c ++ encodeCNF φ)
  | _, _ => True

theorem enc_cons_cons (n : ℕ) (p : Bool) (c : Clause) (φ : CNF) :
    true :: p :: (vcode n ++ (encodeClause c ++ encodeCNF φ)) =
      encodeClause ((n, p) :: c) ++ encodeCNF φ := by
  simp [encodeClause, encodeLiteral_eq]

theorem good_of_accept : ∀ (s : List Bool) (q : WS), s.foldl wfD q = .a → Good q s
  | [], q, h => by
    cases q <;> first | trivial | exact ⟨[], rfl⟩
  | [x], q, h => by
    cases q <;> first | trivial | (cases x <;> simp [wfD] at h)
  | x :: y :: r, q, h => by
    have ih := good_of_accept r
    cases q
    case abT | abF | cT | cF | dead => trivial
    case a =>
      cases x
      · cases y <;> simp only [List.foldl_cons, wfD, foldl_dead] at h
        · obtain ⟨φ, rfl⟩ := ih _ h
          exact ⟨[] :: φ, by simp [encodeCNF, encodeClause]⟩
        · exact absurd h (by decide)
      · simp only [List.foldl_cons, wfD] at h
        obtain ⟨n, c, φ, rfl⟩ := ih _ h
        exact ⟨((n, y) :: c) :: φ, by rw [enc_cons_cons]; simp [encodeCNF]⟩
    case b =>
      cases x
      · cases y <;> simp only [List.foldl_cons, wfD, foldl_dead] at h
        · obtain ⟨φ, rfl⟩ := ih _ h
          exact ⟨[], φ, by simp [encodeClause]⟩
        · exact absurd h (by decide)
      · simp only [List.foldl_cons, wfD] at h
        obtain ⟨n, c, φ, rfl⟩ := ih _ h
        exact ⟨(n, y) :: c, φ, enc_cons_cons _ _ _ _⟩
    case c =>
      cases x <;> cases y <;> simp only [List.foldl_cons, wfD, foldl_dead] at h
      · exact absurd h (by decide)
      · obtain ⟨c, φ, rfl⟩ := ih _ h
        exact ⟨0, c, φ, by simp [vcode_zero]⟩
      · obtain ⟨n, c, φ, hn, rfl⟩ := ih _ h
        exact ⟨Nat.bit false n, c, φ, by rw [vcode_bit false n (fun h0 => absurd h0 hn)]; rfl⟩
      · obtain ⟨n, c, φ, rfl⟩ := ih _ h
        exact ⟨Nat.bit true n, c, φ, by rw [vcode_bit true n (fun _ => rfl)]; rfl⟩
    case d =>
      cases x <;> cases y <;> simp only [List.foldl_cons, wfD, foldl_dead] at h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · obtain ⟨n, c, φ, hn, rfl⟩ := ih _ h
        exact ⟨Nat.bit false n, c, φ, by simp [hn],
          by rw [vcode_bit false n (fun h0 => absurd h0 hn)]; rfl⟩
      · obtain ⟨n, c, φ, rfl⟩ := ih _ h
        exact ⟨Nat.bit true n, c, φ, by simp,
          by rw [vcode_bit true n (fun _ => rfl)]; rfl⟩

/-- `wfB` accepts exactly the encodings of CNF formulas. -/
theorem wfB_iff (x : List Bool) : wfB x = true ↔ ∃ φ : CNF, encodeCNF φ = x := by
  rw [wfB, decide_eq_true_iff]
  constructor
  · intro h
    obtain ⟨φ, rfl⟩ := good_of_accept x .a h
    exact ⟨φ, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact foldl_cnf φ

end WellFormed

namespace Width

/-- The width test, with `n` literals already closed in the current clause. -/
def wt : ℕ → List Bool → Bool
  | _, [] => true
  | _, [_] => false
  | n, true :: _ :: r => wt n r
  | _, false :: false :: r => wt 0 r
  | n, false :: true :: r => decide (n < 3) && wt (n + 1) r

theorem wt_digits (n : ℕ) (ds r : List Bool) :
    wt n ((ds.flatMap fun d => [true, d]) ++ r) = wt n r := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [wt, ih]

theorem wt_literal (n : ℕ) (l : Literal) (r : List Bool) :
    wt n (encodeLiteral l ++ r) = (decide (n < 3) && wt (n + 1) r) := by
  have h : encodeLiteral l ++ r =
      true :: l.2 :: ((l.1.bits.flatMap fun d => [true, d]) ++ false :: true :: r) := by
    simp [encodeLiteral]
  rw [h, wt, wt_digits, wt]

theorem wt_clause (r : List Bool) : ∀ (c : Clause) (n : ℕ), n ≤ 3 →
    wt n (encodeClause c ++ r) = (decide (n + c.length ≤ 3) && wt 0 r)
  | [], n, hn => by
    have h : encodeClause [] ++ r = false :: false :: r := by simp [encodeClause]
    rw [h, wt]
    simp [hn]
  | l :: c, n, hn => by
    have h : encodeClause (l :: c) ++ r = encodeLiteral l ++ (encodeClause c ++ r) := by
      simp [encodeClause]
    rw [h, wt_literal]
    by_cases h3 : n < 3
    · rw [wt_clause r c (n + 1) (by omega)]
      have e : (n + 1 + c.length ≤ 3) ↔ (n + (l :: c).length ≤ 3) := by
        simp only [List.length_cons]; omega
      simp [h3, e]
    · have e : ¬ (n + (c.length + 1) ≤ 3) := by omega
      simp [h3, e]

theorem wt_cnf : ∀ φ : CNF, wt 0 (encodeCNF φ) = true ↔ IsKCNF 3 φ
  | [] => by simp [encodeCNF, wt, IsKCNF]
  | c :: φ => by
    have h : encodeCNF (c :: φ) = encodeClause c ++ encodeCNF φ := by simp [encodeCNF]
    rw [h, wt_clause _ c 0 (by omega)]
    simp [wt_cnf φ, IsKCNF]

/-- Position inside a pair: at a pair boundary, after `true`, after `false`. -/
inductive Ph : Type
  | b | t | f
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{.b, .t, .f}, fun q => by cases q <;> simp⟩

/-- Transition of the width test. The state is the number of literals closed in the current
clause and the position inside a pair, or `none` after a rejection. Nothing is written. -/
def wD : Option (Fin 4 × Ph) → Bool → Option (Fin 4 × Ph) × Option Bool
  | none, _ => (none, none)
  | some (n, .b), true => (some (n, .t), none)
  | some (n, .b), false => (some (n, .f), none)
  | some (n, .t), _ => (some (n, .b), none)
  | some (_, .f), false => (some (⟨0, by omega⟩, .b), none)
  | some (n, .f), true =>
    (if h : n.val < 3 then some (⟨n.val + 1, by omega⟩, .b) else none, none)

end Width

def valid (word : List Bool) : Bool := WellFormed.wfB word && Width.wt 0 word

theorem valid_iff (word : List Bool) :
    valid word = true ↔ ∃ φ : CNF, encodeCNF φ = word ∧ IsKCNF 3 φ := by
  rw [valid, Bool.and_eq_true, WellFormed.wfB_iff]
  constructor
  · rintro ⟨⟨φ, rfl⟩, small⟩
    exact ⟨φ, rfl, (Width.wt_cnf φ).mp small⟩
  · rintro ⟨φ, rfl, small⟩
    exact ⟨⟨φ, rfl⟩, (Width.wt_cnf φ).mpr small⟩

end PEqualNP.PaddedClique.CanonicalGuard
