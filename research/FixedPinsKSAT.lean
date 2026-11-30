import PEqualNP.Library.L026
import Mathlib.Data.Nat.Size

namespace PEqualNP.ResolutionCover.RationalSimulation.FixedPinsKSAT

open PEqualNP.Search (Assignment CNF Clause IsKCNF KSAT encodeCNF)

variable {n : ℕ}

/-- A unit clause pins each variable in the initial segment to its input bit. -/
def pins (X : Fin n → Bool) : CNF :=
  (List.finRange n).map (fun i => [(i.val, X i)])

def pinned (F : CNF) (X : Fin n → Bool) : CNF :=
  F ++ pins X

-- The unit-clause layout uses the polarity slot from ThresholdCNF.pinCode.
private def pinLayout (i : Fin n) : List (Bool ⊕ Fin n) :=
  [.inl true, .inr i] ++
    (i.val.bits.flatMap fun b => [.inl true, .inl b]) ++
    [.inl false, .inl true, .inl false, .inl false]

/-- All signs of the fixed formula and all addresses are constants. The
polarity of each appended unit clause reads a single input. -/
def layout (F : CNF) (n : ℕ) : List (Bool ⊕ Fin n) :=
  (encodeCNF F).map Sum.inl ++ (List.finRange n).flatMap pinLayout

private theorem map_pinLayout (X : Fin n → Bool) (i : Fin n) :
    (pinLayout i).map (Sum.elim id X) = Search.encodeClause [(i.val, X i)] := by
  simp [pinLayout, Search.encodeClause, Search.encodeLiteral, List.map_flatMap, List.append_assoc]

theorem map_layout (F : CNF) (X : Fin n → Bool) :
    (layout F n).map (Sum.elim id X) = encodeCNF (pinned F X) := by
  simp [layout, pinned, pins, encodeCNF, List.map_flatMap, List.flatMap_map,
    List.flatMap_append, Function.comp_def, map_pinLayout]

def word (F : CNF) (X : Fin n → Bool) : List Bool :=
  (layout F n).map (Sum.elim id X)

theorem word_eq_encode (F : CNF) (X : Fin n → Bool) :
    word F X = encodeCNF (pinned F X) :=
  map_layout F X

theorem eval_pins_iff (a : Assignment) (X : Fin n → Bool) :
    Search.CNF.eval a (pins X) = true ↔ ∀ i : Fin n, a i.val = X i := by
  rw [Search.CNF.eval, List.all_eq_true]
  constructor
  · intro h i
    have member : [(i.val, X i)] ∈ pins X := List.mem_map.mpr ⟨i, by simp, rfl⟩
    have evaluation := h [(i.val, X i)] member
    simpa [Search.Clause.eval, Search.Literal.eval] using evaluation
  · intro correct c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    simp [Search.Clause.eval, Search.Literal.eval, correct i]

theorem eval_pinned_iff (F : CNF) (a : Assignment) (X : Fin n → Bool) :
    Search.CNF.eval a (pinned F X) = true ↔
      Search.CNF.eval a F = true ∧ ∀ i : Fin n, a i.val = X i := by
  have eval : Search.CNF.eval a (pinned F X) =
      (Search.CNF.eval a F && Search.CNF.eval a (pins X)) := by
    simp [pinned, Search.CNF.eval, List.all_append]
  rw [eval, Bool.and_eq_true, eval_pins_iff]

theorem pinned_isKCNF (F : CNF) (X : Fin n → Bool) (width : IsKCNF 3 F) :
    IsKCNF 3 (pinned F X) := by
  intro c hc
  rcases List.mem_append.mp hc with old | new
  · exact width c old
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp new
    simp

theorem ksat_iff (F : CNF) (X : Fin n → Bool) (width : IsKCNF 3 F) :
    word F X ∈ KSAT 3 ↔
      ∃ a : Assignment, Search.CNF.eval a F = true ∧ ∀ i : Fin n, a i.val = X i := by
  rw [word_eq_encode]
  constructor
  · rintro ⟨G, _, encoded, a, good⟩
    have eq : G = pinned F X := PEqualNP.Library.L026 encoded
    exact ⟨a, (eval_pinned_iff F a X).mp (eq ▸ good)⟩
  · rintro ⟨a, good, pinnedBits⟩
    exact ⟨pinned F X, pinned_isKCNF F X width, rfl, a, (eval_pinned_iff F a X).mpr ⟨good, pinnedBits⟩⟩

def occurrences (F : CNF) : ℕ :=
  F.flatten.length

private theorem flatMap_length_le {U V : Type} (xs : List U) (f : U → List V) (cap : ℕ)
    (each : ∀ x ∈ xs, (f x).length ≤ cap) :
    (xs.flatMap f).length ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have one := each x (by simp)
    have tail := ih (fun y hy => each y (by simp [hy]))
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem digits_length_le (i : ℕ) : i.bits.length ≤ i := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem literal_length_le (l : Search.Literal) {u : ℕ} (bound : l.1 ≤ u) :
    (Search.encodeLiteral l).length ≤ 4+2*u := by
  have digits := flatMap_length_le l.1.bits (fun b => [true,b]) 2 (by simp)
  have size := (digits_length_le l.1).trans bound
  simp only [Search.encodeLiteral, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Empty clauses still contribute their two closing bits. -/
theorem encode_length_le (F : CNF) (u : ℕ) (address : ∀ c ∈ F, ∀ l ∈ c, l.1 ≤ u) :
    (encodeCNF F).length ≤ 2*F.length+(4+2*u)*occurrences F := by
  induction F with
  | nil => simp [encodeCNF, occurrences]
  | cons c rest ih =>
    have clauses := flatMap_length_le c Search.encodeLiteral (4+2*u)
      (fun l h => literal_length_le l (address c (by simp) l h))
    have tail := ih (fun c hc l hl => address c (List.mem_cons_of_mem _ hc) l hl)
    have one : (Search.encodeClause c).length ≤ 2+(4+2*u)*c.length := by
      simp only [Search.encodeClause, List.length_append, List.length_cons, List.length_nil]
      rw [Nat.mul_comm (4+2*u)]
      omega
    simp only [encodeCNF, List.flatMap_cons, occurrences, List.flatten_cons,
      List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one] at *
    omega

private theorem pinLayout_length_le (i : Fin n) : (pinLayout i).length ≤ 6+2*n := by
  have digits := flatMap_length_le i.val.bits
    (fun b => ([Sum.inl true, Sum.inl b] : List (Bool ⊕ Fin n))) 2 (by simp)
  have bound := (digits_length_le i.val).trans i.isLt.le
  simp only [pinLayout, List.length_append, List.length_cons, List.length_nil]
  omega

theorem layout_length_le (F : CNF) (n u : ℕ)
    (address : ∀ c ∈ F, ∀ l ∈ c, l.1 ≤ u) :
    (layout F n).length ≤ 2*F.length+(4+2*u)*occurrences F+n*(6+2*n) := by
  have pinsBound := flatMap_length_le (List.finRange n) pinLayout (6+2*n)
    (fun i _ => pinLayout_length_le i)
  rw [List.length_finRange] at pinsBound
  simpa only [layout, List.length_append, List.length_map] using
    Nat.add_le_add (encode_length_le F u address) pinsBound

theorem word_length_le (F : CNF) (X : Fin n → Bool) (u : ℕ)
    (address : ∀ c ∈ F, ∀ l ∈ c, l.1 ≤ u) :
    (word F X).length ≤ 2*F.length+(4+2*u)*occurrences F+n*(6+2*n) := by
  simpa only [word, List.length_map] using layout_length_le F n u address

private theorem clauses_le_occurrences (F : CNF) (nonempty : ∀ c ∈ F, 0 < c.length) :
    F.length ≤ occurrences F := by
  induction F with
  | nil => simp [occurrences]
  | cons c rest ih =>
    have head := nonempty c (by simp)
    have tail := ih (fun x hx => nonempty x (List.mem_cons_of_mem _ hx))
    simp only [occurrences, List.flatten_cons, List.length_append, List.length_cons] at *
    omega

/-- For nonempty clauses, the bound only needs the occurrence count and
the largest allowed address. -/
theorem layout_length_le_of_nonempty (F : CNF) (n u : ℕ)
    (address : ∀ c ∈ F, ∀ l ∈ c, l.1 ≤ u) (nonempty : ∀ c ∈ F, 0 < c.length) :
    (layout F n).length ≤ (6+2*u)*occurrences F+n*(6+2*n) := by
  calc
    _ ≤ 2*F.length+(4+2*u)*occurrences F+n*(6+2*n) := layout_length_le F n u address
    _ ≤ 2*occurrences F+(4+2*u)*occurrences F+n*(6+2*n) :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (clauses_le_occurrences F nonempty)) _) _
    _ = _ := by rw [← Nat.add_mul, show 2+(4+2*u) = 6+2*u by omega]

end PEqualNP.ResolutionCover.RationalSimulation.FixedPinsKSAT
