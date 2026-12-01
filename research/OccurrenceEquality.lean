import ParityWitnessGraph

namespace PEqualNP.ResolutionCover.SliceComparator.OccurrenceCnf

open ParityWitnessGraph (CNF Holds)

variable {V : Type}

def uses [DecidableEq V] (F : CNF V) (v : V) : ℕ :=
  F.flatten.countP (fun l => decide (l.1 = v))

theorem holds_cons (x : V → Bool) (C : List (V × Bool)) (F : CNF V) :
    Holds x (C :: F) ↔ (∃ l ∈ C, x l.1 = l.2) ∧ Holds x F := by
  simp only [Holds, List.mem_cons, or_imp, forall_and, forall_eq]

theorem holds_append (x : V → Bool) (F G : CNF V) :
    Holds x (F ++ G) ↔ Holds x F ∧ Holds x G := by
  simp only [Holds, List.mem_append, or_imp, forall_and]

theorem holds_flatMap {I : Type} (x : V → Bool) (I₀ : List I) (F : I → CNF V) :
    Holds x (I₀.flatMap F) ↔ ∀ i ∈ I₀, Holds x (F i) := by
  constructor
  · intro valid i hi C hC
    exact valid C (List.mem_flatMap.mpr ⟨i, hi, hC⟩)
  · intro valid C hC
    obtain ⟨i, hi, inBlock⟩ := List.mem_flatMap.mp hC
    exact valid i hi C inBlock

@[simp] theorem uses_append [DecidableEq V] (F G : CNF V) (v : V) :
    uses (F ++ G) v = uses F v + uses G v := by
  simp [uses]

def implication (a b : V) : List (V × Bool) := [(a, false), (b, true)]

theorem implication_iff (x : V → Bool) (a b : V) :
    (∃ l ∈ implication a b, x l.1 = l.2) ↔ x a ≤ x b := by
  cases ha : x a <;> cases hb : x b <;> simp [implication, ha, hb]

/-- Implications from the first endpoint through the list to the last endpoint. -/
def chain (a : V) : List V → V → CNF V
  | [], b => [implication a b]
  | c::rest, b => implication a c :: chain c rest b

theorem chain_implies (x : V → Bool) (a : V) (rest : List V) (b : V)
    (valid : Holds x (chain a rest b)) :
    x a ≤ x b ∧ ∀ c ∈ rest, x a ≤ x c ∧ x c ≤ x b := by
  induction rest generalizing a with
  | nil =>
    exact ⟨(implication_iff x a b).mp ((holds_cons _ _ _).mp valid).1, by simp⟩
  | cons c rest ih =>
    obtain ⟨edge, ends⟩ := (holds_cons _ _ _).mp valid
    have first := (implication_iff x a c).mp edge
    obtain ⟨last, middle⟩ := ih c ends
    refine ⟨first.trans last, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | later
    · exact ⟨first,last⟩
    · exact ⟨first.trans (middle d later).1,(middle d later).2⟩

theorem holds_chain_of_constant (x : V → Bool) (a : V) (rest : List V) (b : V)
    (ends : x b = x a) (values : ∀ c ∈ rest, x c = x a) :
    Holds x (chain a rest b) := by
  induction rest generalizing a with
  | nil =>
    exact (holds_cons _ _ _).mpr ⟨(implication_iff x a b).mpr (le_of_eq ends.symm),
      fun _ h => (List.not_mem_nil h).elim⟩
  | cons c rest ih =>
    have hc : x c = x a := values c (by simp)
    exact (holds_cons _ _ _).mpr ⟨(implication_iff x a c).mpr (le_of_eq hc.symm),
      ih c (ends.trans hc.symm) (fun d hd => (values d (by simp [hd])).trans hc.symm)⟩

def equalityCycle (a : V) (rest : List V) : CNF V :=
  if rest.isEmpty then [] else chain a rest a

theorem holds_equalityCycle_iff (x : V → Bool) (a : V) (rest : List V) :
    Holds x (equalityCycle a rest) ↔ ∀ c ∈ rest, x c = x a := by
  cases rest with
  | nil => simp [equalityCycle, Holds]
  | cons c rest =>
    simp only [equalityCycle, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro valid d hd
      obtain ⟨out, back⟩ := (chain_implies x a _ a valid).2 d hd
      exact le_antisymm back out
    · exact holds_chain_of_constant x a _ a rfl

private theorem uses_chain [DecidableEq V] (a : V) (rest : List V) (b v : V) :
    uses (chain a rest b) v =
      (if a = v then 1 else 0) + 2 * rest.count v + (if b = v then 1 else 0) := by
  induction rest generalizing a with
  | nil => by_cases h : a = v <;> by_cases k : b = v <;> simp [uses, chain, implication, h, k]
  | cons c rest ih =>
    have split : uses (chain a (c::rest) b) v =
        uses [implication a c] v + uses (chain c rest b) v :=
      uses_append [implication a c] _ v
    rw [split, ih]
    by_cases h : a = v <;> by_cases k : c = v <;> by_cases q : b = v <;>
      simp [uses, implication, h, k, q] <;> omega

theorem uses_equalityCycle_le [DecidableEq V] (a : V) (rest : List V)
    (distinct : (a::rest).Nodup) (v : V) :
    uses (equalityCycle a rest) v ≤ if v ∈ a::rest then 2 else 0 := by
  cases rest with
  | nil => simp [equalityCycle, uses]
  | cons c rest =>
    simp only [equalityCycle, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [uses_chain]
    have parts := List.nodup_cons.mp distinct
    by_cases h : v = a
    · subst v
      simp [parts.1, List.count_eq_zero_of_not_mem]
    · by_cases inside : v ∈ c::rest
      · have count := List.count_eq_one_of_mem parts.2 inside
        simp [h, Ne.symm h, inside, count]
      · have count := List.count_eq_zero_of_not_mem inside
        simp [h, Ne.symm h, inside, count]

theorem equalityCycle_width (a : V) (rest : List V) :
    ∀ C ∈ equalityCycle a rest, C.length = 2 := by
  have chainWidth (a b : V) (rest : List V) : ∀ C ∈ chain a rest b, C.length = 2 := by
    induction rest generalizing a with
    | nil => simp [chain, implication]
    | cons c rest ih =>
      intro C member
      rcases List.mem_cons.mp member with rfl | later
      · rfl
      · exact ih c C later
  intro C member
  by_cases no : rest.isEmpty
  · simp [equalityCycle, no] at member
  · exact chainWidth a a rest C (by simpa [equalityCycle, no] using member)

end PEqualNP.ResolutionCover.SliceComparator.OccurrenceCnf
