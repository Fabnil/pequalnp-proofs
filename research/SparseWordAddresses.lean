import Mathlib

namespace SparseWordAddresses

/-- The weights are listed in reverse construction order. -/
def Separated : List ℕ → Prop
  | [] => True
  | d :: ds => ds.sum + 1 ≤ d ∧ Separated ds

def sparseWord : List ℕ → List Bool
  | [] => [true]
  | d :: ds =>
    let left := sparseWord ds
    left ++ List.replicate (d - left.length) false ++ left

def SubsetSum : List ℕ → ℕ → Prop
  | [], t => t = 0
  | d :: ds, t => SubsetSum ds t ∨ ∃ j, t = d + j ∧ SubsetSum ds j

theorem sparseWord_length (ds : List ℕ) (sep : Separated ds) :
    (sparseWord ds).length = ds.sum + 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨bound, tail⟩ := sep
    simp only [sparseWord, List.length_append, List.length_replicate, List.sum_cons, ih tail]
    omega

private theorem one_extend (left : List Bool) (d t : ℕ) (h : left.length ≤ d) :
    (left ++ List.replicate (d-left.length) false ++ left)[t]? = some true ↔
      left[t]? = some true ∨ ∃ j, t = d+j ∧ left[j]? = some true := by
  let first := left ++ List.replicate (d-left.length) false
  have length : first.length = d := by
    simp [first]
    omega
  change (first ++ left)[t]? = some true ↔ _
  by_cases before : t < d
  · rw [List.getElem?_append_left (by simpa [length] using before)]
    have notAfter : ¬ ∃ j, t = d+j ∧ left[j]? = some true := by
      rintro ⟨j, hj, _⟩
      omega
    simp only [notAfter, or_false]
    by_cases inLeft : t < left.length
    · rw [show first[t]? = left[t]? from List.getElem?_append_left inLeft]
    · have none : left[t]? = none := List.getElem?_eq_none (by omega)
      rw [none]
      unfold first
      rw [List.getElem?_append_right (by omega)]
      simp [List.getElem?_replicate]
  · rw [List.getElem?_append_right (by simpa [length] using Nat.le_of_not_gt before), length]
    have none : left[t]? = none := List.getElem?_eq_none (by omega)
    simp only [none, reduceCtorEq, false_or]
    constructor
    · intro one
      exact ⟨t-d, by omega, one⟩
    · rintro ⟨j, rfl, one⟩
      simpa using one

theorem sparseWord_ones (ds : List ℕ) (sep : Separated ds) (t : ℕ) :
    (sparseWord ds)[t]? = some true ↔ SubsetSum ds t := by
  induction ds generalizing t with
  | nil => cases t <;> simp [sparseWord, SubsetSum]
  | cons d ds ih =>
    obtain ⟨bound, tail⟩ := sep
    simp only [sparseWord, SubsetSum]
    rw [one_extend _ _ _ (by simpa [sparseWord_length ds tail] using bound)]
    simp only [ih tail]

abbrev State := Fin 3
def lower (b : Bool) : State := if b then 1 else 0
def upper (b : Bool) : State := if b then 2 else 1

def step : Bool → Bool → State → State
  | false, false => ![0,1,1]
  | false, true => ![1,2,2]
  | true, false => ![0,0,1]
  | true, true => ![1,1,2]

theorem step_monotone (a b : Bool) : Monotone (step a b) := by
  change ∀ q r : State, q ≤ r → step a b q ≤ step a b r
  cases a <;> cases b <;> decide
@[simp] theorem lower_step (a b : Bool) : step a b (lower a) = lower b := by
  cases a <;> cases b <;> decide
@[simp] theorem upper_step (a b : Bool) : step a b (upper a) = upper b := by
  cases a <;> cases b <;> decide
theorem tracks_distinct (a : Bool) : lower a ≠ upper a := by cases a <;> decide

def links (a : Bool) : List Bool → List (State → State)
  | [] => []
  | b :: bs => step a b :: links b bs

@[simp] theorem links_length (a : Bool) (bs : List Bool) : (links a bs).length = bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [links, ih]

theorem links_ordered (a : Bool) (bs : List Bool) : ∀ f ∈ links a bs, Monotone f := by
  induction bs generalizing a with
  | nil => simp [links]
  | cons b bs ih =>
    intro f h
    rcases List.mem_cons.mp h with rfl | h
    · exact step_monotone a b
    · exact ih b f h

def finalBit (a : Bool) : List Bool → Bool
  | [] => a
  | b :: bs => finalBit b bs

def run (w : List (State → State)) (q : State) : State :=
  w.foldl (fun q f => f q) q

@[simp] theorem run_cons (f : State → State) (w : List (State → State)) (q : State) :
    run (f :: w) q = run w (f q) := rfl
@[simp] theorem lower_run (a : Bool) (bs : List Bool) :
    run (links a bs) (lower a) = lower (finalBit a bs) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [links, finalBit, ih]
@[simp] theorem upper_run (a : Bool) (bs : List Bool) :
    run (links a bs) (upper a) = upper (finalBit a bs) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [links, finalBit, ih]

def rank (f : State → State) : ℕ := (Finset.univ.image f).card
theorem step_rank (a b : Bool) : rank (step a b) = 2 := by cases a <;> cases b <;> decide

theorem nonempty_link_rank (a b : Bool) (bs : List Bool) :
    rank (run (links a (b :: bs))) = 2 := by
  have maps : run (links a (b :: bs)) = run (links b bs) ∘ step a b := rfl
  have leTwo : rank (run (links a (b :: bs))) ≤ 2 := by
    rw [maps, rank, ← Finset.image_image, ← step_rank a b]
    exact Finset.card_image_le
  have memLower : lower (finalBit a (b :: bs)) ∈ Finset.univ.image (run (links a (b :: bs))) :=
    Finset.mem_image.mpr ⟨lower a, Finset.mem_univ _, lower_run a _⟩
  have memUpper : upper (finalBit a (b :: bs)) ∈ Finset.univ.image (run (links a (b :: bs))) :=
    Finset.mem_image.mpr ⟨upper a, Finset.mem_univ _, upper_run a _⟩
  have subset : {lower (finalBit a (b :: bs)), upper (finalBit a (b :: bs))} ⊆
      Finset.univ.image (run (links a (b :: bs))) := by
    intro q h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact memLower
    · have eq := Finset.mem_singleton.mp h
      subst q
      exact memUpper
  have high : 2 ≤ rank (run (links a (b :: bs))) := by
    simpa [rank, tracks_distinct] using Finset.card_le_card subset
  exact le_antisymm leTwo high

theorem links_take (a : Bool) (bs : List Bool) (k : ℕ) :
    (links a bs).take k = links a (bs.take k) := by
  induction bs generalizing a k with
  | nil => simp [links]
  | cons b bs ih =>
    cases k with
    | zero => rfl
    | succ n => simp [links, ih]

theorem links_slice_rank (a : Bool) (bs : List Bool) (i k : ℕ)
    (present : i < bs.length) (positive : 0 < k) :
    rank (run (((links a bs).drop i).take k)) = 2 := by
  induction i generalizing a bs with
  | zero =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases k with
      | zero => contradiction
      | succ k =>
        rw [List.drop_zero, links_take]
        exact nonempty_link_rank a b (bs.take k)
  | succ i ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      change rank (run (((links b bs).drop i).take k)) = 2
      exact ih b bs (by simp only [List.length_cons] at present; omega)

def Coherent (C : ℕ → State → Prop) (t : ℕ) : List (State → State) → Prop
  | [] => True
  | f :: fs => (∀ q, C t q → C (t+1) (f q)) ∧ Coherent C (t+1) fs

private theorem upper_excluded (C : ℕ → State → Prop) (t : ℕ) (a : Bool) (bs : List Bool)
    (coherent : Coherent C t (links a bs))
    (excluded : ¬ C (t+bs.length) (upper (finalBit a bs))) : ¬ C t (upper a) := by
  induction bs generalizing t a with
  | nil => simpa [finalBit] using excluded
  | cons b bs ih =>
    intro inCut
    have closed : (∀ q, C t q → C (t+1) (step a b q)) ∧
        Coherent C (t+1) (links b bs) := coherent
    have endBad : ¬ C (t+1+bs.length) (upper (finalBit b bs)) := by
      have order : t+1+bs.length = t+(b::bs).length := by simp; omega
      rw [order]
      exact excluded
    exact ih (t+1) b closed.2 endBad (by simpa using closed.1 _ inCut)

/-- Every coherent cut has the original bit at state 1, even at layer zero. -/
theorem forced_label (C : ℕ → State → Prop) (t i : ℕ) (a : Bool) (bs : List Bool)
    (valid : i < bs.length + 1)
    (coherent : Coherent C t (links a bs)) (reached : C t (lower a))
    (excluded : ¬ C (t+bs.length) (upper (finalBit a bs))) :
    C (t+i) 1 ↔ (a :: bs)[i]? = some true := by
  induction bs generalizing t i a with
  | nil =>
    have eq : i = 0 := by simpa using valid
    subst i
    cases a
    · simpa [upper, finalBit] using excluded
    · simpa [lower] using reached
  | cons b bs ih =>
    cases i with
    | zero =>
      cases a
      · simpa [upper] using upper_excluded C t false (b :: bs) coherent excluded
      · simpa [lower] using reached
    | succ i =>
      have closed : (∀ q, C t q → C (t+1) (step a b q)) ∧
          Coherent C (t+1) (links b bs) := coherent
      have next : C (t+1) (lower b) := by simpa using closed.1 _ reached
      have endBad : ¬ C (t+1+bs.length) (upper (finalBit b bs)) := by
        have order : t+1+bs.length = t+(b::bs).length := by simp; omega
        rw [order]
        exact excluded
      have hi : i < bs.length + 1 := by simp only [List.length_cons] at valid; omega
      have order : t+(i+1) = (t+1)+i := by omega
      simpa [order] using ih (t+1) i b hi closed.2 next endBad

theorem links_append (a b : Bool) (xs ys : List Bool) :
    links a (xs ++ b :: ys) =
      links a xs ++ [step (finalBit a xs) b] ++ links b ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [links, finalBit, ih, List.cons_append]

theorem finalBit_append (a b : Bool) (xs ys : List Bool) :
    finalBit a (xs ++ b :: ys) = finalBit b ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih x

structure BitWord where
  first : Bool
  rest : List Bool

def BitWord.append (a b : BitWord) : BitWord :=
  ⟨a.first, a.rest ++ b.first :: b.rest⟩

def BitWord.ends (w : BitWord) : Bool × Bool := (w.first, finalBit w.first w.rest)
def BitWord.transitions (w : BitWord) : List (State → State) := links w.first w.rest

theorem BitWord.ends_append (a b : BitWord) :
    (a.append b).ends = (a.ends.1, b.ends.2) := by
  simp [BitWord.append, BitWord.ends, finalBit_append]

theorem BitWord.transitions_append (a b : BitWord) :
    (a.append b).transitions =
      a.transitions ++ [step a.ends.2 b.ends.1] ++ b.transitions := by
  exact links_append a.first b.first a.rest b.rest

inductive Grammar (Rule : ℕ → Type) : ℕ → Type where
  | empty : Grammar Rule 0
  | extend {n} (previous : Grammar Rule n) (rule : Rule n) : Grammar Rule (n + 1)

def Grammar.eval {Rule : ℕ → Type} {α : Type}
    (interpret : ∀ {n}, Rule n → (Fin n → α) → α) {n} :
    Grammar Rule n → Fin n → α
  | .empty => Fin.elim0
  | .extend earlier rule =>
    Fin.lastCases (interpret rule (earlier.eval interpret)) (earlier.eval interpret)

inductive BitRule (n : ℕ)
  | bit (b : Bool)
  | concat (left right : Fin n)

def bitRule {n} (rule : BitRule n) (look : Fin n → BitWord) : BitWord :=
  match rule with
  | .bit b => ⟨b, []⟩
  | .concat l r => (look l).append (look r)

def endsRule {n} (rule : BitRule n) (look : Fin n → Bool × Bool) : Bool × Bool :=
  match rule with
  | .bit b => (b, b)
  | .concat l r => ((look l).1, (look r).2)

inductive EdgeRule (n : ℕ)
  | empty
  | join (left : Fin n) (edge : State → State) (right : Fin n)

def edgesRule {n} (rule : EdgeRule n) (look : Fin n → List (State → State)) :
    List (State → State) :=
  match rule with
  | .empty => []
  | .join l f r => look l ++ [f] ++ look r

def compile {n} : Grammar BitRule n → Grammar EdgeRule n
  | .empty => .empty
  | .extend earlier rule => .extend (compile earlier) (compileRule rule (earlier.eval endsRule))
where compileRule {n} (rule : BitRule n) (ends : Fin n → Bool × Bool) : EdgeRule n :=
  match rule with
  | .bit _ => .empty
  | .concat l r => .join l (step (ends l).2 (ends r).1) r

theorem eval_ends {n} (G : Grammar BitRule n) (i : Fin n) :
    G.eval endsRule i = (G.eval bitRule i).ends := by
  induction G with
  | empty => exact Fin.elim0 i
  | @extend n earlier rule ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases rule with
      | bit b => simp [Grammar.eval, bitRule, endsRule, BitWord.ends, finalBit]
      | concat l r => simp [Grammar.eval, bitRule, endsRule, ih, BitWord.ends_append]
    · simpa [Grammar.eval] using ih j

/-- One ternary edge rule replaces each binary bit rule. -/
theorem eval_compile {n} (G : Grammar BitRule n) (i : Fin n) :
    (compile G).eval edgesRule i = (G.eval bitRule i).transitions := by
  induction G with
  | empty => exact Fin.elim0 i
  | @extend n earlier rule ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases rule with
      | bit b => simp [compile, compile.compileRule, Grammar.eval, bitRule, edgesRule,
          BitWord.transitions, links]
      | concat l r => simp [compile, compile.compileRule, Grammar.eval, bitRule, edgesRule,
          ih, eval_ends, BitWord.transitions_append]
    · simpa [compile, Grammar.eval] using ih j

theorem compiled_forced {n} (G : Grammar BitRule n) (i : Fin n)
    (startBit : (G.eval bitRule i).first = true)
    (lastBit : (G.eval bitRule i).ends.2 = true) :
    let w := G.eval bitRule i
    let g := (compile G).eval edgesRule i
    (∀ f ∈ g, Monotone f) ∧ g.length = w.rest.length ∧ run g 1 = 1 ∧
      (∀ j < w.rest.length, ∀ k > 0, rank (run ((g.drop j).take k)) = 2) ∧
      ∀ C : ℕ → State → Prop, Coherent C 0 g → C 0 1 → ¬ C w.rest.length 2 →
        ∀ t < w.rest.length + 1, C t 1 ↔ (w.first :: w.rest)[t]? = some true := by
  dsimp only
  let w := G.eval bitRule i
  have hfirst : w.first = true := startBit
  have hlast : finalBit w.first w.rest = true := lastBit
  rw [eval_compile]
  change (∀ f ∈ links w.first w.rest, Monotone f) ∧
    (links w.first w.rest).length = w.rest.length ∧
    run (links w.first w.rest) 1 = 1 ∧ _ ∧ _
  refine ⟨links_ordered w.first w.rest, links_length w.first w.rest, ?_,
    fun j present k positive => links_slice_rank w.first w.rest j k present positive,
    fun C coherent start finish t valid => ?_⟩
  · have hout := lower_run w.first w.rest
    rw [hlast] at hout
    simpa [hfirst, lower] using hout
  · have hstart : C 0 (lower w.first) := by simpa [hfirst, lower] using start
    have hfinish : ¬ C (0+w.rest.length) (upper (finalBit w.first w.rest)) := by
      simpa [hlast, upper] using finish
    simpa using forced_label C 0 t w.first w.rest valid coherent hstart hfinish

theorem sparseWord_ends (ds : List ℕ) :
    ∃ bs, sparseWord ds = true :: bs ∧ finalBit true bs = true := by
  induction ds with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons d ds ih =>
    obtain ⟨bs, hword, hlast⟩ := ih
    let gap := List.replicate (d - (true :: bs).length) false
    refine ⟨(bs ++ gap) ++ true :: bs, ?_, ?_⟩
    · simp [sparseWord, hword, gap, List.cons_append, List.append_assoc]
    · rw [finalBit_append]
      exact hlast

/-- For an SLP representing the sparse word, the forced label is the
    subset-sum predicate at the unshifted position. -/
theorem compiled_subset_sums {n} (G : Grammar BitRule n) (i : Fin n) (ds : List ℕ)
    (sep : Separated ds)
    (value : let w := G.eval bitRule i; w.first :: w.rest = sparseWord ds) :
    let g := (compile G).eval edgesRule i
    (∀ f ∈ g, Monotone f) ∧ g.length = ds.sum ∧ run g 1 = 1 ∧
      (∀ j < ds.sum, ∀ k > 0, rank (run ((g.drop j).take k)) = 2) ∧
      ∀ C : ℕ → State → Prop, Coherent C 0 g → C 0 1 → ¬ C ds.sum 2 →
        ∀ t < ds.sum + 1, C t 1 ↔ SubsetSum ds t := by
  dsimp only at value ⊢
  let w := G.eval bitRule i
  change w.first :: w.rest = sparseWord ds at value
  obtain ⟨bs, word, last⟩ := sparseWord_ends ds
  have ⟨hfirst, hrest⟩ := List.cons.inj (value.trans word)
  have hlast : w.ends.2 = true := by simpa [BitWord.ends, hfirst, hrest] using last
  have length : w.rest.length = ds.sum := by
    have lengthEq := congrArg List.length value
    rw [sparseWord_length ds sep] at lengthEq
    simp only [List.length_cons] at lengthEq
    omega
  obtain ⟨mono, gLength, safe, ranks, forced⟩ := compiled_forced G i hfirst hlast
  refine ⟨mono, gLength.trans length, safe, ?_, ?_⟩
  · intro j hj k hk
    exact ranks j (length.symm ▸ hj) k hk
  · intro C closed start finish t ht
    have atEnd : ¬ C w.rest.length 2 := by simpa [length] using finish
    have valid : t < w.rest.length + 1 := by simpa [length] using ht
    have cut : C t 1 ↔ (w.first :: w.rest)[t]? = some true :=
      forced C closed start atEnd t valid
    rw [value] at cut
    exact cut.trans (sparseWord_ones ds sep t)

end SparseWordAddresses
