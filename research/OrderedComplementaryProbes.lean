import Mathlib.Order.Monotone.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Find

namespace PEqualNP.ResolutionCover.OrderedComplementaryProbes

variable {X : Type*}

def run (word : List (X → X)) (state : X) : X :=
  word.foldl (fun current step => step current) state

private theorem run_append (left right : List (X → X)) (state : X) :
    run (left ++ right) state = run right (run left state) := by
  simp [run, List.foldl_append]

variable [PartialOrder X]

private theorem run_mono (word : List (X → X))
    (ordered : ∀ step ∈ word, Monotone step) : Monotone (run word) := by
  induction word with
  | nil => exact monotone_id
  | cons step tail ih =>
    exact (ih fun f hf => ordered f (List.mem_cons_of_mem _ hf)).comp
      (ordered step (List.mem_cons_self ..))

variable [BoundedOrder X]

def Coherent (word : List (X → X)) (cut : Nat → X → Bool) : Prop :=
  cut 0 ⊥ = true ∧ cut word.length ⊤ = false ∧
    ∀ (t : Nat) (inRange : t < word.length) (q : X),
      cut t q = true → cut (t + 1) (word[t] q) = true

private theorem union_coherent {word : List (X → X)} {c d : Nat → X → Bool}
    (hc : Coherent word c) (hd : Coherent word d) :
    Coherent word (fun t q => c t q || d t q) := by
  refine ⟨by simp [hc.1], by simp [hc.2.1, hd.2.1], ?_⟩
  intro t bound q accepted
  simp only [Bool.or_eq_true_eq_eq_true_or_eq_true] at accepted ⊢
  exact accepted.imp (hc.2.2 t bound q) (hd.2.2 t bound q)

variable [DecidableEq X]

def backward (word : List (X → X)) (t : Nat) (q : X) : Bool :=
  decide (run (word.drop t) q ≠ ⊤)

/-- The label checks the terminal state of the suffix starting at the query. -/
theorem backward_coherent {word : List (X → X)} (safe : run word ⊥ ≠ ⊤) :
    Coherent word (backward word) := by
  refine ⟨by simpa [backward], by simp [backward, run], ?_⟩
  intro t bound q accepted
  unfold backward at accepted ⊢
  rw [List.drop_eq_getElem_cons bound] at accepted
  exact accepted

omit [DecidableEq X] in
private theorem cuts_agree_of_opposite {word : List (X → X)}
    {i j : Nat} {p q : X}
    (opposite : ∀ c, Coherent word c → c i p ≠ c j q)
    {c d : Nat → X → Bool} (hc : Coherent word c) (hd : Coherent word d) :
    c i p = d i p ∧ c j q = d j q := by
  have cne := opposite c hc
  have dne := opposite d hd
  have joinNe : (c i p || d i p) ≠ (c j q || d j q) :=
    opposite _ (union_coherent hc hd)
  cases hci : c i p <;> cases hcj : c j q <;>
    cases hdi : d i p <;> cases hdj : d j q <;> simp_all

omit [BoundedOrder X] [DecidableEq X] in
private theorem suffix_mono (word : List (X → X))
    (ordered : ∀ step ∈ word, Monotone step) (t : Nat) :
    Monotone (run (word.drop t)) :=
  run_mono _ fun step member => ordered step (List.mem_of_mem_drop member)

omit [DecidableEq X] in
theorem suffix_bottom_safe {word : List (X → X)}
    (ordered : ∀ step ∈ word, Monotone step) (safe : run word ⊥ ≠ ⊤) (t : Nat) :
    run (word.drop t) ⊥ ≠ ⊤ := by
  intro bottomHits
  apply safe
  apply le_antisymm le_top
  calc
    ⊤ = run (word.drop t) ⊥ := bottomHits.symm
    _ ≤ run (word.drop t) (run (word.take t) ⊥) := suffix_mono word ordered t bot_le
    _ = run word ⊥ := by rw [← run_append, List.take_append_drop]

omit [DecidableEq X] in
theorem suffix_top_of_earlier_hit {word : List (X → X)}
    (ordered : ∀ step ∈ word, Monotone step) {i j : Nat} (later : i ≤ j)
    {p : X} (hits : run (word.drop i) p = ⊤) :
    run (word.drop j) ⊤ = ⊤ := by
  have dropEq : (word.drop i).drop (j - i) = word.drop j := by
    rw [List.drop_drop]
    congr 1
    omega
  apply le_antisymm le_top
  calc
    ⊤ = run (word.drop j) (run ((word.drop i).take (j - i)) p) := by
      rw [← dropEq, ← run_append, List.take_append_drop, hits]
    _ ≤ run (word.drop j) ⊤ := suffix_mono word ordered j le_top

omit [DecidableEq X] in
/-- Before a single boundary all suffixes are safe from every state.
At and after the boundary the largest state reaches the forbidden finish. -/
theorem forbidden_suffix_threshold (word : List (X → X))
    (ordered : ∀ step ∈ word, Monotone step) :
    ∃ h : Nat, h ≤ word.length ∧
      (∀ t < h, ∀ q : X, run (word.drop t) q ≠ ⊤) ∧
      (∀ t, h ≤ t → run (word.drop t) ⊤ = ⊤) := by
  classical
  have terminal : run (word.drop word.length) (⊤ : X) = ⊤ := by simp [run]
  have hit : ∃ t, run (word.drop t) (⊤ : X) = ⊤ := ⟨word.length, terminal⟩
  refine ⟨Nat.find hit, Nat.find_min' hit terminal, ?_, ?_⟩
  · intro t early q reaches
    have topHits := suffix_top_of_earlier_hit ordered (le_refl t) reaches
    exact (Nat.not_le_of_lt early) (Nat.find_min' hit topHits)
  · intro t later
    exact suffix_top_of_earlier_hit ordered later (Nat.find_spec hit)

private theorem eq_not_of_ne {a b : Bool} (different : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- Opposite labels force both end outcomes in the image of the later
suffix. Evaluating that suffix recovers the two labels. -/
theorem complementary_probe_suffix (word : List (X → X))
    (ordered : ∀ step ∈ word, Monotone step) (safe : run word ⊥ ≠ ⊤)
    (i j : Nat) (p q : X)
    (opposite : ∀ c, Coherent word c → c i p ≠ c j q) :
    let t := max i j
    let state := if i ≤ j then q else p
    let finish := run (word.drop t)
    let value := decide (finish state ≠ ⊤)
    finish ⊥ ≠ ⊤ ∧ finish ⊤ = ⊤ ∧
      ∀ c, Coherent word c →
        (c i p, c j q) = if i ≤ j then (!value, value) else (value, !value) := by
  have valid := backward_coherent safe
  have bOpp := opposite _ valid
  have oneHits : run (word.drop i) p = ⊤ ∨ run (word.drop j) q = ⊤ := by
    by_cases first : run (word.drop i) p = ⊤
    · exact Or.inl first
    by_cases second : run (word.drop j) q = ⊤
    · exact Or.inr second
    · exact False.elim (bOpp (by simp [backward, first, second]))
  refine ⟨suffix_bottom_safe ordered safe _, ?_, ?_⟩
  · rcases oneHits with first | second
    · exact suffix_top_of_earlier_hit ordered (le_max_left _ _) first
    · exact suffix_top_of_earlier_hit ordered (le_max_right _ _) second
  · intro c hc
    obtain ⟨first, second⟩ := cuts_agree_of_opposite opposite hc valid
    rw [first, second]
    by_cases iFirst : i ≤ j
    · simp only [iFirst, max_eq_right iFirst, ite_true]
      exact Prod.ext (eq_not_of_ne bOpp) rfl
    · simp only [iFirst, max_eq_left (le_of_not_ge iFirst), ite_false]
      exact Prod.ext rfl (eq_not_of_ne bOpp.symm)

/-- A self-contained statement for a finite word on any bounded ordered set. -/
theorem paired_labels_force_rank_two_suffix {Y : Type*} [PartialOrder Y] [BoundedOrder Y]
    [DecidableEq Y] (word : List (Y → Y)) (ordered : ∀ step ∈ word, Monotone step)
    (i j : Nat) (p q : Y) :
    let run := fun (steps : List (Y → Y)) state =>
      steps.foldl (fun current step => step current) state
    let coherent := fun (cut : Nat → Y → Bool) =>
      cut 0 ⊥ = true ∧ cut word.length ⊤ = false ∧
        ∀ (t : Nat) (inRange : t < word.length) (x : Y),
          cut t x = true → cut (t + 1) (word[t] x) = true
    let finish := run (word.drop (max i j))
    let value := decide (finish (if i ≤ j then q else p) ≠ ⊤)
    run word ⊥ ≠ ⊤ → (∀ cut, coherent cut → cut i p ≠ cut j q) →
      finish ⊥ ≠ ⊤ ∧ finish ⊤ = ⊤ ∧
        ∀ cut, coherent cut →
          (cut i p, cut j q) = if i ≤ j then (!value, value) else (value, !value) := by
  exact fun safe opposite => complementary_probe_suffix word ordered safe i j p q opposite

end PEqualNP.ResolutionCover.OrderedComplementaryProbes
