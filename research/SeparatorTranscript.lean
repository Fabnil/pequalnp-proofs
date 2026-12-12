import Mathlib

namespace SeparatorTranscript

variable {α : Type*}

def Separates (U V : α → Prop) (S : α → Bool) : Prop :=
  (∀ q, U q → S q = true) ∧ (∀ q, V q → S q = false)

def Agrees (S : α → Bool) (answers : List (α × Bool)) : Prop :=
  ∀ a ∈ answers, S a.1 = a.2

def Obstruction (U V : α → Prop) (answers : List (α × Bool)) : Prop :=
  (∃ q, (q, true) ∈ answers ∧ (q, false) ∈ answers) ∨
  (∃ q, U q ∧ (q, false) ∈ answers) ∨
  (∃ q, V q ∧ (q, true) ∈ answers)

theorem extensible_iff_no_obstruction (U V : α → Prop)
    (disjoint : ∀ q, U q → ¬ V q) (answers : List (α × Bool)) :
    (∃ S, Separates U V S ∧ Agrees S answers) ↔ ¬ Obstruction U V answers := by
  classical
  constructor
  · rintro ⟨S, sep, agree⟩ obstruction
    rcases obstruction with ⟨q, yes, no⟩ | ⟨q, pos, no⟩ | ⟨q, neg, yes⟩
    · have isYes : S q = true := agree _ yes
      have isNo : S q = false := agree _ no
      simp [isYes] at isNo
    · have isNo : S q = false := agree _ no
      simp [sep.1 q pos] at isNo
    · have isYes : S q = true := agree _ yes
      simp [sep.2 q neg] at isYes
  · intro clear
    let S : α → Bool := fun q => decide (U q ∨ (q, true) ∈ answers)
    refine ⟨S, ⟨fun q pos => decide_eq_true (Or.inl pos), ?_⟩, ?_⟩
    · intro q neg
      apply decide_eq_false
      rintro (pos | yes)
      · exact disjoint q pos neg
      · exact clear (Or.inr (Or.inr ⟨q, neg, yes⟩))
    · rintro ⟨q, b⟩ h
      cases b
      · apply decide_eq_false
        rintro (pos | yes)
        · exact clear (Or.inr (Or.inl ⟨q, pos, h⟩))
        · exact clear (Or.inl ⟨q, yes, h⟩)
      · exact decide_eq_true (Or.inr h)

/-- Wrong answer transcripts can be ruled out individually by one conflict. -/
theorem all_feasible_leaves_iff (U V : α → Prop) (disjoint : ∀ q, U q → ¬ V q)
    (leaves : List (List (α × Bool) × Bool)) (correct : Bool) :
    (∀ S, Separates U V S → ∀ leaf ∈ leaves, Agrees S leaf.1 → leaf.2 = correct) ↔
    ∀ leaf ∈ leaves, leaf.2 ≠ correct → Obstruction U V leaf.1 := by
  classical
  constructor
  · intro valid leaf leafHere wrong
    by_contra unobstructed
    obtain ⟨S, sep, agree⟩ := (extensible_iff_no_obstruction U V disjoint leaf.1).mpr unobstructed
    exact wrong (valid S sep leaf leafHere agree)
  · intro valid S sep leaf leafHere agree
    by_contra wrong
    exact (extensible_iff_no_obstruction U V disjoint leaf.1).mp ⟨S, sep, agree⟩
      (valid leaf leafHere wrong)

def pin [DecidableEq α] (S : α → Bool) (coordinates : List (α × Bool)) (q : α) : Bool :=
  match coordinates.lookup q with
  | none => S q
  | some b => b

private theorem lookup_mem [DecidableEq α] {coordinates : List (α × Bool)}
    {q : α} {b : Bool} (eq : coordinates.lookup q = some b) : (q, b) ∈ coordinates := by
  obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp eq
  simp [same]

theorem pin_agrees [DecidableEq α] (S : α → Bool) {T : α → Bool}
    {coordinates : List (α × Bool)} (agrees : Agrees T coordinates) :
    Agrees (pin S coordinates) coordinates := by
  rintro ⟨q, b⟩ mem
  have present : (coordinates.lookup q).isSome :=
    List.lookup_isSome_iff.mpr ⟨(q, b), mem, by simp⟩
  unfold pin
  cases eq : coordinates.lookup q
  · simp [eq] at present
  · exact (agrees _ (lookup_mem eq)).symm.trans (agrees _ mem)

theorem pin_preserves_separator [DecidableEq α] {U V : α → Prop} {S T : α → Bool}
    (sepS : Separates U V S) (sepT : Separates U V T)
    {coordinates : List (α × Bool)} (agrees : Agrees T coordinates) :
    Separates U V (pin S coordinates) := by
  constructor <;> intro q mem <;> unfold pin <;> cases eq : coordinates.lookup q
  · exact sepS.1 q mem
  · have h := agrees _ (lookup_mem eq)
    exact h.symm.trans (sepT.1 q mem)
  · exact sepS.2 q mem
  · have h := agrees _ (lookup_mem eq)
    exact h.symm.trans (sepT.2 q mem)

theorem agrees_append {S : α → Bool} {a b : List (α × Bool)} :
    Agrees S (a ++ b) ↔ Agrees S a ∧ Agrees S b := by
  simp [Agrees, List.mem_append, or_imp, forall_and]

def FiniteUse {β : Type*} (M : (α → Bool) → β → Bool) : Prop :=
  ∀ S x, ∃ uses : List (α × Bool), Agrees S uses ∧
    ∀ T, Agrees T uses → M T x = M S x

/-- If every separator admits a correct program, one program works on a whole
    nonempty set of extensions of a fixed finite partial assignment. -/
theorem finite_prefix_diagonal {β : Type*} (U V : α → Prop)
    (disjoint : ∀ q, U q → ¬ V q) (truth : β → Bool)
    (M : ℕ → (α → Bool) → β → Bool) (finite : ∀ i, FiniteUse (M i))
    (cover : ∀ S, Separates U V S → ∃ i, ∀ x, M i S x = truth x) :
    ∃ (i : ℕ) (tr : List (α × Bool)),
      (∃ S, Separates U V S ∧ Agrees S tr) ∧
      ∀ S, Separates U V S → Agrees S tr → ∀ x, M i S x = truth x := by
  classical
  by_contra nowhere
  let Feasible (tr : List (α × Bool)) := ∃ S, Separates U V S ∧ Agrees S tr
  have empty : Feasible [] := by
    exact ⟨fun q => decide (U q),
      ⟨fun _ yes => decide_eq_true yes, fun q no => decide_eq_false fun yes => disjoint q yes no⟩,
      fun _ h => (List.not_mem_nil h).elim⟩
  have extend (i : ℕ) (tr : List (α × Bool)) (feasible : Feasible tr) :
      ∃ more, Feasible (tr ++ more) ∧
        ∃ x, ∀ S, Agrees S (tr ++ more) → M i S x ≠ truth x := by
    have fails : ∃ S, Separates U V S ∧ Agrees S tr ∧ ∃ x, M i S x ≠ truth x := by
      by_contra noFailure
      refine nowhere ⟨i, tr, feasible, fun S sep yes x => ?_⟩
      by_contra wrong
      exact noFailure ⟨S, sep, yes, x, wrong⟩
    obtain ⟨S, sep, past, x, wrong⟩ := fails
    obtain ⟨more, used, fixes⟩ := finite i S x
    refine ⟨more, ⟨S, sep, agrees_append.mpr ⟨past, used⟩⟩, x, ?_⟩
    intro T all
    rwa [fixes T (agrees_append.mp all).2]
  let grow (i : ℕ) (prev : {tr : List (α × Bool) // Feasible tr}) :
      {tr : List (α × Bool) // Feasible tr} :=
    let step := extend i prev.val prev.property
    ⟨prev.val ++ Classical.choose step, (Classical.choose_spec step).1⟩
  let sequence : ℕ → {tr : List (α × Bool) // Feasible tr} :=
    Nat.rec ⟨[], empty⟩ grow
  have step_subset (i : ℕ) : (sequence i).val ⊆ (sequence (i + 1)).val := by
    intro a ha
    exact List.mem_append.mpr (Or.inl ha)
  have subset (i j : ℕ) (hij : i ≤ j) : (sequence i).val ⊆ (sequence j).val :=
    (monotone_nat_of_le_succ (f := fun i => {a | a ∈ (sequence i).val}) step_subset) hij
  let S : α → Bool := fun q => decide (U q ∨ ∃ i, (q, true) ∈ (sequence i).val)
  have separates : Separates U V S := by
    refine ⟨fun _ pos => decide_eq_true (Or.inl pos), fun q neg => decide_eq_false ?_⟩
    rintro (pos | ⟨i, yes⟩)
    · exact disjoint q pos neg
    · obtain ⟨T, sepT, agreesT⟩ := (sequence i).property
      have accepts : T q = true := agreesT _ yes
      rw [sepT.2 q neg] at accepts
      contradiction
  have agrees (i : ℕ) : Agrees S (sequence i).val := by
    rintro ⟨q, reply⟩ h
    cases reply
    · apply decide_eq_false
      rintro (pos | ⟨j, yes⟩)
      · obtain ⟨T, sepT, agreesT⟩ := (sequence i).property
        have rejects : T q = false := agreesT _ h
        rw [sepT.1 q pos] at rejects
        contradiction
      · obtain ⟨T, _, agreesT⟩ := (sequence (max i j)).property
        have rejects : T q = false := agreesT _ (subset i (max i j) (le_max_left _ _) h)
        have accepts : T q = true := agreesT _ (subset j (max i j) (le_max_right _ _) yes)
        rw [accepts] at rejects
        contradiction
    · exact decide_eq_true (Or.inr ⟨i, h⟩)
  obtain ⟨i, correct⟩ := cover S separates
  obtain ⟨x, fails⟩ := (Classical.choose_spec
    (extend i (sequence i).val (sequence i).property)).2
  exact fails S (agrees (i + 1)) (correct x)

theorem uniform_with_finite_pins [DecidableEq α] {β : Type*} (U V : α → Prop)
    (disjoint : ∀ q, U q → ¬ V q) (truth : β → Bool)
    (M : ℕ → (α → Bool) → β → Bool) (finite : ∀ i, FiniteUse (M i))
    (cover : ∀ S, Separates U V S → ∃ i, ∀ x, M i S x = truth x) :
    ∃ (i : ℕ) (tr : List (α × Bool)),
      ∀ S, Separates U V S → ∀ x, M i (pin S tr) x = truth x := by
  obtain ⟨i, tr, ⟨T, st, agree⟩, correct⟩ := finite_prefix_diagonal U V disjoint truth M finite cover
  exact ⟨i, tr, fun S sep => correct (pin S tr) (pin_preserves_separator sep st agree) (pin_agrees S agree)⟩

/-- A common finite pinning gives a separate obstruction to each wrong leaf. -/
theorem uniform_refutation_of_wrong_leaves {β : Type*} (U V : α → Prop)
    (disjoint : ∀ q, U q → ¬ V q) (truth : β → Bool)
    (M : ℕ → (α → Bool) → β → Bool)
    (leaves : ℕ → β → List (List (α × Bool) × Bool))
    (enumerates : ∀ i S x, ∃ leaf ∈ leaves i x, Agrees S leaf.1)
    (sound : ∀ i S x leaf, leaf ∈ leaves i x → Agrees S leaf.1 → M i S x = leaf.2)
    (cover : ∀ S, Separates U V S → ∃ i, ∀ x, M i S x = truth x) :
    ∃ (i : ℕ) (pins : List (α × Bool)),
      (∃ S, Separates U V S ∧ Agrees S pins) ∧
      ∀ x leaf, leaf ∈ leaves i x → leaf.2 ≠ truth x →
        Obstruction U V (pins ++ leaf.1) := by
  classical
  have finite (i : ℕ) : FiniteUse (M i) := by
    intro S x
    obtain ⟨leaf, found, agree⟩ := enumerates i S x
    exact ⟨leaf.1, agree, fun T h => (sound i T x leaf found h).trans
      (sound i S x leaf found agree).symm⟩
  obtain ⟨i, pins, feasible, correct⟩ := finite_prefix_diagonal U V disjoint truth M finite cover
  refine ⟨i, pins, feasible, ?_⟩
  intro x leaf found wrong
  by_contra clear
  obtain ⟨S, sep, agrees⟩ :=
    (extensible_iff_no_obstruction U V disjoint (pins ++ leaf.1)).mpr clear
  obtain ⟨agreesPins, agreesLeaf⟩ := agrees_append.mp agrees
  exact wrong ((sound i S x leaf found agreesLeaf).symm.trans (correct S sep agreesPins x))

end SeparatorTranscript

theorem SeparatorTranscript.uniform_refutation_closed :
∀ (α β : Type) (U V : α → Prop) (truth : β → Bool)
  (M : ℕ → (α → Bool) → β → Bool)
  (L : ℕ → β → List (List (α × Bool) × Bool)),
  let sep := fun (S : α → Bool) =>
    (∀ q, U q → S q = true) ∧ (∀ q, V q → S q = false)
  let agrees := fun (S : α → Bool) (t : List (α × Bool)) =>
    ∀ a ∈ t, S a.1 = a.2
  let conflict := fun (t : List (α × Bool)) =>
    (∃ q, (q,true) ∈ t ∧ (q,false) ∈ t) ∨
    (∃ q, U q ∧ (q,false) ∈ t) ∨ (∃ q, V q ∧ (q,true) ∈ t)
  (∀ q, U q → ¬ V q) →
  (∀ i S x, ∃ l ∈ L i x, agrees S l.1) →
  (∀ i S x l, l ∈ L i x → agrees S l.1 → M i S x = l.2) →
  (∀ S, sep S → ∃ i, ∀ x, M i S x = truth x) →
  ∃ (i : ℕ) (pins : List (α × Bool)),
    (∃ S, sep S ∧ agrees S pins) ∧
    ∀ x l, l ∈ L i x → l.2 ≠ truth x → conflict (pins ++ l.1) := by
  intro α β U V truth M leaves
  dsimp only
  intro disjoint enumerates sound cover
  exact uniform_refutation_of_wrong_leaves U V disjoint truth M leaves enumerates sound cover
