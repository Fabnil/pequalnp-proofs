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

theorem OG.Scf202e1faefe9349463bc457529de24b :
  ∀ (Q X : Type) (yes no : Q → Prop) (target : X → Bool) (run : ℕ → (Q → Bool) → X → Bool) (logs : ℕ → X → List (List (Q × Bool) × Bool)),
  let fits := fun (O : Q → Bool) (r : List (Q × Bool)) => ∀ e ∈ r, O e.1 = e.2;
  let splits := fun (O : Q → Bool) => (∀ z, no z → O z = false) ∧ (∀ z, yes z → O z = true);
  let clash := fun (r : List (Q × Bool)) => (∃ z, no z ∧ (z, true) ∈ r) ∨ (∃ z, yes z ∧ (z, false) ∈ r) ∨ (∃ z, (z, false) ∈ r ∧ (z, true) ∈ r);
  (∀ z, no z → ¬ yes z) →
  (∀ k x O r, r ∈ logs k x → fits O r.1 → run k O x = r.2) →
  (∀ k x O, ∃ r ∈ logs k x, fits O r.1) →
  (∀ O, splits O → ∃ k, ∀ x, run k O x = target x) →
  ∃ (fixed : List (Q × Bool)) (k : ℕ),
    (∃ O, fits O fixed ∧ splits O) ∧
    ∀ x r, r ∈ logs k x → r.2 ≠ target x → clash (r.1 ++ fixed) := by
  intro Q X yes no target run logs
  dsimp only
  intro disjoint sound complete cover
  have separate : ∀ z, yes z → ¬ no z := fun z y n => disjoint z n y
  obtain ⟨k, fixed, ⟨O, sep, fit⟩, blocked⟩ :=
    SeparatorTranscript.uniform_refutation_of_wrong_leaves yes no separate target run logs
      (fun k O x => complete k x O) (fun k O x => sound k x O)
      (fun O sep => cover O ⟨sep.2, sep.1⟩)
  refine ⟨fixed, k, ⟨O, fit, sep.2, sep.1⟩, ?_⟩
  intro x r hr hwrong
  rcases blocked x r hr hwrong with ⟨z, zTrue, zFalse⟩ | ⟨z, zYes, zFalse⟩ | ⟨z, zNo, zTrue⟩
  · exact Or.inr (Or.inr ⟨z, by simpa [List.mem_append, or_comm] using zFalse,
      by simpa [List.mem_append, or_comm] using zTrue⟩)
  · exact Or.inr (Or.inl ⟨z, zYes, by simpa [List.mem_append, or_comm] using zFalse⟩)
  · exact Or.inl ⟨z, zNo, by simpa [List.mem_append, or_comm] using zTrue⟩
