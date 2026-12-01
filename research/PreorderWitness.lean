import Std

namespace PEqualNP.ResolutionCover.SliceComparator.OrderedWitness.Preorder

variable {Literal : Type}

/-- Binary order of the predecessors, with the first listed literal most significant. -/
def predecessorKey (reaches : Literal → Literal → Bool) (target : Literal) :
    List Literal → Nat
  | [] => 0
  | source :: rest =>
    (if reaches source target then 2 ^ rest.length else 0) +
      predecessorKey reaches target rest

theorem predecessorKey_lt (reaches : Literal → Literal → Bool) (target : Literal)
    (order : List Literal) : predecessorKey reaches target order < 2 ^ order.length := by
  induction order with
  | nil => exact Nat.zero_lt_succ 0
  | cons source rest smaller =>
    simp only [predecessorKey, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem predecessorKey_mono {reaches : Literal → Literal → Bool} {left right : Literal}
    (subset : ∀ source, reaches source left = true → reaches source right = true)
    (order : List Literal) :
    predecessorKey reaches left order ≤ predecessorKey reaches right order := by
  induction order with
  | nil => exact Nat.le_refl 0
  | cons source rest smaller =>
    cases hLeft : reaches source left with
    | false => simp only [predecessorKey, hLeft, Bool.false_eq_true, ite_false, Nat.zero_add]; omega
    | true =>
      simp only [predecessorKey, hLeft, subset source hLeft, ite_true]
      omega

theorem agrees_of_predecessorKey_eq {reaches : Literal → Literal → Bool}
    {left right : Literal} {order : List Literal}
    (equal : predecessorKey reaches left order = predecessorKey reaches right order)
    {source : Literal} (present : source ∈ order) : reaches source left = reaches source right := by
  induction order with
  | nil => cases present
  | cons head rest smaller =>
    have leftBound := predecessorKey_lt reaches left rest
    have rightBound := predecessorKey_lt reaches right rest
    have headEq : reaches head left = reaches head right := by
      cases hLeft : reaches head left <;> cases hRight : reaches head right <;>
        simp [predecessorKey, hLeft, hRight] at equal ⊢ <;> omega
    have tailEq : predecessorKey reaches left rest = predecessorKey reaches right rest := by
      simp only [predecessorKey, headEq, Nat.add_left_cancel_iff] at equal
      exact equal
    rcases List.mem_cons.mp present with same | inRest
    · subst source
      exact headEq
    · exact smaller tailEq inRest

def lexChoice (reaches : Literal → Literal → Bool) (opposite : Literal → Literal)
    (order : List Literal) (l : Literal) : Bool :=
  decide (predecessorKey reaches (opposite l) order < predecessorKey reaches l order)

variable {reaches : Literal → Literal → Bool} {opposite : Literal → Literal}
variable {order : List Literal}

theorem key_ne_opposite (complete : ∀ l, l ∈ order)
    (reflexive : ∀ l, reaches l l = true)
    (consistent : ∀ l, reaches l (opposite l) = true → reaches (opposite l) l = false)
    (l : Literal) : predecessorKey reaches l order ≠ predecessorKey reaches (opposite l) order := by
  intro equal
  have left := agrees_of_predecessorKey_eq equal (complete l)
  have right := agrees_of_predecessorKey_eq equal (complete (opposite l))
  rw [reflexive l] at left
  rw [reflexive (opposite l), consistent l left.symm] at right
  contradiction

theorem lexChoice_opposite (involutive : ∀ l, opposite (opposite l) = l)
    (distinct : ∀ l, predecessorKey reaches l order ≠ predecessorKey reaches (opposite l) order)
    (l : Literal) : lexChoice reaches opposite order (opposite l) = !(lexChoice reaches opposite order l) := by
  unfold lexChoice
  rw [involutive l]
  have different := distinct l
  by_cases less : predecessorKey reaches (opposite l) order < predecessorKey reaches l order
  · have notLess : ¬ predecessorKey reaches l order < predecessorKey reaches (opposite l) order := by omega
    simp [less, notLess]
  · have reverse : predecessorKey reaches l order < predecessorKey reaches (opposite l) order := by omega
    simp [less, reverse]

theorem lexChoice_closed
    (transitive : ∀ ⦃a b c⦄, reaches a b = true → reaches b c = true → reaches a c = true)
    (dual : ∀ ⦃l u⦄, reaches l u = true → reaches (opposite u) (opposite l) = true)
    {l u : Literal} (edge : reaches l u = true)
    (selected : lexChoice reaches opposite order l = true) :
    lexChoice reaches opposite order u = true := by
  have forward := predecessorKey_mono (reaches := reaches) (fun _ prior => transitive prior edge) order
  have backward := predecessorKey_mono (reaches := reaches) (fun _ prior => transitive prior (dual edge)) order
  simp only [lexChoice, decide_eq_true_eq] at selected ⊢
  omega

theorem lexChoice_valid
    (complete : ∀ l, l ∈ order)
    (reflexive : ∀ l, reaches l l = true)
    (transitive : ∀ ⦃a b c⦄, reaches a b = true → reaches b c = true → reaches a c = true)
    (involutive : ∀ l, opposite (opposite l) = l)
    (dual : ∀ ⦃l u⦄, reaches l u = true → reaches (opposite u) (opposite l) = true)
    (consistent : ∀ l, reaches l (opposite l) = true → reaches (opposite l) l = false) :
    (∀ l, lexChoice reaches opposite order (opposite l) = !(lexChoice reaches opposite order l)) ∧
    (∀ l u, reaches l u = true → lexChoice reaches opposite order l = true →
      lexChoice reaches opposite order u = true) :=
  ⟨lexChoice_opposite involutive (key_ne_opposite complete reflexive consistent),
    fun _ _ => lexChoice_closed transitive dual⟩

/-- An implication-closed set of forced literals can override any satisfying selection. -/
def overrideChoice (forced choice : Literal → Bool) (opposite : Literal → Literal)
    (l : Literal) : Bool :=
  if forced l then true else if forced (opposite l) then false else choice l

theorem overrideChoice_opposite {forced choice : Literal → Bool}
    (involutive : ∀ l, opposite (opposite l) = l)
    (consistent : ∀ l, forced l = true → forced (opposite l) = false)
    (choiceOpposite : ∀ l, choice (opposite l) = !(choice l)) (l : Literal) :
    overrideChoice forced choice opposite (opposite l) =
      !(overrideChoice forced choice opposite l) := by
  cases current : forced l with
  | false =>
    cases other : forced (opposite l) <;> simp [overrideChoice, current, other, involutive, choiceOpposite]
  | true => simp [overrideChoice, current, consistent l current, involutive]

theorem overrideChoice_closed {forced choice : Literal → Bool}
    (dual : ∀ ⦃l u⦄, reaches l u = true → reaches (opposite u) (opposite l) = true)
    (forcedClosed : ∀ ⦃l u⦄, reaches l u = true → forced l = true → forced u = true)
    (choiceClosed : ∀ ⦃l u⦄, reaches l u = true → choice l = true → choice u = true)
    {l u : Literal} (edge : reaches l u = true)
    (selected : overrideChoice forced choice opposite l = true) :
    overrideChoice forced choice opposite u = true := by
  cases current : forced l with
  | true => simp [overrideChoice, forcedClosed edge current]
  | false =>
    cases currentOpposite : forced (opposite l) with
    | true => simp [overrideChoice, current, currentOpposite] at selected
    | false =>
      have baseTrue : choice l = true := by simpa [overrideChoice, current, currentOpposite] using selected
      cases targetOpposite : forced (opposite u) with
      | false => simp [overrideChoice, targetOpposite, choiceClosed edge baseTrue]
      | true => rw [forcedClosed (dual edge) targetOpposite] at currentOpposite; contradiction

/-- A literal is forced if an active unit reaches it. -/
def forcedCone (reaches : Literal → Literal → Bool) (units : Literal → Bool)
    (order : List Literal) (l : Literal) : Bool :=
  order.any (fun u => units u && reaches u l)

private theorem forcedCone_spec {units : Literal → Bool} {l : Literal} :
    forcedCone reaches units order l = true ↔
      ∃ u ∈ order, units u = true ∧ reaches u l = true := by
  simp [forcedCone, List.any_eq_true]

/-- On a consistent implication preorder, adding units is feasible exactly
when their forward cone contains no complementary pair. -/
theorem forcedCone_sat_iff (units : Literal → Bool)
    (complete : ∀ l, l ∈ order)
    (reflexive : ∀ l, reaches l l = true)
    (transitive : ∀ ⦃a b c⦄, reaches a b = true → reaches b c = true → reaches a c = true)
    (involutive : ∀ l, opposite (opposite l) = l)
    (dual : ∀ ⦃l u⦄, reaches l u = true → reaches (opposite u) (opposite l) = true)
    (consistent : ∀ l, reaches l (opposite l) = true → reaches (opposite l) l = false) :
    (∃ choose : Literal → Bool,
      (∀ l, choose (opposite l) = !(choose l)) ∧
      (∀ l u, reaches l u = true → choose l = true → choose u = true) ∧
      (∀ l, units l = true → choose l = true)) ↔
    (∀ l, forcedCone reaches units order l = true →
      forcedCone reaches units order (opposite l) = false) := by
  constructor
  · rintro ⟨choose, complements, closed, unitsTrue⟩
    have contained (l : Literal) (h : forcedCone reaches units order l = true) : choose l = true := by
      obtain ⟨u, _, forced, edge⟩ := forcedCone_spec.mp h
      exact closed u l edge (unitsTrue u forced)
    intro l hl
    cases h : forcedCone reaches units order (opposite l) with
    | false => rfl
    | true =>
      have contradiction' := contained (opposite l) h
      rw [complements l, contained l hl] at contradiction'
      contradiction
  · intro noConflict
    obtain ⟨complements, closed⟩ := lexChoice_valid complete reflexive transitive involutive dual consistent
    have coneClosed : ∀ ⦃l u⦄, reaches l u = true → forcedCone reaches units order l = true →
        forcedCone reaches units order u = true := by
      intro l u edge forced
      obtain ⟨v, present, unit, path⟩ := forcedCone_spec.mp forced
      exact forcedCone_spec.mpr ⟨v, present, unit, transitive path edge⟩
    let choose := overrideChoice (forcedCone reaches units order) (lexChoice reaches opposite order) opposite
    refine ⟨choose, overrideChoice_opposite involutive noConflict complements,
      fun _ _ => overrideChoice_closed dual coneClosed (fun _ _ => closed _ _), ?_⟩
    intro l unit
    have forced : forcedCone reaches units order l = true :=
      forcedCone_spec.mpr ⟨l, complete l, unit, reflexive l⟩
    simp [choose, overrideChoice, forced]

end PEqualNP.ResolutionCover.SliceComparator.OrderedWitness.Preorder
