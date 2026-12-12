import Mathlib

namespace PEqualNP.Research.OrderedTwoLetterCompilation

variable {m g : ℕ}

abbrev State (m g : ℕ) := Fin (m + 1) ⊕ (Fin (g + 1) × (Fin (m + 1) ⊕ Fin (m + 1)))
abbrev Catalogue (m g : ℕ) := Fin (g + 1) → Fin (m + 1) → Fin (m + 1)

def base (x : Fin (m + 1)) : State m g := .inl x
def returnState (i : Fin (g + 1)) (x : Fin (m + 1)) : State m g := .inr (i, .inl x)
def program (i : Fin (g + 1)) (x : Fin (m + 1)) : State m g := .inr (i, .inr x)

def panel : State m g → ℕ
  | .inl _ => 0
  | .inr (i, _) => i.val + 1

def ordinal (f : Catalogue m g) : State m g → Fin (m + 1)
  | .inl x => x
  | .inr (_, .inl x) => x
  | .inr (i, .inr x) => f i x

def orderWithin : State m g → ℕ
  | .inr (_, .inr x) => x.val + 1
  | _ => 0

def key (f : Catalogue m g) (s : State m g) : ℕ ×ₗ (Fin (m + 1) ×ₗ ℕ) :=
  toLex (panel s, toLex (ordinal f s, orderWithin s))

private theorem key_le {f : Catalogue m g} {x y : State m g} :
    key f x ≤ key f y ↔ panel x < panel y ∨
      panel x = panel y ∧ (ordinal f x < ordinal f y ∨
        ordinal f x = ordinal f y ∧ orderWithin x ≤ orderWithin y) := by
  simp only [key, Prod.Lex.toLex_le_toLex]

theorem key_injective (f : Catalogue m g) : Function.Injective (key f) := by
  intro x y h
  have expanded : (panel x, toLex (ordinal f x, orderWithin x)) =
      (panel y, toLex (ordinal f y, orderWithin y)) := toLex.injective h
  have equalPanel := congrArg Prod.fst expanded
  have inside : (ordinal f x, orderWithin x) = (ordinal f y, orderWithin y) :=
    toLex.injective (congrArg Prod.snd expanded)
  have equalOrdinal := congrArg Prod.fst inside
  have equalTie := congrArg Prod.snd inside
  rcases x with x | ⟨i, x | x⟩ <;> rcases y with y | ⟨j, y | y⟩ <;>
    simp only [panel, ordinal, orderWithin, Nat.add_right_cancel_iff, Fin.val_inj]
      at equalPanel equalOrdinal equalTie
  all_goals first | contradiction | simp_all

theorem card_state : Fintype.card (State m g) = (m + 1) * (2 * (g + 1) + 1) := by
  simp [State]
  ring

private theorem program_le (f : Catalogue m g) (mono : ∀ i, Monotone (f i))
    {i j : Fin (g + 1)} {x y : Fin (m + 1)} :
    key f (program i x) ≤ key f (program j y) ↔ i < j ∨ i = j ∧ x ≤ y := by
  rw [key_le]
  change i.val + 1 < j.val + 1 ∨ i.val + 1 = j.val + 1 ∧
    (f i x < f j y ∨ f i x = f j y ∧ x.val + 1 ≤ y.val + 1) ↔ i < j ∨ i = j ∧ x ≤ y
  simp only [Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff, Nat.add_le_add_iff_right]
  change i < j ∨ i.val = j.val ∧ (f i x < f j y ∨ f i x = f j y ∧ x ≤ y) ↔ _
  rw [Fin.val_inj]
  apply or_congr_right
  constructor
  · rintro ⟨rfl, h | ⟨_, h⟩⟩
    · exact ⟨rfl, le_of_not_gt (fun bad => (not_le_of_gt h) (mono i bad.le))⟩
    · exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    rcases lt_or_eq_of_le (mono i h) with lt | equal
    · exact ⟨rfl, Or.inl lt⟩
    · exact ⟨rfl, Or.inr ⟨equal, h⟩⟩

private def active : State m g → Prop
  | .inl _ | .inr (_, .inr _) => True
  | .inr (_, .inl _) => False

def topProgram : State m g := program (Fin.last g) (Fin.last m)

def nextProgram (i : Fin (g + 1)) (x : Fin (m + 1)) : State m g :=
  if h : i.val < g then program ⟨i.val + 1, by omega⟩ x else topProgram

private def statedRise : State m g → State m g
  | .inl x => program 0 x
  | .inr (i, .inr x) => nextProgram i x
  | .inr (_, .inl _) => topProgram

private theorem program_le_top (f : Catalogue m g) (mono : ∀ i, Monotone (f i))
    (i : Fin (g + 1)) (x : Fin (m + 1)) : key f (program i x) ≤ key f topProgram := by
  apply (program_le f mono).2
  rcases lt_or_eq_of_le (Fin.le_last i) with lt | equal
  · exact Or.inl lt
  · exact Or.inr ⟨equal, Fin.le_last x⟩

private theorem statedRise_mono (f : Catalogue m g) (mono : ∀ i, Monotone (f i))
    {x y : State m g} (hx : active x) (hy : active y) (order : key f x ≤ key f y) :
    key f (statedRise x) ≤ key f (statedRise y) := by
  rcases x with x | ⟨i, x | x⟩ <;> rcases y with y | ⟨j, y | y⟩ <;>
    (try exact False.elim hx) <;> (try exact False.elim hy)
  · have h : x ≤ y := by
      have h := key_le.mp order
      simp only [panel, ordinal, orderWithin, lt_self_iff_false, false_or, true_and, le_refl] at h
      exact h.elim le_of_lt (fun h => le_of_eq h.1)
    exact (program_le f mono).2 (Or.inr ⟨rfl, h⟩)
  · change key f (program 0 x) ≤ key f (nextProgram j y)
    unfold nextProgram
    split
    · apply (program_le f mono).2
      left
      exact Nat.zero_lt_succ _
    · exact program_le_top f mono _ _
  · have h := key_le.mp order
    simp [panel] at h
  · have h := (program_le f mono).1 order
    change key f (nextProgram i x) ≤ key f (nextProgram j y)
    by_cases hj : j.val < g
    · have hi : i.val < g := by
        rcases h with lt | ⟨rfl, _⟩
        · exact lt_trans lt hj
        · exact hj
      simp only [nextProgram, dite_eq_left hi, dite_eq_left hj, program_le f mono]
      rcases h with lt | ⟨rfl, le⟩
      · exact Or.inl (Nat.succ_lt_succ lt)
      · exact Or.inr ⟨rfl, le⟩
    · have yEq : nextProgram j y = topProgram := by simp [nextProgram, hj]
      rw [yEq]
      by_cases hi : i.val < g
      · simpa [nextProgram, hi] using program_le_top f mono ⟨i.val + 1, by omega⟩ x
      · simp [nextProgram, hi]

private theorem base_zero_le (f : Catalogue m g) (x : State m g) :
    key f (base 0) ≤ key f x := by
  rcases x with x | ⟨i, x | x⟩
  · apply key_le.mpr
    exact Or.inr ⟨rfl, (lt_or_eq_of_le (Fin.zero_le x)).imp id (fun e => ⟨e, le_rfl⟩)⟩
  · exact key_le.mpr (Or.inl (Nat.zero_lt_succ _))
  · exact key_le.mpr (Or.inl (Nat.zero_lt_succ _))

private noncomputable def lowerSupport (f : Catalogue m g) (x : State m g) : Finset (State m g) := by
  classical
  exact Finset.univ.filter (fun s => active s ∧ key f s ≤ key f x)

private theorem lowerSupport_nonempty (f : Catalogue m g) (x : State m g) :
    (lowerSupport f x).Nonempty := by
  classical
  exact ⟨base 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨trivial, base_zero_le f x⟩⟩⟩

noncomputable def rise (f : Catalogue m g) (x : State m g) : State m g :=
  statedRise (Classical.choose (Finset.exists_max_image (lowerSupport f x)
    (key f ∘ statedRise) (lowerSupport_nonempty f x)))

private theorem rise_max (f : Catalogue m g) (x : State m g) :
    (∃ s ∈ lowerSupport f x, rise f x = statedRise s) ∧
      ∀ s ∈ lowerSupport f x, key f (statedRise s) ≤ key f (rise f x) := by
  unfold rise
  obtain ⟨mem, max⟩ := Classical.choose_spec (Finset.exists_max_image (lowerSupport f x)
    (key f ∘ statedRise) (lowerSupport_nonempty f x))
  exact ⟨⟨_, mem, rfl⟩, max⟩

private theorem rise_active (f : Catalogue m g) (mono : ∀ i, Monotone (f i))
    {x : State m g} (hx : active x) : rise f x = statedRise x := by
  classical
  obtain ⟨⟨s, mem, equal⟩, max⟩ := rise_max f x
  have h := (Finset.mem_filter.mp mem).2
  apply key_injective f
  apply le_antisymm
  · rw [equal]
    exact statedRise_mono f mono h.1 hx h.2
  · exact max x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hx, le_rfl⟩⟩)

theorem rise_monotone (f : Catalogue m g) {x y : State m g} (order : key f x ≤ key f y) :
    key f (rise f x) ≤ key f (rise f y) := by
  classical
  obtain ⟨⟨s, mem, equal⟩, _⟩ := rise_max f x
  rw [equal]
  have h := (Finset.mem_filter.mp mem).2
  exact (rise_max f y).2 s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h.1, h.2.trans order⟩⟩)

def predecessor (i : Fin (g + 1)) (x : Fin (m + 1)) : State m g :=
  if h : i.val = 0 then base x else returnState ⟨i.val - 1, by omega⟩ x

def fall (f : Catalogue m g) : State m g → State m g
  | .inl _ => base 0
  | .inr (i, .inl x) => predecessor i x
  | .inr (i, .inr x) => predecessor i (f i x)

private theorem predecessor_key (f : Catalogue m g) (i : Fin (g + 1)) (x : Fin (m + 1)) :
    key f (predecessor i x) = toLex (i.val, toLex (x, 0)) := by
  unfold predecessor
  split
  · simp [key, base, panel, ordinal, orderWithin, *]
  · simp only [key, returnState, panel, ordinal, orderWithin]
    congr 2
    omega

private theorem fall_key (f : Catalogue m g) (x : State m g) :
    key f (fall f x) = toLex (panel x - 1, toLex (if panel x = 0 then 0 else ordinal f x, 0)) := by
  rcases x with x | ⟨i, x | x⟩
  · simp [fall, key, base, panel, ordinal, orderWithin]
  · simpa [fall, panel, ordinal] using predecessor_key f i x
  · simpa [fall, panel, ordinal] using predecessor_key f i (f i x)

theorem fall_monotone (f : Catalogue m g) {x y : State m g} (order : key f x ≤ key f y) :
    key f (fall f x) ≤ key f (fall f y) := by
  rw [fall_key, fall_key, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]
  rcases key_le.mp order with lt | ⟨same, h⟩
  · by_cases boundary : panel x = 0 ∧ panel y = 1
    · obtain ⟨hx, hy⟩ := boundary
      right
      refine ⟨by omega, ?_⟩
      simp only [hx, hy, ite_true, Nat.one_ne_zero, ite_false, le_refl, and_true]
      exact lt_or_eq_of_le (Fin.zero_le _)
    · left
      omega
  · right
    refine ⟨by rw [same], ?_⟩
    by_cases h0 : panel y = 0
    · simp [h0, same]
    · simp only [same, h0, ite_false, le_refl, and_true]
      exact h.imp id And.left

theorem rise_program (f : Catalogue m g) (mono : ∀ i, Monotone (f i))
    (i : Fin (g + 1)) (x : Fin (m + 1)) :
    (rise f)^[i.val + 1] (base x) = program i x := by
  induction i using Fin.induction with
  | zero =>
    change rise f (base x) = program 0 x
    exact rise_active f mono trivial
  | succ i ih =>
    change (rise f)^[(i.val + 1) + 1] (base x) = program i.succ x
    have previous : (rise f)^[i.val + 1] (base x) = program i.castSucc x := ih
    rw [Function.iterate_succ_apply', previous, rise_active f mono (by trivial)]
    change nextProgram i.castSucc x = program i.succ x
    rw [nextProgram, dite_eq_left (show i.castSucc.val < g from i.isLt)]
    rfl

private theorem fall_return (f : Catalogue m g) (i : Fin (g + 1)) (x : Fin (m + 1)) :
    (fall f)^[i.val + 1] (returnState i x) = base x := by
  induction i using Fin.induction with
  | zero => simp [fall, predecessor, returnState]
  | succ i ih =>
    change (fall f)^[(i.val + 1) + 1] (returnState i.succ x) = base x
    rw [Function.iterate_succ_apply]
    have h : fall f (returnState i.succ x) = returnState i.castSucc x := by
      simp [fall, predecessor, returnState]
      exact Fin.ext rfl
    rw [h]
    exact ih

noncomputable def compiledStep (f : Catalogue m g) (i : Fin (g + 1)) (x : State m g) : State m g :=
  (fall f)^[i.val + 1] ((rise f)^[i.val + 1] x)

/-- A dense macro reads exactly one catalogue entry on the canonical chain. -/
theorem macro_on_base (f : Catalogue m g) (mono : ∀ i, Monotone (f i))
    (i : Fin (g + 1)) (x : Fin (m + 1)) :
    compiledStep f i (base x) = base (f i x) := by
  rw [compiledStep, rise_program f mono]
  rw [Function.iterate_succ_apply]
  change (fall f)^[i.val] (predecessor i (f i x)) = base (f i x)
  simpa [Function.iterate_succ_apply, fall, returnState] using fall_return f i (f i x)

private theorem rise_le_top (f : Catalogue m g) (mono : ∀ i, Monotone (f i)) (x : State m g) :
    key f (rise f x) ≤ key f topProgram := by
  obtain ⟨⟨s, _, equal⟩, _⟩ := rise_max f x
  rw [equal]
  rcases s with s | ⟨i, s | s⟩
  · exact program_le_top f mono _ _
  · exact le_rfl
  · change key f (nextProgram i s) ≤ key f topProgram
    by_cases hi : i.val < g
    · simpa [nextProgram, hi] using program_le_top f mono ⟨i.val + 1, by omega⟩ s
    · simp [nextProgram, hi]

private theorem rise_iter_le (f : Catalogue m g) (n : ℕ) {x y : State m g}
    (order : key f x ≤ key f y) : key f ((rise f)^[n] x) ≤ key f ((rise f)^[n] y) := by
  induction n with
  | zero => exact order
  | succ n ih => simpa only [Function.iterate_succ_apply'] using rise_monotone f ih

/-- Putting identity last gives a macro that returns all states to the canonical chain. -/
theorem last_macro_retracts (f : Catalogue m g) (mono : ∀ i, Monotone (f i))
    (lastId : ∀ x, f (Fin.last g) x = x) (s : State m g) :
    ∃ x, compiledStep f (Fin.last g) s = base x := by
  rcases s with x | s
  · exact ⟨x, by rw [show Sum.inl x = base (g := g) x from rfl,
      macro_on_base f mono, lastId]⟩
  · have below : key f (base (Fin.last m)) ≤ key f (Sum.inr s) :=
      key_le.mpr (Or.inl (Nat.zero_lt_succ _))
    have above := rise_iter_le f (g + 1) below
    have atTop : (rise f)^[g + 1] (base (Fin.last m)) = topProgram :=
      rise_program f mono (Fin.last g) (Fin.last m)
    rw [atTop] at above
    have eq : (rise f)^[g + 1] (Sum.inr s) = topProgram := by
      apply key_injective f
      apply le_antisymm _ above
      rw [Function.iterate_succ_apply']
      exact rise_le_top f mono _
    refine ⟨Fin.last m, ?_⟩
    calc
      compiledStep f (Fin.last g) (Sum.inr s) = (fall f)^[g + 1] topProgram := by
        change (fall f)^[g + 1] ((rise f)^[g + 1] (Sum.inr s)) = _
        rw [eq]
      _ = compiledStep f (Fin.last g) (base (Fin.last m)) := by
        rw [compiledStep, rise_program f mono]
        rfl
      _ = base (Fin.last m) := by
        rw [macro_on_base f mono, lastId]

/-- A further word agreeing on the canonical states has exactly the intended
image when preceded by the aligning macro. -/
theorem compiled_image_eq (f : Catalogue m g) (mono : ∀ i, Monotone (f i))
    (lastId : ∀ x, f (Fin.last g) x = x)
    (word : State m g → State m g) (original : Fin (m + 1) → Fin (m + 1))
    (agrees : ∀ x, word (base x) = base (original x)) :
    Set.range (word ∘ compiledStep f (Fin.last g)) = Set.range (base ∘ original) := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨x, aligned⟩ := last_macro_retracts f mono lastId s
    exact ⟨x, by simp [aligned, agrees]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨base x, ?_⟩
    simp [macro_on_base f mono, lastId, agrees]

end PEqualNP.Research.OrderedTwoLetterCompilation

#print axioms PEqualNP.Research.OrderedTwoLetterCompilation.key_injective
#print axioms PEqualNP.Research.OrderedTwoLetterCompilation.card_state
#print axioms PEqualNP.Research.OrderedTwoLetterCompilation.rise_monotone
#print axioms PEqualNP.Research.OrderedTwoLetterCompilation.fall_monotone
#print axioms PEqualNP.Research.OrderedTwoLetterCompilation.macro_on_base
#print axioms PEqualNP.Research.OrderedTwoLetterCompilation.last_macro_retracts
#print axioms PEqualNP.Research.OrderedTwoLetterCompilation.compiled_image_eq
