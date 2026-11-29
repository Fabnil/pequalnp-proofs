import Mathlib.Data.Finset.Card

namespace SoleOrNeighborSupport

variable {V : Type} [DecidableEq V]

def ContainsEdge (E : V → V → Prop) (S : Finset V) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, E u v

def Fits (E : V → V → Prop) (N : Finset V) (h : Finset V → Bool)
    (suffix : Bool → Finset V → Bool) : Prop :=
  ∀ b S, suffix (b || h S) S = true ↔ ContainsEdge E S ∨ (b = true ∧ ¬Disjoint N S)

private theorem separate {E : V → V → Prop} {N S : Finset V} {h : Finset V → Bool}
    {suffix : Bool → Finset V → Bool} (fit : Fits E N h suffix)
    (active : h S = true) (independent : ¬ContainsEdge E S) : Disjoint N S := by
  classical
  by_contra overlap
  have yes : suffix true S = true := (fit true S).2 (Or.inr ⟨rfl, overlap⟩)
  have falseCase : suffix (false || h S) S = true := by
    simpa only [Bool.false_or, active] using yes
  rcases (fit false S).1 falseCase with hit | ⟨bad, _⟩
  · exact independent hit
  · exact Bool.false_ne_true bad

theorem covers_neighbors {E : V → V → Prop} {N S : Finset V} {h : Finset V → Bool}
    {suffix : Bool → Finset V → Bool} (fit : Fits E N h suffix)
    (symm : ∀ {a b}, E a b → E b a) (loopless : ∀ a, ¬E a a)
    (increasing : ∀ {A B}, A ⊆ B → h A = true → h B = true)
    (active : h S = true) (independent : ¬ContainsEdge E S) :
    ∀ w ∈ N, ∃ u ∈ S, E u w := by
  classical
  intro w neighbor
  by_contra noNeighbor
  have absent (a : V) (mem : a ∈ S) : ¬E a w :=
    fun edge => noNeighbor ⟨a, mem, edge⟩
  have stillIndependent : ¬ContainsEdge E (insert w S) := by
    rintro ⟨a, ha, b, hb, edge⟩
    rcases Finset.mem_insert.mp ha with equalA | inA
    · subst a
      rcases Finset.mem_insert.mp hb with equalB | inB
      · subst b
        exact loopless w edge
      · exact absent b inB (symm edge)
    · rcases Finset.mem_insert.mp hb with equalB | inB
      · subst b
        exact absent a inA edge
      · exact independent ⟨a, inA, b, inB, edge⟩
  have stillActive := increasing (Finset.subset_insert w S) active
  exact (Finset.disjoint_left.mp (separate fit stillActive stillIndependent))
    neighbor (Finset.mem_insert_self _ _)

theorem neighbor_card_le {E : V → V → Prop} {N S : Finset V} {h : Finset V → Bool}
    {suffix : Bool → Finset V → Bool} (fit : Fits E N h suffix)
    (symm : ∀ {a b}, E a b → E b a) (loopless : ∀ a, ¬E a a)
    (increasing : ∀ {A B}, A ⊆ B → h A = true → h B = true)
    (one : ∀ u v w, v ∈ N → w ∈ N → E u v → E u w → v = w)
    (active : h S = true) (independent : ¬ContainsEdge E S) :
    N.card ≤ S.card := by
  classical
  have witnesses := covers_neighbors fit symm loopless increasing active independent
  let mate (i : ↥N) : ↥S :=
    ⟨(witnesses i.val i.property).choose, (witnesses i.val i.property).choose_spec.1⟩
  apply Finset.card_le_card_of_injective (f := mate)
  intro i j same
  have ei : E (mate i).val i.val := (witnesses i.val i.property).choose_spec.2
  have ej : E (mate j).val j.val := (witnesses j.val j.property).choose_spec.2
  rw [← same] at ej
  exact Subtype.ext (one _ _ _ i.property j.property ei ej)

theorem movable_companion {E : V → V → Prop} {N : Finset V} {h : Finset V → Bool}
    {suffix : Bool → Finset V → Bool} (fit : Fits E N h suffix)
    (symm : ∀ {a b}, E a b → E b a) (loopless : ∀ a, ¬E a a)
    (increasing : ∀ {A B}, A ⊆ B → h A = true → h B = true)
    (one : ∀ u v w, v ∈ N → w ∈ N → E u v → E u w → v = w)
    (small : ∀ S, h S = true → ∃ T ⊆ S, h T = true ∧ T.card < N.card) :
    ∀ b S, suffix (b || h S) S = (suffix b S || h S) := by
  intro b S
  cases active : h S with
  | false => simp only [Bool.or_false]
  | true =>
    classical
    have edge : ContainsEdge E S := by
      by_contra independent
      obtain ⟨T, sub, ht, size⟩ := small S active
      have free : ¬ContainsEdge E T := by
        rintro ⟨u, hu, v, hv, uv⟩
        exact independent ⟨u, sub hu, v, sub hv, uv⟩
      exact (Nat.not_le_of_lt size) (neighbor_card_le fit symm loopless increasing one ht free)
    have yes : suffix true S = true := (fit true S).2 (Or.inl edge)
    simp only [Bool.or_true, yes]

end SoleOrNeighborSupport

