import PEqualNP.Defs

namespace PnpResearch.InducedMatchingClauses

def pick {V : Type*} {k : Nat} (a b : Fin k → V) (orientation : Fin k → Bool)
    (i : Fin k) : V :=
  if orientation i then b i else a i

def Misses {V : Type*} {k : Nat} (a b : Fin k → V) (clause : V → Prop)
    (orientation : Fin k → Bool) : Prop :=
  ∀ i, ¬ clause (pick a b orientation i)

theorem misses_unique {V : Type*} {k : Nat} {a b : Fin k → V} {clause : V → Prop}
    (hits : ∀ i, clause (a i) ∨ clause (b i)) {f g : Fin k → Bool}
    (hf : Misses a b clause f) (hg : Misses a b clause g) : f = g := by
  funext i
  have noF := hf i
  have noG := hg i
  have edge := hits i
  cases hF : f i <;> cases hG : g i <;> simp_all [pick]

theorem hits_opposite {V : Type*} {k : Nat} {a b : Fin k → V} {clause : V → Prop}
    (hits : ∀ i, clause (a i) ∨ clause (b i)) {f : Fin k → Bool}
    (miss : Misses a b clause f) : ∀ i, clause (pick a b (fun j => !f j) i) := by
  intro i
  have rejected := miss i
  have edge := hits i
  cases hi : f i <;> simp_all [pick]

section ClauseCount

variable {V : Type*} {k m : Nat} {a b : Fin k → V} {clause : Fin m → V → Prop}

private noncomputable def missingIndex
    (reject : ∀ f, ∃ j, Misses a b (clause j) f) (f : Fin k → Bool) : Fin m :=
  Classical.choose (reject f)

private theorem missingIndex_injective
    (hits : ∀ j i, clause j (a i) ∨ clause j (b i))
    (reject : ∀ f, ∃ j, Misses a b (clause j) f) :
    Function.Injective (missingIndex reject) := by
  intro f g same
  have hf : Misses a b (clause (missingIndex reject f)) f := Classical.choose_spec (reject f)
  have hg : Misses a b (clause (missingIndex reject g)) g := Classical.choose_spec (reject g)
  rw [← same] at hg
  exact misses_unique (hits _) hf hg

theorem clause_count
    (hits : ∀ j i, clause j (a i) ∨ clause j (b i))
    (reject : ∀ f, ∃ j, Misses a b (clause j) f) : 2 ^ k ≤ m := by
  classical
  simpa using Fintype.card_le_of_injective (missingIndex reject) (missingIndex_injective hits reject)

theorem every_clause_at_equality (count : m = 2 ^ k)
    (hits : ∀ j i, clause j (a i) ∨ clause j (b i))
    (reject : ∀ f, ∃ j, Misses a b (clause j) f) (j : Fin m) :
    ∃! f : Fin k → Bool, Misses a b (clause j) f ∧
      ∀ i, clause j (pick a b (fun t => !f t) i) := by
  classical
  have cards : Fintype.card (Fin k → Bool) = Fintype.card (Fin m) := by simpa using count.symm
  have onto := ((Fintype.bijective_iff_injective_and_card (missingIndex reject)).2
    ⟨missingIndex_injective hits reject, cards⟩).2
  obtain ⟨f, eq⟩ := onto j
  have miss : Misses a b (clause (missingIndex reject f)) f := Classical.choose_spec (reject f)
  rw [eq] at miss
  exact ⟨f, ⟨miss, hits_opposite (hits j) miss⟩,
    fun g hg => misses_unique (hits j) hg.1 miss⟩

theorem derived_signal_count {n : Nat} (enough : 2 ≤ k)
    (disjoint : ∀ i j : Fin k, i ≠ j → ∀ u v : Bool,
      (if u then b i else a i) ≠ (if v then b j else a j))
    (hits : ∀ j i, clause j (a i) ∨ clause j (b i))
    (reject : ∀ f, ∃ j, Misses a b (clause j) f)
    (derived : Fin n → V → Prop)
    (available : ∀ j, (∃ v, ∀ w, clause j w ↔ w = v) ∨ ∃ t, clause j = derived t) :
    2 ^ k ≤ n := by
  classical
  have listed (j : Fin m) : ∃ t, clause j = derived t := by
    rcases available j with ⟨v, single⟩ | yes
    · exfalso
      let first : Fin k := ⟨0, by omega⟩
      let second : Fin k := ⟨1, by omega⟩
      have distinct : first ≠ second := by
        intro e
        have eq := congrArg Fin.val e
        change 0 = 1 at eq
        omega
      have endpoint (i : Fin k) : ∃ bit : Bool, (if bit then b i else a i) = v := by
        rcases hits j i with onA | onB
        · exact ⟨false, (single _).mp onA⟩
        · exact ⟨true, (single _).mp onB⟩
      obtain ⟨u, hu⟩ := endpoint first
      obtain ⟨v, hv⟩ := endpoint second
      exact disjoint first second distinct u v (hu.trans hv.symm)
    · exact yes
  let index (f : Fin k → Bool) := Classical.choose (listed (missingIndex reject f))
  have description (f : Fin k → Bool) : clause (missingIndex reject f) = derived (index f) :=
    Classical.choose_spec (listed (missingIndex reject f))
  have oneToOne : Function.Injective index := by
    intro f g equal
    have hf : Misses a b (clause (missingIndex reject f)) f := Classical.choose_spec (reject f)
    have hg : Misses a b (clause (missingIndex reject g)) g := Classical.choose_spec (reject g)
    rw [description g, ← equal, ← description f] at hg
    exact misses_unique (hits _) hf hg
  simpa using Fintype.card_le_of_injective index oneToOne

end ClauseCount

theorem induced_matching_clause_count {V : Type*} {k m : Nat} (G : SimpleGraph V)
    (a b : Fin k → V) (clause : Fin m → V → Prop)
    (separated : ∀ f : Fin k → Bool, ∀ i j, i ≠ j → ¬ G.Adj (pick a b f i) (pick a b f j))
    (hits : ∀ j i, clause j (a i) ∨ clause j (b i))
    (sound : ∀ s : V → Prop, (∀ j, ∃ v, s v ∧ clause j v) →
      ∃ u v, s u ∧ s v ∧ G.Adj u v) : 2 ^ k ≤ m := by
  classical
  apply clause_count hits
  intro f
  by_contra! noMiss
  have accepted : ∀ j, ∃ v, (∃ i, v = pick a b f i) ∧ clause j v := by
    intro j
    have this := noMiss j
    change ¬ ∀ i, ¬ clause j (pick a b f i) at this
    obtain ⟨i, active⟩ := not_forall.mp this
    exact ⟨pick a b f i, ⟨i, rfl⟩, not_not.mp active⟩
  obtain ⟨_, _, ⟨i, rfl⟩, ⟨j, rfl⟩, adj⟩ := sound _ accepted
  by_cases same : i = j
  · subst j
    exact G.ne_of_adj adj rfl
  · exact separated f i j same adj

end PnpResearch.InducedMatchingClauses

#print axioms PnpResearch.InducedMatchingClauses.induced_matching_clause_count
#print axioms PnpResearch.InducedMatchingClauses.every_clause_at_equality
#print axioms PnpResearch.InducedMatchingClauses.derived_signal_count
