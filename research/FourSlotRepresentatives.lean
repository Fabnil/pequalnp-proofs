import Mathlib

namespace PEqualNP.Research.FourSlotRepresentatives

/-- The slot names are fixed even when the order statistic grows. -/
inductive Formula where
  | top
  | edge (a b : Fin 4)
  | lt (a b : Fin 4)
  | conj (p q : Formula)
  | iff (p q : Formula)
  | neg (p : Formula)
  | ex (a : Fin 4) (p : Formula)

variable {Vertex : Type*} [LinearOrder Vertex]

def holds (edge : Vertex → Vertex → Prop) (env : Fin 4 → Vertex) : Formula → Prop
  | .top => True
  | .edge a b => edge (env a) (env b)
  | .lt a b => env a < env b
  | .conj p q => holds edge env p ∧ holds edge env q
  | .iff p q => holds edge env p ↔ holds edge env q
  | .neg p => ¬ holds edge env p
  | .ex a p => ∃ v, holds edge (Function.update env a v) p

def inside (openLeft : Bool) (left right a : Vertex) : Prop :=
  (if openLeft then left < a else left ≤ a) ∧ a ≤ right

def outsideEq (edge : Vertex → Vertex → Prop) (openLeft : Bool) (left right u v : Vertex) : Prop :=
  ∀ w, ¬ inside openLeft left right w → (edge u w ↔ edge v w)

theorem outsideEq_split (edge : Vertex → Vertex → Prop) (openLeft : Bool) (left right u v : Vertex) :
    outsideEq edge openLeft left right u v ↔
      (∀ w, (if openLeft then w ≤ left else w < left) → (edge u w ↔ edge v w)) ∧
        (∀ w, right < w → (edge u w ↔ edge v w)) := by
  have side (w : Vertex) : ¬ inside openLeft left right w ↔
    (if openLeft then w ≤ left else w < left) ∨ right < w := by
      classical
      cases openLeft <;> simp [inside, imp_iff_not_or]
  constructor
  · intro all
    exact ⟨fun w h => all w ((side w).mpr (Or.inl h)),
      fun w h => all w ((side w).mpr (Or.inr h))⟩
  · rintro ⟨low, high⟩ w outside
    rcases (side w).mp outside with h | h
    · exact low w h
    · exact high w h

def rep (edge : Vertex → Vertex → Prop) (openLeft : Bool) (left right a : Vertex) : Prop :=
  inside openLeft left right a ∧
    ¬ ∃ b, b < a ∧ inside openLeft left right b ∧ outsideEq edge openLeft left right a b

def chain (predicate : Vertex → Prop) (a : Vertex) : ℕ → Prop
  | 0 => True
  | j + 1 => ∃ b, b < a ∧ predicate b ∧ chain predicate b j

def cursor (rightSlot : Bool) : Fin 4 := if rightSlot then 3 else 2

def insideF (openLeft : Bool) (a : Fin 4) : Formula :=
  .conj (if openLeft then .lt 0 a else .neg (.lt a 0)) (.neg (.lt 1 a))

def outsideEqF (openLeft : Bool) (a b : Fin 4) : Formula :=
  .conj
    (.neg (.ex 1 (.conj (if openLeft then .neg (.lt 0 1) else .lt 1 0)
      (.neg (.iff (.edge a 1) (.edge b 1))))))
    (.neg (.ex 0 (.conj (.lt 1 0) (.neg (.iff (.edge a 0) (.edge b 0))))))

def repF (openLeft rightSlot : Bool) : Formula :=
  let a := cursor rightSlot
  let b := cursor (!rightSlot)
  .conj (insideF openLeft a)
    (.neg (.ex b (.conj (.lt b a) (.conj (insideF openLeft b) (outsideEqF openLeft a b)))))

/-- Binding the spare cursor shadows it only in this subformula. -/
def beforeF (openLeft rightSlot : Bool) : ℕ → Formula
  | 0 => .top
  | j + 1 => .ex (cursor (!rightSlot))
      (.conj (.lt (cursor (!rightSlot)) (cursor rightSlot))
        (.conj (repF openLeft (!rightSlot)) (beforeF openLeft (!rightSlot) j)))

def ordinalF (openLeft rightSlot : Bool) (j : ℕ) : Formula :=
  .conj (repF openLeft rightSlot)
    (.conj (beforeF openLeft rightSlot j) (.neg (beforeF openLeft rightSlot (j + 1))))

def Formula.rename (slots : Fin 4 ≃ Fin 4) : Formula → Formula
  | .top => .top
  | .edge a b => .edge (slots a) (slots b)
  | .lt a b => .lt (slots a) (slots b)
  | .conj p q => .conj (p.rename slots) (q.rename slots)
  | .iff p q => .iff (p.rename slots) (q.rename slots)
  | .neg p => .neg (p.rename slots)
  | .ex a p => .ex (slots a) (p.rename slots)

theorem holds_rename (edge : Vertex → Vertex → Prop) (env : Fin 4 → Vertex)
    (slots : Fin 4 ≃ Fin 4) (formula : Formula) :
    holds edge env (formula.rename slots) ↔ holds edge (env ∘ slots) formula := by
  induction formula generalizing env with
  | top | edge | lt => rfl
  | conj p q hp hq => simp [Formula.rename, holds, hp, hq]
  | iff p q hp hq => simp [Formula.rename, holds, hp, hq]
  | neg p hp => simp [Formula.rename, holds, hp]
  | ex a p hp =>
    simp only [Formula.rename, holds, hp]
    apply exists_congr
    intro v
    have newEnv : Function.update env (slots a) v ∘ slots = Function.update (env ∘ slots) a v := by
      funext b
      by_cases h : b = a
      · subst b
        simp
      · have different : slots b ≠ slots a := fun e => h (slots.injective e)
        simp [Function.comp_apply, Function.update_of_ne h, Function.update_of_ne different]
    rw [newEnv]

theorem holds_repF (edge : Vertex → Vertex → Prop) (env : Fin 4 → Vertex)
    (openLeft rightSlot : Bool) :
    holds edge env (repF openLeft rightSlot) ↔
      rep edge openLeft (env 0) (env 1) (env (cursor rightSlot)) := by
  classical
  cases openLeft <;> cases rightSlot <;>
    simp [holds, repF, rep, outsideEqF, outsideEq_split, insideF, inside, cursor]

/-- A chain of any fixed length is expressed using the same four slots. -/
theorem holds_beforeF (edge : Vertex → Vertex → Prop) (env : Fin 4 → Vertex)
    (openLeft rightSlot : Bool) (j : ℕ) :
    holds edge env (beforeF openLeft rightSlot j) ↔
      chain (rep edge openLeft (env 0) (env 1)) (env (cursor rightSlot)) j := by
  induction j generalizing env rightSlot with
  | zero => rfl
  | succ j ih =>
    cases rightSlot <;> simp [beforeF, holds, holds_repF, chain, cursor, ih]

noncomputable def earlier [Fintype Vertex] (predicate : Vertex → Prop) (a : Vertex) : Finset Vertex :=
  open Classical in
  Finset.univ.filter fun b => b < a ∧ predicate b

theorem mem_earlier [Fintype Vertex] (predicate : Vertex → Prop) (a b : Vertex) :
    b ∈ earlier predicate a ↔ b < a ∧ predicate b := by
  classical
  simp [earlier]

theorem chain_iff_card [Fintype Vertex] (predicate : Vertex → Prop) (a : Vertex) (j : ℕ) :
    chain predicate a j ↔ j ≤ (earlier predicate a).card := by
  classical
  induction j generalizing a with
  | zero => simp [chain]
  | succ j ih =>
    constructor
    · rintro ⟨b, ba, hb, pred⟩
      have subset : earlier predicate b ⊆ earlier predicate a := by
        intro u hu
        obtain ⟨ub, hpu⟩ := (mem_earlier predicate b u).mp hu
        exact (mem_earlier predicate a u).mpr ⟨ub.trans ba, hpu⟩
      have bNew : b ∈ earlier predicate a := (mem_earlier predicate a b).mpr ⟨ba, hb⟩
      have bOld : b ∉ earlier predicate b := fun h => (lt_irrefl b) ((mem_earlier predicate b b).mp h).1
      have ltCard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨subset, fun eq => bOld (eq ▸ bNew)⟩)
      exact Nat.succ_le_of_lt ((ih b).mp pred |>.trans_lt ltCard)
    · intro bound
      have inhabited : (earlier predicate a).Nonempty := by
        apply Finset.card_pos.mp
        omega
      let b := (earlier predicate a).max' inhabited
      have bMem : b ∈ earlier predicate a := Finset.max'_mem _ _
      obtain ⟨ba, bp⟩ := (mem_earlier predicate a b).mp bMem
      have earlierSplit : earlier predicate a = insert b (earlier predicate b) := by
        ext u
        rw [Finset.mem_insert, mem_earlier, mem_earlier]
        constructor
        · intro hm
          have ub : u ≤ b := Finset.le_max' _ _ ((mem_earlier predicate a u).mpr hm)
          exact ub.eq_or_lt.elim Or.inl (fun lt => Or.inr ⟨lt, hm.2⟩)
        · rintro (rfl | ⟨ub, up⟩)
          · exact ⟨ba, bp⟩
          · exact ⟨ub.trans ba, up⟩
      have bNew : b ∉ earlier predicate b := fun h => (lt_irrefl b) ((mem_earlier predicate b b).mp h).1
      rw [earlierSplit, Finset.card_insert_of_notMem bNew] at bound
      exact ⟨b, ba, bp, (ih b).mpr (Nat.le_of_succ_le_succ bound)⟩

/-- The zero-based representative ordinal is expressed over the four-slot vocabulary. -/
theorem holds_ordinalF [Fintype Vertex] (edge : Vertex → Vertex → Prop) (env : Fin 4 → Vertex)
    (openLeft rightSlot : Bool) (j : ℕ) :
    holds edge env (ordinalF openLeft rightSlot j) ↔
      rep edge openLeft (env 0) (env 1) (env (cursor rightSlot)) ∧
      (earlier (rep edge openLeft (env 0) (env 1)) (env (cursor rightSlot))).card = j := by
  simp only [ordinalF, holds, holds_repF, holds_beforeF, chain_iff_card]
  constructor
  · rintro ⟨representative, enough, notMore⟩
    exact ⟨representative, by omega⟩
  · rintro ⟨representative, rank⟩
    exact ⟨representative, by omega, by omega⟩

end PEqualNP.Research.FourSlotRepresentatives

#print axioms PEqualNP.Research.FourSlotRepresentatives.holds_rename
#print axioms PEqualNP.Research.FourSlotRepresentatives.outsideEq_split
#print axioms PEqualNP.Research.FourSlotRepresentatives.holds_repF
#print axioms PEqualNP.Research.FourSlotRepresentatives.holds_beforeF
#print axioms PEqualNP.Research.FourSlotRepresentatives.chain_iff_card
#print axioms PEqualNP.Research.FourSlotRepresentatives.holds_ordinalF
