import PEqualNP.MetaComplexity.Helpers.Hardwire
import PEqualNP.MetaComplexity.L011

namespace WitnessBudgetRegions

inductive Addr (Y A G : Type)
  | mode
  | witness (i : Y)
  | previous (v : A)
  | guard (g : G)

section
variable {U Z Y A G : Type}
variable (readAt : U → List A) (oldTest : U → List Bool → Prop)
variable (witnessTest : (Y → Bool) → Z → Prop) (guardBit : G → Bool)

abbrev Valid (table : Addr Y A G → Bool) : Prop :=
  ∀ u z g, if table .mode then
    oldTest u ((readAt u).map fun v => table (.previous v)) ∧
      table (.guard g) = guardBit g
  else witnessTest (fun j => table (.witness j)) z

def cheap (y : Y → Bool) : Addr Y A G → Bool
  | .witness j => y j
  | _ => false

def fallback (old : A → Bool) : Addr Y A G → Bool
  | .mode => true
  | .previous v => old v
  | .guard g => guardBit g
  | .witness _ => false

theorem cheap_valid (y : Y → Bool) (hy : ∀ z, witnessTest y z) :
    Valid readAt oldTest witnessTest guardBit (cheap y) := by
  intro u z g
  simpa [cheap] using hy z

theorem fallback_valid (old : A → Bool)
    (ho : ∀ u, oldTest u ((readAt u).map old)) :
    Valid readAt oldTest witnessTest guardBit (fallback guardBit old) := by
  intro u z g
  simpa [fallback] using ho u

variable [Nonempty U] [Nonempty Z] [Nonempty G]

theorem valid_iff (table : Addr Y A G → Bool) :
    Valid readAt oldTest witnessTest guardBit table ↔
      (table .mode = false ∧ ∀ z, witnessTest (fun j => table (.witness j)) z) ∨
      (table .mode = true ∧
        (∀ u, oldTest u ((readAt u).map fun v => table (.previous v))) ∧
        ∀ g, table (.guard g) = guardBit g) := by
  let u₀ : U := Classical.choice inferInstance
  let z₀ : Z := Classical.choice inferInstance
  let g₀ : G := Classical.choice inferInstance
  constructor
  · intro h
    cases hm : table .mode with
    | false =>
      exact Or.inl ⟨rfl, fun z => by simpa [hm] using h u₀ z g₀⟩
    | true =>
      have hcheck (u : U) (z : Z) (g : G) :
          oldTest u ((readAt u).map fun v => table (.previous v)) ∧
            table (.guard g) = guardBit g := by simpa [hm] using h u z g
      exact Or.inr ⟨rfl, fun u => (hcheck u z₀ g₀).1, fun g => (hcheck u₀ z₀ g).2⟩
  · rintro (⟨hm, hsmall⟩ | ⟨hm, hold, hguard⟩) u z g
    · simpa [hm] using hsmall z
    · simpa [hm] using And.intro (hold u) (hguard g)

theorem small_region_iff (small : (Addr Y A G → Bool) → Prop)
    (hcheap : ∀ y, small (cheap y))
    (hguard : ∀ table, (∀ g, table (.guard g) = guardBit g) → ¬small table) :
    (∃ table, small table ∧ Valid readAt oldTest witnessTest guardBit table) ↔
      ∃ y, ∀ z, witnessTest y z := by
  constructor
  · rintro ⟨table, hs, ht⟩
    rcases (valid_iff readAt oldTest witnessTest guardBit table).mp ht with
      ⟨_, h⟩ | ⟨_, _, h⟩
    · exact ⟨fun i => table (.witness i), h⟩
    · exact False.elim (hguard table h hs)
  · rintro ⟨y, hy⟩
    exact ⟨cheap y, hcheap y, cheap_valid readAt oldTest witnessTest guardBit y hy⟩

end

section AddressWords
variable {Y : Type} [Fintype Y]

def witnessOr (y address : Y → Bool) : Bool :=
  decide (∃ i, y i = true ∧ address i = true)

@[simp] theorem witnessOr_zero (y : Y → Bool) : witnessOr y (fun _ => false) = false := by
  simp [witnessOr]

theorem witnessOr_oneHot [DecidableEq Y] (y : Y → Bool) (j : Y) :
    witnessOr y (fun i => decide (i = j)) = y j := by
  apply Bool.eq_iff_iff.mpr
  simp only [witnessOr, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hj
    exact ⟨j, hj, rfl⟩

end AddressWords

open scoped BigOperators
open PEqualNP.MetaComplexity (HasCircuitSize)
open PEqualNP.MetaComplexity.Helpers (hardwire_max)

def guardParity {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide ((∑ i, if x i then (1 : ℕ) else 0) % 2 = 1)

private theorem guardParity_depends_on_all (n : ℕ) (i : Fin n) :
    ∃ x : Fin n → Bool, guardParity (Function.update x i (!x i)) ≠ guardParity x := by
  refine ⟨fun _ => false, ?_⟩
  change guardParity (Function.update (fun _ => false) i true) ≠ guardParity (fun _ => false)
  have oneHot : Function.update (fun _ => false) i true = fun j => decide (j = i) := by
    funext j
    by_cases h : j = i <;> simp [Function.update, h]
  rw [oneHot]
  simp [guardParity]

/-- A bank of parity values on the first `budget + 2` bits excludes the fallback
mode from a positive budget, regardless of the fixed suffix at that bank. -/
theorem guard_exceeds_budget (budget extra : ℕ) (positive : 0 < budget)
    (value : (Fin (budget + 2 + extra) → Bool) → Bool) (suffix : Fin extra → Bool)
    (correct : ∀ x, value (Fin.append x suffix) = guardParity x) :
    ¬ HasCircuitSize (budget + 2 + extra) value budget := by
  intro small
  have h := hardwire_max (budget + 2) extra value suffix budget small
  rw [funext correct, max_eq_left positive] at h
  have := PEqualNP.MetaComplexity.L011 (budget + 2) guardParity
    (guardParity_depends_on_all (budget + 2)) budget h
  omega

end WitnessBudgetRegions
