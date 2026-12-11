import Mathlib
import PEqualNP.Defs.ProofComplexityLin

namespace ParityProofLiftingAudit

open PEqualNP.ProofComplexity

abbrev V := Fin 3

def t (s : Bool) : LinEq V := (Finset.univ, s)

def vertexClause (s x y : Bool) : Clause V :=
  {(0, !x), (1, !y), (2, s ^^ x ^^ y)}

def vertexFormula (s : Bool) : Set (LinClause V) :=
  {C | ∃ x y, C = linOfClause (vertexClause s x y)}

def withParity (s x y : Bool) : LinClause V :=
  {(({0} : Finset V), !x), (({1} : Finset V), !y), t s}

def half (s x : Bool) : LinClause V := {(({0} : Finset V), !x), t s}

private theorem weakToParity : ∀ (s x y : Bool) (a : V → Bool),
    LinClauseSat a (linOfClause (vertexClause s x y)) → LinClauseSat a (withParity s x y) := by
  unfold LinClauseSat LinEqSat
  simp only [Nat.odd_iff]
  decide

private theorem resolveY (s x : Bool) :
    IsLinResolvent (withParity s x true) (withParity s x false) (half s x) := by
  refine ⟨{1}, ?_, ?_, ?_⟩ <;> cases s <;> cases x <;> decide

private theorem resolveX (s : Bool) : IsLinResolvent (half s true) (half s false) {t s} := by
  refine ⟨{0}, ?_, ?_, ?_⟩ <;> cases s <;> decide

private theorem addFace (s x y : Bool) {ρ : List (LinClause V)}
    (h : IsLinDerivation (vertexFormula s) ρ) :
    IsLinDerivation (vertexFormula s) (withParity s x y :: linOfClause (vertexClause s x y) :: ρ) :=
  .weak (.ax h ⟨x,y,rfl⟩) (by simp) (weakToParity s x y)

private theorem addHalf (s x : Bool) {ρ : List (LinClause V)}
    (h : IsLinDerivation (vertexFormula s) ρ) :
    IsLinDerivation (vertexFormula s)
      (half s x :: withParity s x true :: linOfClause (vertexClause s x true) ::
        withParity s x false :: linOfClause (vertexClause s x false) :: ρ) :=
  .res (addFace s x true (addFace s x false h)) (by simp) (by simp) (resolveY s x)

def localProof (s : Bool) : List (LinClause V) :=
  [{t s}, half s true, withParity s true true, linOfClause (vertexClause s true true),
    withParity s true false, linOfClause (vertexClause s true false),
    half s false, withParity s false true, linOfClause (vertexClause s false true),
    withParity s false false, linOfClause (vertexClause s false false)]

/-- The standard four cubic Tseitin clauses derive the parity equation in width three. -/
theorem cubicParityProof (s : Bool) :
    IsLinDerivation (vertexFormula s) (localProof s) ∧
    (localProof s).length = 11 ∧ (∀ C ∈ localProof s, C.card ≤ 3) ∧ {t s} ∈ localProof s := by
  have h := addHalf s true (addHalf s false IsLinDerivation.nil)
  refine ⟨.res h (by simp) (by simp) (resolveX s), rfl, ?_, by simp [localProof]⟩
  intro C hC
  simp only [localProof, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases s <;> decide

def choices {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | x :: xs => x.flatMap (fun l => (choices xs).map (l :: ·))

/-- The representative-only clause is one of the clauses obtained by distributivity. -/
theorem chooseFirst_mem {α β : Type*} (first second : α → β) (xs : List α) :
    xs.map first ∈ choices (xs.map (fun x => [first x, second x])) := by
  induction xs with
  | nil => simp [choices]
  | cons x xs ih =>
    apply List.mem_flatMap.mpr
    exact ⟨first x, by simp, List.mem_map.mpr ⟨xs.map first, ih, rfl⟩⟩

/-- A one-direction occurrence-alias clause suffices for the exact ordinary resolution step. -/
theorem aliasResolvent {W U : Type} [DecidableEq W] [DecidableEq U] (u : U) (l : Literal W)
    (D : Clause (W ⊕ U)) (fresh : (Sum.inr u, true) ∉ D) :
    IsResolvent (insert (Sum.inr u, true) D) {(Sum.inr u, false), (Sum.inl l.1, l.2)}
      (insert (Sum.inl l.1, l.2) D) := by
  refine ⟨Sum.inr u, by simp, by simp, ?_⟩
  rw [Finset.erase_insert fresh]
  rw [Finset.erase_insert (by simp)]
  ext v
  simp [or_comm]

end ParityProofLiftingAudit
