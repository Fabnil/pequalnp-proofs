import Mathlib

namespace PEqualNP.Research.LocalReadTranscript

/-- The raw query coordinates of the two children may differ. -/
inductive Reader (E V : Type*) where
  | leaf (value : V)
  | ask (cell : E) (onZero onOne : Reader E V)

/-- Recover a query coordinate from an external response string. -/
def queryAt {E V : Type*} : Reader E V → (ℕ → Bool) → ℕ → Option E
  | .leaf _, _, _ => none
  | .ask cell _ _, _, 0 => some cell
  | .ask _ onZero onOne, answers, k + 1 =>
      queryAt (if answers 0 then onOne else onZero) (fun i => answers (i + 1)) k

theorem queryAt_eq_of_prior {E V : Type*} (tree : Reader E V) (u v : ℕ → Bool)
    (k : ℕ) (agree : ∀ i < k, u i = v i) : queryAt tree u k = queryAt tree v k := by
  induction k generalizing tree u v with
  | zero => cases tree <;> rfl
  | succ k ih =>
    cases tree with
    | leaf => rfl
    | ask cell onZero onOne =>
      have first := agree 0 (by omega)
      simp only [queryAt, first]
      apply ih
      intro i hi
      exact agree (i + 1) (by omega)

/-- In recovering a marked set of queries, the last marked answer is free.
Unmarked replies have a public default before the last marked query. -/
theorem marked_queries_recovered {E V : Type*} (tree : Reader E V) (u v : ℕ → Bool)
    (marked : Finset ℕ) (last : ℕ) (latest : ∀ k ∈ marked, k ≤ last)
    (sameMarked : ∀ i ∈ marked, i < last → u i = v i)
    (default : ∀ i < last, i ∉ marked → u i = false ∧ v i = false) :
    ∀ k ∈ marked, queryAt tree u k = queryAt tree v k := by
  intro k hk
  apply queryAt_eq_of_prior
  intro i hi
  have before : i < last := by have := latest k hk; omega
  by_cases included : i ∈ marked
  · exact sameMarked i included before
  · obtain ⟨uz, vz⟩ := default i before included
    rw [uz, vz]

/-- A transcript stores the marked read times and just the preceding
marked answers. -/
abbrev TranscriptCode (depth marked : ℕ) :=
  ↥((Finset.univ : Finset (Fin depth)).powersetCard marked) × (Fin (marked - 1) → Bool)

theorem transcript_code_card (depth marked : ℕ) :
    Fintype.card (TranscriptCode depth marked) = Nat.choose depth marked * 2 ^ (marked - 1) := by
  simp [TranscriptCode]

end PEqualNP.Research.LocalReadTranscript

#print axioms PEqualNP.Research.LocalReadTranscript.marked_queries_recovered
#print axioms PEqualNP.Research.LocalReadTranscript.transcript_code_card
