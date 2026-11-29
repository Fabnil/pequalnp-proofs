import PickTestBoard
import TestAvoidance

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open BinaryWeights (markedZeroProjection projected_zero_marked_score minimumProbe minimumProbe_levels)
open Polytope (point weightedScore)
open scoped BigOperators

variable {k c m M h : ℕ} {N : Fin k → Finset (Fin c)}

noncomputable def domainTagWires (j : Fin k → (Fin m ↪ Fin M)) :
    MarkKind k M (Test N M) → ℝ ⊕ Test N m := by
  classical
  exact fun tag => match tag with
  | .inl (i,a) => .inl (if ∃ b, j i b = a then 0 else 1)
  | .inr test =>
    if hit : ∃ e, embedTests N j e = test then .inr (Classical.choose hit) else .inl 0

@[simp] theorem domainTagWires_at_test (j : Fin k → (Fin m ↪ Fin M)) (e : Test N m) :
    domainTagWires (N := N) j (.inr (embedTests N j e)) = .inr e := by
  classical
  have hit : ∃ x, embedTests N j x = embedTests N j e := ⟨e,rfl⟩
  simp only [domainTagWires, dite_eq_left hit]
  exact congrArg Sum.inr ((embedTests N j).injective (Classical.choose_spec hit))

theorem domainTagWires_unmapped_test (j : Fin k → (Fin m ↪ Fin M)) (e : Test N M)
    (unmapped : ¬∃ x, embedTests N j x = e) : domainTagWires j (.inr e) = Sum.inl 0 := by
  classical
  simp [domainTagWires, unmapped]

noncomputable def domainBoardWires (B : PickTestBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (v : ↥B.board) : ℝ ⊕ Test N m :=
  (markedZeroProjection B.mark v).elim Sum.inl (domainTagWires j)

noncomputable def domainTagWeight (j : Fin k → (Fin m ↪ Fin M)) (x : Test N m → Bool)
    (t : MarkKind k M (Test N M)) : ℝ :=
  (domainTagWires j t).elim id (minimumProbe 0 1 x)

noncomputable def domainBoardWeight (B : PickTestBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (x : Test N m → Bool) (v : ↥B.board) : ℝ :=
  (domainBoardWires B j v).elim id (minimumProbe 0 1 x)

theorem domainTagWeight_binary (j : Fin k → (Fin m ↪ Fin M)) (x : Test N m → Bool)
    (t : MarkKind k M (Test N M)) : domainTagWeight j x t = 0 ∨ domainTagWeight j x t = 1 := by
  classical
  cases t with
  | inl v =>
    rcases v with ⟨i,a⟩
    by_cases inside : ∃ b, j i b = a <;> simp [domainTagWeight, domainTagWires, inside]
  | inr e =>
    by_cases hit : ∃ t, embedTests N j t = e
    · simpa [domainTagWeight, domainTagWires, hit] using minimumProbe_levels 0 1 x (Classical.choose hit)
    · simp [domainTagWeight, domainTagWires, hit]

private theorem domainBoardWeight_eq (B : PickTestBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (x : Test N m → Bool) (v : ↥B.board) :
    domainBoardWeight B j x v = (markedZeroProjection B.mark v).elim id (domainTagWeight j x) := by
  unfold domainBoardWeight domainBoardWires domainTagWeight
  cases markedZeroProjection B.mark v <;> rfl

theorem domainBoardWeight_binary (B : PickTestBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (x : Test N m → Bool) (v : ↥B.board) :
    domainBoardWeight B j x v = 0 ∨ domainBoardWeight B j x v = 1 := by
  rw [domainBoardWeight_eq]
  exact BinaryWeights.markedZeroProjection_binary B.mark (domainTagWeight j x)
    (domainTagWeight_binary j x) v

theorem domain_cover_score (B : PickTestBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (x : Test N m → Bool) (flags : ↥B.board → Bool) :
    weightedScore (domainBoardWeight B j x) (point flags) =
      ∑ t, domainTagWeight j x t * point flags (B.mark t) := by
  rw [show domainBoardWeight B j x = _ from funext (domainBoardWeight_eq B j x)]
  exact projected_zero_marked_score B.mark (domainTagWeight j x) flags

/-- If no active test mark is exceptional, every exceptional input is fixed. -/
theorem domainWires_constant_on (B : PickTestBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (bad : Finset ↥B.board)
    (avoids : ∀ e : Test N m, B.mark (.inr (embedTests N j e)) ∉ bad) :
    ∀ v ∈ bad, ∃ constant, domainBoardWires B j v = .inl constant := by
  classical
  intro v inBad
  by_cases marked : ∃ t, B.mark t = v
  · obtain ⟨t,rfl⟩ := marked
    rw [domainBoardWires, BinaryWeights.markedZeroProjection_at_mark, Sum.elim_inr]
    cases t with
    | inl i =>
      rcases i with ⟨p,a⟩
      exact ⟨_, rfl⟩
    | inr e =>
      have unmapped : ¬∃ t, embedTests N j t = e := by
        rintro ⟨t,rfl⟩
        exact avoids t inBad
      exact ⟨0, domainTagWires_unmapped_test j e unmapped⟩
  · exact ⟨0, by
      simp [domainBoardWires, markedZeroProjection, BinaryWeights.markedOneProjection, marked]⟩

end PEqualNP.SparsePartite.Collision
