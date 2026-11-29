import PartiteColorRobustMatching

namespace PEqualNP.ResolutionCover.BinaryWeights

open scoped BigOperators
open Polytope (point weightedScore)

variable {U V : Type}

/-- Assign each marked row its input weight and each unmarked row weight zero. -/
noncomputable def markedZeroProjection (mark : U ↪ V) (t : V) : ℝ ⊕ U :=
  Sum.map (fun _ => 0) id (markedOneProjection mark t)

@[simp] theorem markedZeroProjection_at_mark (mark : U ↪ V) (e : U) :
    markedZeroProjection mark (mark e) = .inr e := by
  simp [markedZeroProjection]

theorem markedZeroProjection_binary (mark : U ↪ V) (w : U → ℝ)
    (binary : ∀ e, w e = 0 ∨ w e = 1) (t : V) :
    (markedZeroProjection mark t).elim id w = 0 ∨ (markedZeroProjection mark t).elim id w = 1 := by
  unfold markedZeroProjection
  cases markedOneProjection mark t with
  | inl c => exact Or.inl rfl
  | inr e => exact binary e

theorem projected_zero_marked_score [Fintype U] [Fintype V] (mark : U ↪ V)
    (w : U → ℝ) (b : V → Bool) :
    weightedScore (fun t => (markedZeroProjection mark t).elim id w) (point b) =
      ∑ e, w e * point b (mark e) := by
  classical
  unfold weightedScore
  calc
    _ = ∑ t ∈ Finset.univ.map mark, (markedZeroProjection mark t).elim id w * point b t := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ outside
      have missed : ¬ ∃ e, mark e = t := by
        rintro ⟨e, eq⟩
        exact outside (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, eq⟩)
      simp [markedZeroProjection, markedOneProjection, missed]
    _ = _ := by simp only [Finset.sum_map, markedZeroProjection_at_mark, Sum.elim_inr]

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite.Collision

open scoped BigOperators
open PEqualNP.ResolutionCover.BinaryWeights (markedZeroProjection projected_zero_marked_score)
open PEqualNP.ResolutionCover.Polytope (point weightedScore)
open PEqualNP.ResolutionCover.MonotoneReal (binary)

variable {k c h : ℕ}

/-- Select the pair of chosen vertices in a pair of parts with intersecting lists. -/
def testFor (N : Fin k → Finset (Fin c)) (m : ℕ) (choose : Fin k → Fin m) :
    PartPair N ↪ Test N m :=
  ⟨fun p => (p, (choose p.val.1, choose p.val.2)), fun _ _ same => congrArg Prod.fst same⟩

theorem positive_iff_testFor (N : Fin k → Finset (Fin c)) (m : ℕ) (choose : Fin k → Fin m)
    (e : Test N m) : positive N m choose e = true ↔ e = testFor N m choose e.1 := by
  rw [positive_true_iff]
  constructor
  · intro selected
    exact Prod.ext rfl (Prod.ext selected.1 selected.2)
  · intro eq
    exact ⟨congrArg (fun t : Test N m => t.2.1) eq, congrArg (fun t : Test N m => t.2.2) eq⟩

theorem unique_positive_test (N : Fin k → Finset (Fin c)) (m : ℕ)
    (choose : Fin k → Fin m) (p : PartPair N) :
    ∃! e : Test N m, e.1 = p ∧ positive N m choose e = true := by
  refine ⟨testFor N m choose p, ⟨rfl, (positive_iff_testFor N m choose _).mpr rfl⟩, ?_⟩
  rintro e ⟨same, selected⟩
  exact ((positive_iff_testFor N m choose e).mp selected).trans (congrArg (testFor N m choose) same)

theorem card_positive_tests (N : Fin k → Finset (Fin c)) (m : ℕ) (choose : Fin k → Fin m) :
    (Finset.univ.filter (fun e => positive N m choose e = true)).card = collisionPairCount N := by
  have selected : Finset.univ.filter (fun e => positive N m choose e = true) =
      Finset.univ.map (testFor N m choose) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hit
      exact ⟨e.1, ((positive_iff_testFor N m choose e).mp hit).symm⟩
    · rintro ⟨p, rfl⟩
      exact (positive_iff_testFor N m choose _).mpr rfl
  rw [selected, Finset.card_map, Finset.card_univ]
  exact Fintype.card_subtype (fun p : Fin k × Fin k => p.1 < p.2 ∧ ¬ Disjoint (N p.1) (N p.2))

theorem zero_projected_partite_score (N : Fin k → Finset (Fin c)) (m : ℕ)
    (M : PartiteMarkedBoard (pairs N m) h) (x : Test N m → Bool)
    (b : ↥M.board → Bool) (choose : Fin k → Fin m)
    (reads : ∀ e, b (M.mark e) = fill (pairs N m) choose (signal e)) :
    weightedScore (fun t => (markedZeroProjection M.mark t).elim id (binary x)) (point b) =
      (collisionPairCount N : ℝ) - ((lostTests (pairs N m) x choose).card : ℝ) := by
  rw [projected_zero_marked_score]
  have count : (∑ e, if positive N m choose e then (1 : ℝ) else 0) = collisionPairCount N := by
    rw [← Finset.sum_filter]
    simp [card_positive_tests N m choose]
  have split : (∑ e, binary x e * point b (M.mark e)) +
      (∑ e, if fill (pairs N m) choose (signal e) then 1 - binary x e else 0) =
        ∑ e, if positive N m choose e then (1 : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    cases picked : fill (pairs N m) choose (signal e) <;> simp [point, reads e, positive, picked]
  rw [sum_lostTests, count] at split
  linarith

end PEqualNP.SparsePartite.Collision
