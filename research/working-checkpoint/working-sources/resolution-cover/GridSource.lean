import PEqualNP.Search.Helpers.Tseitin
import PEqualNP.Search.Helpers.SplitGrid

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity
open PEqualNP.Search.Helpers
open scoped BigOperators

namespace ClauseIndex

variable {v : Nat} (F : Finset (Clause (Fin v)))

noncomputable def row (h : Fin F.card) : Clause (Fin v) :=
  (F.equivFin.symm h).val

theorem row_mem (h : Fin F.card) : row F h ∈ F :=
  (F.equivFin.symm h).property

theorem mem_family_iff (C : Clause (Fin v)) :
    C ∈ F ↔ ∃ h : Fin F.card, row F h = C := by
  constructor
  · intro hC
    refine ⟨F.equivFin ⟨C,hC⟩, ?_⟩
    exact congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨C,hC⟩)
  · rintro ⟨h,rfl⟩
    exact row_mem F h

noncomputable def lengths (h : Fin F.card) : Nat := (row F h).card

/-- The dependent clause representation used by `SparseTriples.Formula`. -/
noncomputable def formula (h : Fin F.card) (j : Fin (lengths F h)) : Fin v × Bool :=
  ((row F h).equivFin.symm j).val

theorem mem_row_iff (h : Fin F.card) (l : Fin v × Bool) :
    l ∈ row F h ↔ ∃ j : Fin (lengths F h), formula F h j = l := by
  constructor
  · intro hl
    refine ⟨(row F h).equivFin ⟨l,hl⟩, ?_⟩
    exact congrArg Subtype.val ((row F h).equivFin.symm_apply_apply ⟨l,hl⟩)
  · rintro ⟨j,rfl⟩
    exact ((row F h).equivFin.symm j).property

theorem row_eq_image (h : Fin F.card) :
    row F h = Finset.univ.image (formula F h) := by
  ext l
  rw [mem_row_iff, Finset.mem_image]
  simp

theorem indexed_satisfies_iff (Y : Fin v → Bool) :
    (∀ h : Fin F.card, ∃ j : Fin (lengths F h), Y (formula F h j).1 = (formula F h j).2) ↔
      Satisfies Y (↑F : Set (Clause (Fin v))) := by
  constructor
  · intro sat C hC
    obtain ⟨h,rfl⟩ := (mem_family_iff F C).mp hC
    obtain ⟨j,hj⟩ := sat h
    exact ⟨formula F h j, (mem_row_iff F h _).mpr ⟨j,rfl⟩, hj⟩
  · intro sat h
    obtain ⟨l,hl,truth⟩ := sat (row F h) (row_mem F h)
    obtain ⟨j,rfl⟩ := (mem_row_iff F h l).mp hl
    exact ⟨j,truth⟩

end ClauseIndex

namespace GridSource

def gridParameter (K : Nat) : Nat := 3 * (K + 1)

def sideLength (K : Nat) : Nat := gridParameter K + 2

abbrev variableCount (K : Nat) : Nat := Fintype.card (SplitGrid.E (gridParameter K))

abbrev vertices (K : Nat) : Nat := Fintype.card (SplitGrid.V (gridParameter K))

theorem variables_eq (K : Nat) : variableCount K = 3 * (sideLength K)^2 := by
  simp only [variableCount, sideLength, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem vertices_eq (K : Nat) : vertices K = 2 * (sideLength K)^2 := by
  simp only [vertices, sideLength, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

noncomputable def graph (K : Nat) : EdgeGraph (vertices K) (variableCount K) :=
  SplitGrid.G (gridParameter K)

private theorem vertices_two (K : Nat) : 2 ≤ vertices K := by
  rw [vertices_eq]
  have positive : 1 ≤ sideLength K := by unfold sideLength; omega
  nlinarith

private theorem degree_le (K : Nat) (x : Fin (vertices K)) :
    ((graph K).incident x).card ≤ 3 := by
  exact (EdgeGraph.ofEquiv_incident_card _ _ _ (SplitGrid.loopless _) x).trans
    (SplitGrid.deg_le _ _)

private theorem big_component (K : Nat) (S : Finset (Fin (variableCount K)))
    (hS : S.card ≤ K + 1) : ∃ x, (graph K).BigComp S x :=
  SplitGrid.bigComp (gridParameter K) (K + 1) (by rfl) S hS

noncomputable def charge (K : Nat) : Fin (vertices K) :=
  Classical.choose (big_component K ∅ (by simp))

noncomputable def clauses (K : Nat) : Finset (Clause (Fin (variableCount K))) :=
  tseitin (graph K) (charge K)

noncomputable def lengths (K : Nat) := ClauseIndex.lengths (clauses K)

noncomputable def formula (K : Nat) (h : Fin (clauses K).card) (j : Fin (lengths K h)) :
    Fin (variableCount K) × Bool := ClauseIndex.formula (clauses K) h j

theorem width3 (K : Nat) (h : Fin (clauses K).card) : lengths K h ≤ 3 :=
  tseitin_width (graph K) (charge K) (degree_le K) _ (ClauseIndex.row_mem (clauses K) h)

theorem unsat (K : Nat) : ¬ Satisfiable (↑(clauses K) : Set (Clause (Fin (variableCount K)))) :=
  tseitin_unsat (graph K) (charge K)

theorem duplicator (K : Nat) :
    Nonempty (DuplicatorStrategy (↑(clauses K) : Set (Clause (Fin (variableCount K)))) K) :=
  tseitin_duplicator (graph K) (charge K) K (vertices_two K) (big_component K)
    (Classical.choose_spec (big_component K ∅ (by simp)))

theorem lengths_positive (K : Nat) (h : Fin (clauses K).card) : 0 < lengths K h := by
  obtain ⟨D⟩ := duplicator K
  by_contra! small
  have empty : ClauseIndex.row (clauses K) h = ∅ := Finset.card_eq_zero.mp (by
    change lengths K h = 0
    omega)
  exact D.no_falsify ∅ D.empty_mem _ (ClauseIndex.row_mem (clauses K) h)
    (by simp [empty, Falsifies])

theorem indexed_unsat (K : Nat) (Y : Fin (variableCount K) → Bool) :
    ¬ ∀ h : Fin (clauses K).card, ∃ j : Fin (lengths K h),
      Y (formula K h j).1 = (formula K h j).2 := by
  intro sat
  exact unsat K ⟨Y, (ClauseIndex.indexed_satisfies_iff (clauses K) Y).mp sat⟩

private theorem tseitin_card_le {m v : Nat} (G : EdgeGraph m v) (z : Fin m)
    (hdegree : ∀ x, (G.incident x).card ≤ 3) : (tseitin G z).card ≤ 8 * m := by
  classical
  let part (x : Fin m) := ((G.incident x).powerset.filter
    (fun T => (T.card % 2 = 1) ≠ (x = z))).image (tseitinClause G x)
  have hpart (x : Fin m) : (part x).card ≤ 8 := by
    unfold part
    calc
      _ ≤ ((G.incident x).powerset.filter (fun T => (T.card % 2 = 1) ≠ (x = z))).card :=
        Finset.card_image_le
      _ ≤ (G.incident x).powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ (G.incident x).card := Finset.card_powerset _
      _ ≤ 8 := Nat.pow_le_pow_right (by decide) (hdegree x)
  change (Finset.univ.biUnion part).card ≤ 8 * m
  calc
    _ ≤ ∑ x, (part x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin m, 8 := Finset.sum_le_sum fun x _ => hpart x
    _ = 8 * m := by simp [Nat.mul_comm]

theorem card_le (K : Nat) : (clauses K).card ≤ 16 * (sideLength K)^2 := by
  calc
    (clauses K).card ≤ 8 * vertices K := tseitin_card_le (graph K) (charge K) (degree_le K)
    _ = 16 * (sideLength K)^2 := by rw [vertices_eq]; omega

theorem occurrences_le (K : Nat) :
    (∑ h : Fin (clauses K).card, lengths K h) ≤ 3 * (clauses K).card := by
  calc
    _ ≤ ∑ _ : Fin (clauses K).card, 3 := Finset.sum_le_sum fun h _ => width3 K h
    _ = 3 * (clauses K).card := by simp [Nat.mul_comm]

end GridSource

end PEqualNP.ResolutionCover
