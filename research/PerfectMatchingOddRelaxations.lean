import MatchingSwitchAffineBoards
import AffineBoardObjectives
import StableSetCalibratedBound

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open Polytope (LinearFormulation point weightedScore weightedScore_le_on_convexHull
  l1Expansion coordinate_sum_le_of_l1Expansion)
open scoped BigOperators

/-- The edges with both endpoints in the given vertex set. -/
def internalEdges {n : ℕ} (U : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter (fun e => e.val.1 ∈ U ∧ e.val.2 ∈ U)

@[simp] theorem mem_internalEdges {n : ℕ} {U : Finset (Fin n)} {e : Edge n} :
    e ∈ internalEdges U ↔ e.val.1 ∈ U ∧ e.val.2 ∈ U := by
  simp [internalEdges]

/-- Every selected internal edge contributes two distinct vertices of the set. -/
theorem perfectFlag_internal_count {n : ℕ} (U : Finset (Fin n)) {x : Edge n → Bool}
    (perfect : PerfectFlag x) :
    2*((internalEdges U).filter (fun e => x e = true)).card ≤ U.card := by
  let chosen := (internalEdges U).filter (fun e => x e = true)
  have selected (e : ↥chosen) : x e.val = true :=
    (Finset.mem_filter.mp e.property).2
  have inside (e : ↥chosen) : e.val.val.1 ∈ U ∧ e.val.val.2 ∈ U :=
    mem_internalEdges.mp (Finset.mem_filter.mp e.property).1
  have same_edge {e f : ↥chosen} {v : Fin n}
      (he : Incident v e.val) (hf : Incident v f.val) : e = f := by
    obtain ⟨_,_,unique⟩ := perfect v
    exact Subtype.ext ((unique e.val ⟨he,selected e⟩).trans (unique f.val ⟨hf,selected f⟩).symm)
  let ends : ↥chosen ⊕ ↥chosen → ↥U
    | .inl e => ⟨e.val.val.1, (inside e).1⟩
    | .inr e => ⟨e.val.val.2, (inside e).2⟩
  have injective : Function.Injective ends := by
    rintro (a | a) (b | b) eq
    · have atVertex : a.val.val.1 = b.val.val.1 := congrArg Subtype.val eq
      exact congrArg Sum.inl (same_edge (Or.inl rfl) (Or.inl atVertex.symm))
    · have atVertex : a.val.val.1 = b.val.val.2 := congrArg Subtype.val eq
      have same : a=b := same_edge (Or.inl rfl) (Or.inr atVertex.symm)
      subst b
      exact ((ne_of_lt a.val.property) atVertex).elim
    · have atVertex : a.val.val.2 = b.val.val.1 := congrArg Subtype.val eq
      have same : a=b := same_edge (Or.inr rfl) (Or.inl atVertex.symm)
      subst b
      exact ((ne_of_lt a.val.property) atVertex.symm).elim
    · have atVertex : a.val.val.2 = b.val.val.2 := congrArg Subtype.val eq
      exact congrArg Sum.inr (same_edge (Or.inr rfl) (Or.inr atVertex.symm))
  simpa only [Fintype.card_sum, Fintype.card_coe, two_mul] using
    Fintype.card_le_of_injective ends injective

theorem perfectFlag_odd_set_le {n : ℕ} (U : Finset (Fin n)) (odd : Odd U.card)
    {x : Edge n → Bool} (perfect : PerfectFlag x) :
    (∑ e ∈ internalEdges U, point x e) ≤ ((U.card:ℝ)-1)/2 := by
  let chosen := (internalEdges U).filter (fun e => x e = true)
  have count : 2*chosen.card ≤ U.card := perfectFlag_internal_count U perfect
  have strict : 2*chosen.card+1 ≤ U.card := by
    obtain ⟨q, hq⟩ := odd
    omega
  have cast : 2*(chosen.card:ℝ)+1 ≤ (U.card:ℝ) := by exact_mod_cast strict
  have score : (∑ e ∈ internalEdges U, point x e) = (chosen.card:ℝ) := by
    simp [point, chosen, Finset.sum_boole]
  rw [score]
  linarith only [cast]

/-- The internal-edge odd-set inequality holds on the whole perfect matching
polytope, including all convex combinations of perfect matchings. -/
theorem perfectMatching_odd_set_le {m : ℕ} (U : Finset (Fin (m+1))) (odd : Odd U.card)
    {x : Edge (m+1) → ℝ} (member : x ∈ PerfectMatchingPolytope m) :
    (∑ e ∈ internalEdges U, x e) ≤ ((U.card:ℝ)-1)/2 := by
  let mask (e : Edge (m+1)) : ℝ := if e ∈ internalEdges U then 1 else 0
  have reads (z : Edge (m+1) → ℝ) : weightedScore mask z = ∑ e ∈ internalEdges U, z e := by
    simp [weightedScore, mask, internalEdges, ite_mul, ← Finset.sum_filter]
  rw [← reads]
  apply weightedScore_le_on_convexHull mask _ member
  rintro _ ⟨b,rfl⟩
  rw [reads]
  exact perfectFlag_odd_set_le U odd b.property

theorem perfectMatching_odd_set_le_of_l1Expansion {m : ℕ} {ρ : ℝ}
    (U : Finset (Fin (m+1))) (odd : Odd U.card) {x : Edge (m+1) → ℝ}
    (member : x ∈ l1Expansion (PerfectMatchingPolytope m) ρ) :
    (∑ e ∈ internalEdges U, x e) ≤ ((U.card:ℝ)-1)/2+ρ :=
  coordinate_sum_le_of_l1Expansion (internalEdges U)
    (fun _ h => perfectMatching_odd_set_le U odd h) member

/-- Every relaxation with the specified shift of the odd-set inequalities
requires at least `L` inequalities in an extended formulation. -/
def PerfectMatchingOddRelaxationBound (m : ℕ) (ρ : ℝ) (L : ℕ) : Prop :=
  ∀ (r : ℕ) (P : Set (Edge (m+1) → ℝ)), LinearFormulation P r →
    PerfectMatchingPolytope m ⊆ P →
    (∀ U : Finset (Fin (m+1)), Odd U.card → ∀ x ∈ P,
      (∑ e ∈ internalEdges U, x e) ≤ ((U.card:ℝ)-1)/2+ρ) →
    L ≤ r

end PEqualNP.ResolutionCover.MatchingStarCNF
