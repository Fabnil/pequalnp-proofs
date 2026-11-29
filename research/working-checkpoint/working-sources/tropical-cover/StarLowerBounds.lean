import TropicalLowerBounds
import StarMatching

namespace PEqualNP.ResolutionCover.NewtonFlow

open PEqualNP.ProofComplexity
open PerfectCover (Triple perfectCNF)
open Polytope (LinearFormulation matchingPolytope)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open scoped BigOperators

variable {s : ℕ}

/-- Only triples incident with the designated bank and label get unit weight. -/
def starMask (B : Finset Triple) (i : Fin 3) (j : ℕ) : ↥B → Bool :=
  fun t => decide (t.val i = j)

/-- Two one-sided tests on binary weights. A star has reported value at most one,
and the indicator of a perfect matching has reported value at least its size. -/
def StarMatchingCertificate (B : Finset Triple) (C : Circuit ↥B s) : Prop :=
  (∀ i j, tropicalValue C (starMask B i j) C.output ≤ ((1 : ℕ) : WithBot ℕ)) ∧
  ∀ b, Satisfies b (perfectCNF B) →
    ((selected b).card : WithBot ℕ) ≤ tropicalValue C b C.output

private theorem score_le_tropicalValue {V : Type} [Fintype V] (C : Circuit V s)
    (g : Fin s) (mask : V → Bool) (p : V →₀ ℕ) (hp : p ∈ C.monomials g) :
    (score p mask : WithBot ℕ) ≤ tropicalValue C mask g := by
  have notBottom : tropicalValue C mask g ≠ ⊥ := by
    intro bottom
    have empty := (tropicalValue_eq_bot_iff_empty C mask g).mp bottom
    simp only [empty, Set.mem_empty_iff_false] at hp
  obtain ⟨m, value⟩ := WithBot.ne_bot_iff_exists.mp notBottom
  rw [← value]
  exact WithBot.coe_le_coe.mpr (((tropicalValue_eq_iff_maxFor C mask g m).mp value.symm).1 p hp)

private theorem score_star (B : Finset Triple) (b : ↥B → Bool) (i : Fin 3) (j : ℕ) :
    score (bitExponent b) (starMask B i j) =
      (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j)).card := by
  classical
  rw [score_bitExponent]
  congr 1
  ext t
  simp [starMask]

/-- The two tests force all exponents to be partial matchings. On a balanced
board, those of maximum allowed degree are exactly the perfect matchings. -/
theorem topDegree_of_star_certificate (B : Finset Triple) (C : Circuit ↥B s) (k : ℕ)
    (parts : ∀ i : Fin 3, (B.image (fun t => t i)).card = k)
    (certificate : StarMatchingCertificate B C) :
    (∀ p ∈ C.monomials C.output, totalDegree p ≤ k) ∧
      C.monomials C.output ∩ {p | totalDegree p = k} =
        {p | ∃ b, Satisfies b (perfectCNF B) ∧ bitExponent b = p} := by
  have scoreBound (p : ↥B →₀ ℕ) (hp : p ∈ C.monomials C.output) (i : Fin 3) (j : ℕ) :
      score p (starMask B i j) ≤ 1 :=
    WithBot.coe_le_coe.mp ((score_le_tropicalValue C C.output _ p hp).trans (certificate.1 i j))
  have binary (p : ↥B →₀ ℕ) (hp : p ∈ C.monomials C.output) :
      ∃ b : ↥B → Bool, bitExponent b = p := by
    apply bitExponent_of_le_one
    intro t
    have entry : p t ≤ score p (starMask B 0 (t.val 0)) := by
      unfold score
      calc
        p t = (if starMask B 0 (t.val 0) t then p t else 0) := by simp [starMask]
        _ ≤ _ := Finset.single_le_sum
          (f := fun u : ↥B => if starMask B 0 (t.val 0) u then p u else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    exact entry.trans (scoreBound p hp 0 (t.val 0))
  have stars (b : ↥B → Bool) (hp : bitExponent b ∈ C.monomials C.output) (i : Fin 3) (j : ℕ) :
      (Finset.univ.filter (fun t : ↥B => b t = true ∧ t.val i = j)).card ≤ 1 := by
    rw [← score_star B b i j]
    exact scoreBound _ hp i j
  have small (b : ↥B → Bool) (hp : bitExponent b ∈ C.monomials C.output) :
      (selected b).card ≤ k :=
    (card_selected_le_of_stars B b 0 (stars b hp 0)).trans_eq (parts 0)
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := binary p hp
    rw [totalDegree_bitExponent]
    exact small b hp
  · ext p
    constructor
    · rintro ⟨hp, degree⟩
      obtain ⟨b, rfl⟩ := binary p hp
      change totalDegree (bitExponent b) = k at degree
      rw [totalDegree_bitExponent] at degree
      exact ⟨b, matching_of_star_bounds B b k parts degree (stars b hp), rfl⟩
    · rintro ⟨b, valid, rfl⟩
      have degree := (card_selected_eq_of_perfect B b valid).trans (parts 0)
      refine ⟨?_, (totalDegree_bitExponent b).trans degree⟩
      have lower := certificate.2 b valid
      have notBottom : tropicalValue C b C.output ≠ ⊥ := by
        intro bottom
        rw [bottom] at lower
        exact WithBot.not_coe_le_bot _ lower
      obtain ⟨m, value⟩ := WithBot.ne_bot_iff_exists.mp notBottom
      rw [← value] at lower
      have lowerNat : (selected b).card ≤ m := WithBot.coe_le_coe.mp lower
      obtain ⟨p, hp, attained⟩ := ((tropicalValue_eq_iff_maxFor C b C.output m).mp value.symm).2
      obtain ⟨c, rfl⟩ := binary p hp
      have same := eq_of_card_le_score c b ((small c hp).trans_eq degree.symm)
        (lowerNat.trans_eq attained.symm)
      simpa only [same] using hp

/-- A local upper test and matching-specific lower tests suffice for the same
extended formulation, even if other binary inputs are unrestricted. -/
theorem star_matching_formulation (B : Finset Triple) (C : Circuit ↥B s) (k : ℕ)
    (parts : ∀ i : Fin 3, (B.image (fun t => t i)).card = k)
    (certificate : StarMatchingCertificate B C) :
    Nonempty (LinearFormulation (matchingPolytope B) (2*(additions C).card)) := by
  obtain ⟨bound, face⟩ := topDegree_of_star_certificate B C k parts certificate
  have targets : {p | ∃ b, Satisfies b (perfectCNF B) ∧ bitExponent b = p} =
      (↑(matchingPolynomial B).support : Set (↥B →₀ ℕ)) :=
    Set.ext fun p => (mem_matchingPolynomial_support B p).symm
  rw [targets] at face
  rw [← matchingPolynomial_newton B]
  exact topDegree_formulation C _ k bound face

/-- The same sparse, bounded-degree, high-girth boards already require many
maximum gates under the two one-sided tests. -/
theorem star_matching_tropical_max_bound (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : ℕ),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), StarMatchingCertificate B C →
        (3/2 : ℝ)^n ≤ 2*((additions C).card : ℝ)+1 := by
  obtain ⟨B, k, tap, lower, upper, girth, kpos, parts, degree, _, projection⟩ :=
    Polytope.correlation_polytope_projection n h nPos hTwo
  refine ⟨B, k, lower, upper, girth, kpos, parts, degree,
    matching_sat_of_projection B tap projection, ?_⟩
  intro s C certificate
  obtain ⟨E⟩ := star_matching_formulation B C k parts certificate
  have corr := E.project (Polytope.readCoordinates tap).toAffineMap projection
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using Polytope.correlation_inequality_bound_real corr

end PEqualNP.ResolutionCover.NewtonFlow
