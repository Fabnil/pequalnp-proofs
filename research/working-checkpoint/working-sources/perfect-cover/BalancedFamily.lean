import Balance
import Transfer
import TrimSemantics

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity
open PEqualNP.Search.Helpers
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.ResolutionCover.Expansion (majority_of_expansion)
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand coverBoard_card coverBoard_degree
  coverBoard_long cover_axiom_width cover_satisfiable_source expander_girth_width_floor)
open PEqualNP.ResolutionCover.TseitinCover (formula lengths source_eq lengths_positive occurrences_le)
open PEqualNP.SparseDegree (count)

private theorem bank_count {v m : Nat} {len : Fin m → Nat} (P : Finset (Fin 3 → Nat))
    (s : Nat) (F : PEqualNP.SparseTriples.Formula v m len) (positive : ∀ j, 0 < len j)
    (full : ∀ p, incident P p ↔ coverDemand s F p) (i : Fin 3) :
    (P.image (fun t => t i)).card = PEqualNP.SparseTriples.budget v len + 3*s*count ∅ F := by
  have same : P.image (fun t => t i) = requiredLabels s F i := by
    apply Finset.ext
    intro j
    exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
  rw [same]
  exact card_requiredLabels s F positive i

set_option maxHeartbeats 900000 in
/-- Ordinary perfect three-dimensional matching on three equally large banks has the same
width bound, with uniform dependence of length on the incidence-girth cutoff. -/
theorem balanced_perfect_cover_family :
    ∃ γ : ℝ, 0 < γ ∧ ∀ h N : Nat, 2 ≤ h → 1920 ≤ N →
      ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
        B.card ≤ 15876*2^h*N ∧ NoShort h B ∧
        0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ perfectCNF B, C.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
        (∀ w (π : List (Clause {t // t ∈ B})), IsRefutation (perfectCNF B) π →
          (∀ C ∈ π, C.card ≤ w) → N ≤ 192*(w+2)) ∧
        ∀ π : List (Clause {t // t ∈ B}), IsRefutation (perfectCNF B) π →
          Real.exp (γ*(N:ℝ)/(2:ℝ)^h) ≤ (π.length:ℝ) := by
  obtain ⟨c,cpos,sizeLower⟩ := exp_size_of_linear_floor
  let base : ℝ := 144*3969*128^2*c^2
  refine ⟨4/base,by positivity,?_⟩
  intro h N two large
  obtain ⟨G,degree,expand⟩ := CubicFamily.exists_expands N (by omega)
  have hm : 2 ≤ 4*N := by omega
  obtain ⟨charge,whole⟩ := majority_of_expansion expand ∅ (by simpa using (show 0 < 4*N by omega))
  obtain ⟨s,hs,upper,⟨S⟩⟩ := switch_exists h two
  let F := formula G charge
  let B := coverBoard hs S F
  let need := coverDemand s F
  let P := trimBoard B need
  have axiomCap := cover_axiom_width B need (coverBoard_degree hs S F)
  have noSmall (π : List (Clause {t // t ∈ B})) (valid : IsRefutation (boardCNF B need) π)
      (cap : ∀ C ∈ π, C.card ≤ 3) : False := by
    have floor := expander_girth_width_floor G charge hm degree expand whole hs S 3 π valid cap
    omega
  have full : ∀ p, incident P p ↔ need p := trim_required_iff B need axiomCap noSmall
  have resilient (R : Finset (Fin (6*N))) (cap : R.card ≤ 0+1) :
      ∃ v, G.BigComp R v := majority_of_expansion expand R (by omega)
  obtain ⟨D⟩ := tseitin_duplicator G charge 0 hm resilient whole
  have positive := lengths_positive G charge D
  let k := PEqualNP.SparseTriples.budget (6*N) (lengths G charge) + 3*s*count ∅ F
  have kpos : 0 < k := by
    unfold k PEqualNP.SparseTriples.budget PEqualNP.SparseTriples.slots
    omega
  have balanced : ∀ i : Fin 3, (P.image (fun t => t i)).card = k :=
    bank_count P s F positive full
  have raw : count ∅ F ≤ 324*N := by
    have countBound : count ∅ F ≤ 6 * PEqualNP.SparseTriples.slots (6*N) (lengths G charge) :=
      PEqualNP.SparseTriples.board_card ∅ F
    have occ := occurrences_le G charge degree
    unfold PEqualNP.SparseTriples.slots at countBound
    omega
  have switchBound : 6*s+1 ≤ 49*2^h := by
    have positive : 0 < (2:Nat)^h := by positivity
    omega
  have boardBound : P.card ≤ 15876*2^h*N := by
    calc
      P.card ≤ B.card := Finset.card_le_card (trim_subset B need)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs S F
      _ ≤ (6*s+1)*(324*N) := Nat.mul_le_mul_left _ raw
      _ ≤ (49*2^h)*(324*N) := Nat.mul_le_mul_right _ switchBound
      _ = 15876*2^h*N := by ring
  have degreeBound := degree_trim B need (coverBoard_degree hs S F)
  have axioms := cover_axiom_width P (incident P) degreeBound
  have unsat : ¬ Satisfiable (perfectCNF P) := by
    intro sat
    have source := cover_satisfiable_source hs S F (trim_satisfiable_source B need full sat)
    change Satisfiable (sourceCNF (formula G charge)) at source
    rw [source_eq] at source
    exact tseitin_unsat G charge source
  have widthFloor (w : Nat) (π : List (Clause {t // t ∈ P}))
      (valid : IsRefutation (perfectCNF P) π) (cap : ∀ C ∈ π, C.card ≤ w) :
      4*N ≤ 6*128*(w+2) := by
    obtain ⟨ξ,validSource,widthSource⟩ := lift_trim_refutation B need axiomCap w π valid cap
    have floor := expander_girth_width_floor G charge hm degree expand whole hs S (max w 3)
      ξ validSource widthSource
    by_cases enough : 3 ≤ w
    · simpa only [max_eq_left enough] using floor
    · rw [max_eq_right (by omega : w ≤ 3)] at floor
      omega
  refine ⟨P,k,boardBound,noShort_trim (coverBoard_long hs S F) need,kpos,
    balanced,degreeBound,axioms,unsat,?_,?_⟩
  · intro w π valid cap
    have floor := widthFloor w π valid cap
    omega
  · intro π valid
    have bound : Fintype.card {t // t ∈ P} ≤ (3969*2^h)*(4*N) := by
      rw [Fintype.card_coe]
      calc
        _ ≤ 15876*2^h*N := boardBound
        _ = (3969*2^h)*(4*N) := by ring
    have nonempty : 0 < Fintype.card {t // t ∈ P} := by
      by_contra! nonpos
      letI : IsEmpty {t // t ∈ P} := Fintype.card_eq_zero_iff.mp (by omega)
      have zeroWidth : ∀ C ∈ π, C.card ≤ 0 := by
        intro C _
        rw [Finset.eq_empty_of_isEmpty C, Finset.card_empty]
      have impossible := widthFloor 0 π valid zeroWidth
      omega
    have size := sizeLower {t // t ∈ P} (perfectCNF P)
      π (4*N) 128 (3969*2^h) valid axioms (by decide) (by omega) nonempty bound widthFloor
    have exponent :
        ((4*N:Nat):ℝ) / (144 * ((3969*2^h:Nat):ℝ) * 128^2 * c^2) =
          (4/base)*(N:ℝ)/(2:ℝ)^h := by
      push_cast
      have denom : 144 * (3969 * (2:ℝ)^h) * 128^2 * c^2 = base * (2:ℝ)^h := by
        dsimp [base]
        ring
      rw [denom, ← div_div]
      ring
    norm_num only [Nat.cast_ofNat] at exponent size
    rwa [exponent] at size

end PEqualNP.ResolutionCover.PerfectCover
