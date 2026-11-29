import HighGirthWidth

namespace PEqualNP.ResolutionCover.HighGirth

open PEqualNP.ProofComplexity
open PEqualNP.Search.Helpers
open PEqualNP.Outside.L_meta_61145 (Switch NoShort switch_exists)
open PEqualNP.ResolutionCover.Expansion (Expands majority_of_expansion)
open PEqualNP.ResolutionCover.TseitinCover (formula lengths source_eq lengths_positive lengths_le occurrences_le)
open PEqualNP.SparseDegree (count)

variable {m n d h s : Nat}

/-- The large-girth switches preserve the width lower bound without a girth factor. -/
theorem expander_girth_width_floor (G : EdgeGraph m n) (charge : Fin m)
    (hm : 2 ≤ m) (degree : ∀ v, (G.incident v).card ≤ 3)
    (expand : Expands G d) (whole : G.BigComp ∅ charge)
    (hs : 0 < s) (S : Switch h s) (w : Nat)
    (π : List (Clause (CoverRow hs S (formula G charge))))
    (valid : IsRefutation (boardCNF (coverBoard hs S (formula G charge))
      (coverDemand s (formula G charge))) π)
    (cap : ∀ C ∈ π, C.card ≤ w) : m ≤ 6*d*(w+2) := by
  by_contra! narrow
  have resilient (R : Finset (Fin n)) (small : R.card ≤ (3*w+5)+1) :
      ∃ v, G.BigComp R v := by
    apply majority_of_expansion expand R
    calc
      2*d*R.card ≤ 2*d*((3*w+5)+1) := Nat.mul_le_mul_left _ small
      _ = 6*d*(w+2) := by ring
      _ < m := narrow
  obtain ⟨D⟩ := tseitin_duplicator G charge (3*w+5) hm resilient whole
  have strategy : DuplicatorStrategy (sourceCNF (formula G charge)) (3*w+5) :=
    (source_eq G charge).symm ▸ D
  let enc := localEncoding hs S (formula G charge) (lengths_positive G charge D) (lengths_le G charge degree)
  exact local_encoding_no_refutation enc strategy (by omega) π valid cap

/-- Uniform girth, width and length bounds for the same tripartite board. -/
theorem high_girth_resolution_family :
    ∃ γ : ℝ, 0 < γ ∧ ∀ h N : Nat, 2 ≤ h → 1920 ≤ N →
      ∃ (B : Finset (Fin 3 → Nat)) (demand : Fin 3 × Nat → Prop),
        B.card ≤ 15876*2^h*N ∧ NoShort h B ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ boardCNF B demand, C.card ≤ 3) ∧
        ¬ Satisfiable (boardCNF B demand) ∧
        (∀ w (π : List (Clause {t // t ∈ B})), IsRefutation (boardCNF B demand) π →
          (∀ C ∈ π, C.card ≤ w) → N ≤ 192*(w+2)) ∧
        ∀ π : List (Clause {t // t ∈ B}), IsRefutation (boardCNF B demand) π →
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
  have raw : count ∅ F ≤ 324*N := by
    have countBound : count ∅ F ≤ 6 * PEqualNP.SparseTriples.slots (6*N) (lengths G charge) :=
      PEqualNP.SparseTriples.board_card ∅ F
    have occ := occurrences_le G charge degree
    unfold PEqualNP.SparseTriples.slots at countBound
    omega
  have switchBound : 6*s+1 ≤ 49*2^h := by
    have positive : 0 < (2:Nat)^h := by positivity
    omega
  have boardBound : (coverBoard hs S F).card ≤ 15876*2^h*N := by
    calc
      (coverBoard hs S F).card = (6*s+1)*count ∅ F := coverBoard_card hs S F
      _ ≤ (6*s+1)*(324*N) := Nat.mul_le_mul_left _ raw
      _ ≤ (49*2^h)*(324*N) := Nat.mul_le_mul_right _ switchBound
      _ = 15876*2^h*N := by ring
  have axioms := cover_axiom_width (coverBoard hs S F) (coverDemand s F) (coverBoard_degree hs S F)
  have unsat : ¬ Satisfiable (boardCNF (coverBoard hs S F) (coverDemand s F)) := by
    intro sat
    have source := cover_satisfiable_source hs S F sat
    change Satisfiable (sourceCNF (formula G charge)) at source
    rw [source_eq] at source
    exact tseitin_unsat G charge source
  have widthFloor (w : Nat) (π : List (Clause (CoverRow hs S F)))
      (valid : IsRefutation (boardCNF (coverBoard hs S F) (coverDemand s F)) π)
      (cap : ∀ C ∈ π, C.card ≤ w) : 4*N ≤ 6*128*(w+2) :=
    expander_girth_width_floor G charge hm degree expand whole hs S w π valid cap
  refine ⟨coverBoard hs S F,coverDemand s F,boardBound,coverBoard_long hs S F,
    coverBoard_degree hs S F,axioms,unsat,?_,?_⟩
  · intro w π valid cap
    have floor := widthFloor w π valid cap
    omega
  · intro π valid
    have bound : Fintype.card (CoverRow hs S F) ≤ (3969*2^h)*(4*N) := by
      rw [Fintype.card_coe]
      calc
        _ ≤ 15876*2^h*N := boardBound
        _ = (3969*2^h)*(4*N) := by ring
    have positive : 0 < Fintype.card (CoverRow hs S F) := by
      by_contra! nonpos
      letI : IsEmpty (CoverRow hs S F) := Fintype.card_eq_zero_iff.mp (by omega)
      have zeroWidth : ∀ C ∈ π, C.card ≤ 0 := by
        intro C _
        rw [Finset.eq_empty_of_isEmpty C, Finset.card_empty]
      have impossible := widthFloor 0 π valid zeroWidth
      omega
    have size := sizeLower (CoverRow hs S F) (boardCNF (coverBoard hs S F) (coverDemand s F))
      π (4*N) 128 (3969*2^h) valid axioms (by decide) (by omega) positive bound widthFloor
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

end PEqualNP.ResolutionCover.HighGirth
