import Expansion
import TseitinCover
import WidthSize
import CubicFamily

namespace PEqualNP.ResolutionCover

open PEqualNP.ProofComplexity
open PEqualNP.Search.Helpers
open PEqualNP.ResolutionCover.Expansion
open PEqualNP.ResolutionCover.TseitinCover

variable {m n D : Nat}

/-- A small resolution width would cut a majority component in the source graph. -/
theorem expander_cover_width_floor (G : EdgeGraph m n) (charge : Fin m)
    (hm : 2 ≤ m) (degree : ∀ v, (G.incident v).card ≤ 3)
    (expand : Expands G D) (whole : G.BigComp ∅ charge)
    (w : Nat) (π : List (Clause (BoardRow (formula G charge))))
    (refutation : IsRefutation (degreeCNF (formula G charge)) π)
    (width : ∀ C ∈ π, C.card ≤ w) : m ≤ 6*D*(w+2) := by
  by_contra! narrow
  have resilient (S : Finset (Fin n)) (small : S.card ≤ 3*(w+1)+3) : ∃ v, G.BigComp S v := by
    apply majority_of_expansion expand S
    calc
      2*D*S.card ≤ 2*D*(3*(w+1)+3) := Nat.mul_le_mul_left _ small
      _ = 6*D*(w+2) := by ring
      _ < m := narrow
  exact (tseitin_3matching_width G charge w hm degree resilient whole).2.2.2.2 π refutation width

/-- The ordinary CNF of exact cover on a fixed tripartite board. -/
noncomputable def boardCNF (B : Finset (Fin 3 → Nat)) (demand : Fin 3 × Nat → Prop) :
    Set (Clause {t // t ∈ B}) :=
  coverCNF (fun p => Finset.univ.filter (fun t : {t // t ∈ B} => t.val p.1 = p.2)) demand

/-- A linear-size family of degree-three triple exact-cover formulas has exponential
ordinary resolution refutation length. -/
theorem exponential_3matching_family :
    ∃ γ : ℝ, 0 < γ ∧ ∀ N : Nat, 1920 ≤ N →
      ∃ (B : Finset (Fin 3 → Nat)) (demand : Fin 3 × Nat → Prop),
        B.card ≤ 2268*N ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ boardCNF B demand, C.card ≤ 3) ∧
        ¬ Satisfiable (boardCNF B demand) ∧
        (∀ w (π : List (Clause {t // t ∈ B})), IsRefutation (boardCNF B demand) π →
          (∀ C ∈ π, C.card ≤ w) → N ≤ 192*(w+2)) ∧
        ∀ π : List (Clause {t // t ∈ B}), IsRefutation (boardCNF B demand) π →
          Real.exp (γ*(N : ℝ)) ≤ (π.length : ℝ) := by
  obtain ⟨c,hc,short⟩ := exp_size_of_linear_floor
  let denominator : ℝ := 144*567*128^2*c^2
  refine ⟨4/denominator,by positivity,?_⟩
  intro N large
  obtain ⟨G,degree,expand⟩ := CubicFamily.exists_expands N (by omega)
  have hm : 2 ≤ 4*N := by omega
  obtain ⟨charge,whole⟩ := majority_of_expansion expand ∅ (by simpa using (show 0 < 4*N by omega))
  have residual (S : Finset (Fin (6*N))) (small : S.card ≤ 3*(0+1)+3) :
      ∃ v, G.BigComp S v := majority_of_expansion expand S (by omega)
  obtain ⟨card,deg,axioms,unsat,_⟩ := tseitin_3matching_width G charge 0 hm degree residual whole
  let F := formula G charge
  have width_floor (w : Nat) (π : List (Clause (BoardRow F)))
      (valid : IsRefutation (degreeCNF F) π) (cap : ∀ C ∈ π, C.card ≤ w) :
      4*N ≤ 6*128*(w+2) :=
    expander_cover_width_floor G charge hm degree expand whole w π valid cap
  have cardBoard : (degreeBoard F).card ≤ 2268*N := by
    change (degreeBoard F).card ≤ _ at card ⊢
    omega
  refine ⟨degreeBoard F,liftedDemand F,cardBoard,deg,axioms,unsat,?_,?_⟩
  · intro w π valid cap
    have width := width_floor w π valid cap
    omega
  · intro π valid
    have bound : Fintype.card (BoardRow F) ≤ 567*(4*N) := by
      rw [Fintype.card_coe]
      omega
    have positive : 0 < Fintype.card (BoardRow F) := by
      by_contra! nonpos
      letI : IsEmpty (BoardRow F) := Fintype.card_eq_zero_iff.mp (by omega)
      have width : ∀ C ∈ π, C.card ≤ 0 := by
        intro C _
        rw [Finset.eq_empty_of_isEmpty C, Finset.card_empty]
      have impossible := width_floor 0 π valid width
      omega
    have size := short (BoardRow F) (degreeCNF F) π (4*N) 128 567 valid axioms
      (by decide) (by omega) positive bound width_floor
    change Real.exp ((4/denominator)*(N : ℝ)) ≤ _
    have exponent : ((4*N : Nat) : ℝ) / denominator = (4/denominator)*(N : ℝ) := by
      push_cast
      ring
    change Real.exp (((4*N : Nat) : ℝ) / denominator) ≤ _ at size
    rwa [exponent] at size

end PEqualNP.ResolutionCover
