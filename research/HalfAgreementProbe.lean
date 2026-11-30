import CodeBoardGap

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (perfectCNF)
open Polytope (point weightedScore)
open scoped BigOperators

/-- Use both Boolean phases once at each bit and copy. -/
def halfProbeWord {c R : ℕ} (i : CodeMark c R) : Bool := i.2.2

theorem codeAgreement_halfProbe {c R : ℕ} (y : Fin c → Bool) :
    2*codeAgreement y (halfProbeWord (R:=R)) = Fintype.card (CodeMark c R) := by
  have phase (bit : Bool) : (∑ b : Bool, if bit=b then (1:ℕ) else 0) = 1 := by
    cases bit <;> simp
  have sum_form : codeAgreement y (halfProbeWord (R:=R)) =
      ∑ i : CodeMark c R, if y i.1 = halfProbeWord i then 1 else 0 :=
    (Finset.sum_boole (R:=ℕ) (fun i : CodeMark c R => y i.1 = halfProbeWord i) Finset.univ).symm
  have count : codeAgreement y (halfProbeWord (R:=R)) = c*R := by
    rw [sum_form]
    simp only [CodeMark, Fintype.sum_prod_type, halfProbeWord]
    calc
      _ = ∑ _ : Fin c, ∑ _ : Fin R, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro _ _
        exact phase (y x)
      _ = c*R := by simp
  simp only [count, CodeMark, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem SingletonCodeBoard.score_halfProbe {n h : ℕ} (E : SingletonCodeBoard n h)
    (flags : ↥E.board → Bool) (fit : Satisfies flags (perfectCNF E.board)) :
    weightedScore (codedProbe E.wires halfProbeWord) (point flags) =
      (E.q : ℝ) + (E.bonus : ℝ)/2 := by
  obtain ⟨y,score⟩ := E.score_of_cover flags fit
  have count : 2*(codeAgreement (E.enc y) (halfProbeWord (R:=E.R)) : ℝ) =
      (Fintype.card (CodeMark E.c E.R) : ℝ) := by
    exact_mod_cast codeAgreement_halfProbe (R:=E.R) (E.enc y)
  have half : (codeAgreement (E.enc y) (halfProbeWord (R:=E.R)) : ℝ) =
      (Fintype.card (CodeMark E.c E.R) : ℝ)/2 := by linarith only [count]
  rw [score halfProbeWord, half, E.bonus_eq, Nat.cast_mul]
  ring

end PEqualNP.ResolutionCover.RationalSimulation
