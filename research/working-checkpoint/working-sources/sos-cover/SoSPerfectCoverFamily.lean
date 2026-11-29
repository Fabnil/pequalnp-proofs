import SoSCoverTransfer
import SoSTseitin
import SoSTrim
import SoSMatching

namespace PEqualNP.ResolutionCover.PerfectCover

open MvPolynomial PEqualNP.ProofComplexity
open PEqualNP.Search (SoSRefutable)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand coverBoard_card coverBoard_degree
  coverBoard_long cover_axiom_width cover_satisfiable_source localEncoding)
open PEqualNP.ResolutionCover.TseitinCover (formula lengths source_eq lengths_le occurrences_le)
open PEqualNP.SparseTriples (budget slots)
open PEqualNP.SparseDegree (count)

private theorem sos_of_one {V : Type} {P : Set (MvPolynomial V ℝ)} {D : Nat}
    (h : (1 : MvPolynomial V ℝ) ∈ SoS.eqSpan P (2*D)) : SoSRefutable P D :=
  ⟨-1,(SoS.eqSpan P (2*D)).neg_mem h,0,AddSubmonoid.zero_mem _,by simp⟩

private theorem sos_complete {V : Type} [Fintype V] {F : Set (Clause V)} {D : Nat}
    (unsat : ¬ Satisfiable F) (degree : Fintype.card V ≤ 2*D) :
    SoSRefutable (SoS.signCNF F) D := by
  classical
  apply sos_of_one
  have cert := SoS.finite_entailment F (1 : MvPolynomial V ℝ) (by
    intro b _
    by_contra hn
    apply unsat
    refine ⟨b,?_⟩
    intro C hC
    by_contra hf
    exact hn ⟨C,hC,hf⟩)
  apply SoS.eqSpan_mono Set.Subset.rfl _ cert
  simpa only [totalDegree_one, zero_max] using degree

set_option maxHeartbeats 1000000 in
/-- Uniform sum-of-squares lower bounds for balanced perfect 3DM at degree at most three
and with prescribed incidence-girth cutoff. The natural equations set the selected row
count at each vertex to one. `SoSRefutable` uses half of the total degree. -/
theorem balanced_perfect_cover_sos_family (h N : Nat) (two : 2 ≤ h) (large : 6144 ≤ N) :
    ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
      2*(N/1536) < B.card ∧ B.card ≤ 15876*2^h*N ∧ NoShort h B ∧
      0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      (∀ C ∈ perfectCNF B, C.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
      (¬ ∃ x : ↥B → ℝ, ∀ p ∈ matchingSystem B, eval x p = 0) ∧
      ¬ SoSRefutable (SoS.signCNF (perfectCNF B)) (N/1536) ∧
      ¬ SoSRefutable (matchingSystem B) (N/1536) := by
  classical
  obtain ⟨G,charge,degree,_,unsat,sourceLower⟩ := SoS.cubic_tseitin_signCNF_family N (by omega)
  let F := formula G charge
  have positive : ∀ j, 0 < lengths G charge j := by
    intro j
    apply Finset.card_pos.mpr
    have hC := ClauseIndex.row_mem (PEqualNP.Search.Helpers.tseitin G charge) j
    by_contra no
    have empty := Finset.not_nonempty_iff_eq_empty.mp no
    have emptyAx : ∅ ∈ PEqualNP.Search.Helpers.tseitin G charge := empty ▸ hC
    apply sourceLower 0 (by omega)
    apply sos_of_one
    apply SoS.axiom_mem_eqSpan (Or.inr ⟨∅,emptyAx,by simp [SoS.clausePoly]⟩)
    simp
  obtain ⟨s,hs,upper,⟨switch⟩⟩ := switch_exists h two
  let B := coverBoard hs switch F
  let need := coverDemand s F
  let P := trimBoard B need
  have degreeB := coverBoard_degree hs switch F
  have axiomB := cover_axiom_width B need degreeB
  let enc := localEncoding hs switch F positive (lengths_le G charge degree)
  have rawNo (D : Nat) (small : 256*(3*D+4) < N) :
      ¬ SoSRefutable (SoS.signCNF (boardCNF B need)) D := by
    intro refutation
    have src := enc.replay_sos_refutation refutation
    change SoSRefutable (SoS.signCNF (sourceCNF (formula G charge))) (3*D+2) at src
    rw [source_eq] at src
    exact sourceLower (3*D+2) (by omega) src
  have full : ∀ p, incident P p ↔ need p :=
    trim_required_iff_of_sos B need axiomB (rawNo 2 (by omega))
  have unsatP : ¬ Satisfiable (perfectCNF P) := by
    intro sat
    have src := cover_satisfiable_source hs switch F (trim_satisfiable_source B need full sat)
    change Satisfiable (sourceCNF (formula G charge)) at src
    rw [source_eq] at src
    exact unsat src
  have degreeP := degree_trim B need degreeB
  have noCNF (D : Nat) (small : 256*(3*(D+1)+4) < N) :
      ¬ SoSRefutable (SoS.signCNF (perfectCNF P)) D := by
    intro proof
    exact rawNo (D+1) small (lift_trim_sos_refutation B need axiomB D proof)
  let D := N/1536
  have divBound : D*1536 ≤ N := Nat.div_mul_le_self _ _
  have permissible : 256*(3*(D+2)+4) < N := by omega
  have noCNF' : ¬ SoSRefutable (SoS.signCNF (perfectCNF P)) D := noCNF D (by omega)
  have noMatch : ¬ SoSRefutable (matchingSystem P) D := by
    intro proof
    exact noCNF (D+1) (by omega) (lift_matching_sos_refutation P D degreeP proof)
  have noZero : ¬ ∃ x : ↥P → ℝ, ∀ p ∈ matchingSystem P, eval x p = 0 :=
    fun zero => unsatP ((matchingSystem_common_zero_iff P).mp zero)
  have minSize : 2*D < P.card := by
    by_contra! tiny
    exact noCNF' (sos_complete unsatP (by simpa only [Fintype.card_coe] using tiny))
  let k := budget (6*N) (lengths G charge) + 3*s*count ∅ F
  have kpos : 0 < k := by
    unfold k budget slots
    omega
  have balanced (i : Fin 3) : (P.image (fun t => t i)).card = k := by
    have same : P.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F positive i
  have raw : count ∅ F ≤ 324*N := by
    have countBound : count ∅ F ≤ 6 * slots (6*N) (lengths G charge) :=
      PEqualNP.SparseTriples.board_card ∅ F
    have occ := occurrences_le G charge degree
    unfold slots at countBound
    omega
  have switchBound : 6*s+1 ≤ 49*2^h := by
    have positive : 0 < (2:Nat)^h := by positivity
    omega
  have boardBound : P.card ≤ 15876*2^h*N := by
    calc
      P.card ≤ B.card := Finset.card_le_card (trim_subset B need)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs switch F
      _ ≤ (49*2^h)*(324*N) := Nat.mul_le_mul switchBound raw
      _ = _ := by ring
  exact ⟨P,k,minSize,boardBound,noShort_trim (coverBoard_long hs switch F) need,kpos,
    balanced,degreeP,cover_axiom_width P (incident P) degreeP,unsatP,noZero,noCNF',noMatch⟩

/-- A growing-girth family with a half-degree threshold polynomial in the number of rows.
For fixed positive q, the cutoff h is logarithmic in that count. -/
theorem balanced_perfect_cover_growing_girth_sos (q h : Nat) (two : 2 ≤ h) :
    ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
      8*(2^h)^q < B.card ∧ B.card ≤ 97542144*(2^h)^(q+1) ∧ NoShort h B ∧
      0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      (¬ ∃ x : ↥B → ℝ, ∀ p ∈ matchingSystem B, eval x p = 0) ∧
      ¬ SoSRefutable (matchingSystem B) (4*(2^h)^q) := by
  let p : Nat := (2^h)^q
  have positive : 0 < p := by dsimp [p]; positivity
  have large : 6144 ≤ 6144*p := by omega
  obtain ⟨B,k,lower,upper,girth,kpos,parts,degree,_,_,noZero,_,noMatch⟩ :=
    balanced_perfect_cover_sos_family h (6144*p) two large
  have hf : 6144*p/1536 = 4*p := by
    rw [show 6144*p = (4*p)*1536 by ring, Nat.mul_div_cancel _ (by decide)]
  rw [hf] at lower noMatch
  refine ⟨B,k,by omega,?_,girth,kpos,parts,degree,noZero,noMatch⟩
  calc
    B.card ≤ 15876*2^h*(6144*p) := upper
    _ = 97542144*(2^h)^(q+1) := by simp [p, pow_succ]; ring

end PEqualNP.ResolutionCover.PerfectCover
