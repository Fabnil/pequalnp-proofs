import PerfectCoverSoS

namespace PEqualNP.ResolutionCover.PerfectCover

open MvPolynomial PEqualNP.ProofComplexity PEqualNP.ProofComplexity.Helpers
open PEqualNP.Search (SoSRefutable)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand coverBoard_card coverBoard_degree
  coverBoard_long cover_axiom_width cover_satisfiable_source localEncoding)
open PEqualNP.SparseTriples (budget slots occurrences)
open PEqualNP.SparseDegree (count)

private theorem indexed_source {n : Nat} (C : Finset (Clause (Fin n))) :
    sourceCNF (ClauseIndex.formula C) = (↑C : Set (Clause (Fin n))) := by
  ext A
  change (∃ j, Finset.univ.image (ClauseIndex.formula C j) = A) ↔ A ∈ C
  simp only [← ClauseIndex.row_eq_image, ← ClauseIndex.mem_family_iff]

private theorem sos_degree_mono {V : Type} {P : Set (MvPolynomial V ℝ)} {D E : Nat}
    (h : SoSRefutable P D) (le : D ≤ E) : SoSRefutable P E := by
  obtain ⟨g,hg,s,hs,identity⟩ := h
  refine ⟨g,SoS.eqSpan_mono Set.Subset.rfl (Nat.mul_le_mul_left _ le) hg,s,?_,identity⟩
  apply AddSubmonoid.closure_mono _ hs
  rintro x ⟨r,hr,rfl⟩
  exact ⟨r,hr.trans le,rfl⟩

private theorem complete_sos_cnf {V : Type} [Fintype V] {F : Set (Clause V)} {D : Nat}
    (unsat : ¬ Satisfiable F) (enough : Fintype.card V ≤ 2*D) :
    SoSRefutable (SoS.signCNF F) D := by
  classical
  have cert := SoS.finite_entailment F (1 : MvPolynomial V ℝ) (by
    intro b _
    by_contra h
    apply unsat
    refine ⟨b,?_⟩
    intro C hC
    by_contra hfalse
    exact h ⟨C,hC,hfalse⟩)
  have budget : max (1 : MvPolynomial V ℝ).totalDegree (Fintype.card V) ≤ 2*D := by
    simpa only [totalDegree_one, zero_max] using enough
  have contradiction := SoS.eqSpan_mono Set.Subset.rfl budget cert
  exact ⟨-1,(SoS.eqSpan _ _).neg_mem contradiction,0,AddSubmonoid.zero_mem _,by simp⟩

set_option maxHeartbeats 1000000 in
/-- One balanced high-girth perfect 3DM instance inherits both lower bounds from the same
nonempty width-three CNF. PC uses degree and SoS uses half-degree in the named budgets. -/
theorem cover_of_pc_and_sos_hard_cnf {n : Nat} (C : Finset (Clause (Fin n)))
    (small : ∀ A ∈ C, A.Nonempty ∧ A.card ≤ 3) (unsat : ¬ Satisfiable (↑C : Set (Clause (Fin n))))
    (h Dpc DSoS : Nat) (two : 2 ≤ h)
    (pcHard : ¬ PCRefutable (cnfSystem (↑C : Set (Clause (Fin n)))) (max (3*Dpc) 12))
    (sosHard : ¬ SoSRefutable (SoS.signCNF (↑C : Set (Clause (Fin n)))) (3*DSoS+8)) :
    ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
      2*DSoS < B.card ∧ B.card ≤ 882*2^h*(n+C.card) ∧ NoShort h B ∧
      0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      (∀ A ∈ perfectCNF B, A.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
      (¬ ∃ x : ↥B → ℝ, ∀ p ∈ matchingSystem B, eval x p = 0) ∧
      ¬ PCRefutable (cnfSystem (perfectCNF B)) Dpc ∧
      ¬ SoSRefutable (SoS.signCNF (perfectCNF B)) DSoS ∧
      ¬ SoSRefutable (matchingSystem B) DSoS := by
  classical
  let len := ClauseIndex.lengths C
  let F := ClauseIndex.formula C
  have positive (j : Fin C.card) : 0 < len j :=
    Finset.card_pos.mpr (small _ (ClauseIndex.row_mem C j)).1
  have widthF (j : Fin C.card) : len j ≤ 3 :=
    (small _ (ClauseIndex.row_mem C j)).2
  obtain ⟨s,hs,upper,⟨switch⟩⟩ := switch_exists h two
  let board := coverBoard hs switch F
  let need := coverDemand s F
  let P := trimBoard board need
  have degreeB := coverBoard_degree hs switch F
  have axiomB := cover_axiom_width board need degreeB
  let enc := localEncoding hs switch F positive widthF
  have rawPC (D : Nat) (cap : max (3*D) 12 ≤ max (3*Dpc) 12) :
      ¬ PCRefutable (cnfSystem (boardCNF board need)) D := by
    intro proof
    have src := enc.replay_pc_refutation axiomB proof
    change PCRefutable (cnfSystem (sourceCNF (ClauseIndex.formula C))) (max (3*D) 12) at src
    rw [indexed_source] at src
    exact pcHard (pcDerivable_mono src cap subset_rfl)
  have rawSoS (D : Nat) (cap : D ≤ DSoS+2) :
      ¬ SoSRefutable (SoS.signCNF (boardCNF board need)) D := by
    intro proof
    have src := enc.replay_sos_refutation proof
    change SoSRefutable (SoS.signCNF (sourceCNF (ClauseIndex.formula C))) (3*D+2) at src
    rw [indexed_source] at src
    exact sosHard (sos_degree_mono src (by omega))
  have full : ∀ p, incident P p ↔ need p :=
    trim_required_iff_of_pc board need axiomB (rawPC 3 (by omega))
  have unsatP : ¬ Satisfiable (perfectCNF P) := by
    intro sat
    have src := cover_satisfiable_source hs switch F (trim_satisfiable_source board need full sat)
    change Satisfiable (sourceCNF (ClauseIndex.formula C)) at src
    rw [indexed_source] at src
    exact unsat src
  have degreeP := degree_trim board need degreeB
  have noPC : ¬ PCRefutable (cnfSystem (perfectCNF P)) Dpc := by
    intro proof
    exact rawPC (max Dpc 3) (by omega) (lift_trim_pc_refutation board need axiomB Dpc proof)
  have noSoSCNF : ¬ SoSRefutable (SoS.signCNF (perfectCNF P)) DSoS := by
    intro proof
    exact rawSoS (DSoS+1) (by omega) (lift_trim_sos_refutation board need axiomB DSoS proof)
  have noSoS : ¬ SoSRefutable (matchingSystem P) DSoS := by
    intro proof
    have fromCNF := lift_matching_sos_refutation P DSoS degreeP proof
    exact rawSoS (DSoS+2) le_rfl (lift_trim_sos_refutation board need axiomB (DSoS+1) fromCNF)
  have infeasible : ¬ ∃ x : ↥P → ℝ, ∀ p ∈ matchingSystem P, eval x p = 0 :=
    fun common => unsatP ((matchingSystem_common_zero_iff P).mp common)
  have minSize : 2*DSoS < P.card := by
    by_contra! tiny
    exact noSoSCNF (complete_sos_cnf unsatP (by simpa only [Fintype.card_coe] using tiny))
  let k := budget n len + 3*s*count ∅ F
  have balanced (i : Fin 3) : (P.image (fun t => t i)).card = k := by
    have same : P.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F positive i
  have kpos : 0 < k := by
    obtain ⟨t,ht⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt minSize)
    rw [← balanced 0]
    exact Finset.card_pos.mpr ⟨t 0,Finset.mem_image_of_mem _ ht⟩
  have occ : occurrences len ≤ 3*C.card := by
    unfold occurrences
    calc
      _ ≤ ∑ _ : Fin C.card, 3 := Finset.sum_le_sum fun j _ => widthF j
      _ = 3*C.card := by simp [Nat.mul_comm]
  have raw : count ∅ F ≤ 18*(n+C.card) := by
    have countBound : count ∅ F ≤ 6 * slots n len := PEqualNP.SparseTriples.board_card ∅ F
    unfold slots at countBound
    omega
  have switchBound : 6*s+1 ≤ 49*2^h := by
    have positive : 0 < (2:Nat)^h := by positivity
    omega
  have size : P.card ≤ 882*2^h*(n+C.card) := by
    calc
      P.card ≤ board.card := Finset.card_le_card (trim_subset board need)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs switch F
      _ ≤ (49*2^h)*(18*(n+C.card)) := Nat.mul_le_mul switchBound raw
      _ = _ := by ring
  exact ⟨P,k,minSize,size,noShort_trim (coverBoard_long hs switch F) need,kpos,
    balanced,degreeP,cover_axiom_width P (incident P) degreeP,unsatP,infeasible,noPC,noSoSCNF,noSoS⟩

end PEqualNP.ResolutionCover.PerfectCover
