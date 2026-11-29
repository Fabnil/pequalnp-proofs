import Balance
import TrimSemantics
import PCCoverTransfer
import PCTrim
import HardSource

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity PEqualNP.ProofComplexity.Helpers
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand coverBoard_card coverBoard_degree
  coverBoard_long cover_axiom_width cover_satisfiable_source localEncoding)
open PEqualNP.SparseTriples (Formula budget slots occurrences)
open PEqualNP.SparseDegree (count)

private theorem indexed_source {n : Nat} (F : Finset (Clause (Fin n))) :
    sourceCNF (ClauseIndex.formula F) = (F : Set (Clause (Fin n))) := by
  ext C
  change (∃ h, Finset.univ.image (ClauseIndex.formula F h) = C) ↔ C ∈ F
  constructor
  · rintro ⟨h,rfl⟩
    simpa only [← ClauseIndex.row_eq_image] using ClauseIndex.row_mem F h
  · intro h
    obtain ⟨j,rfl⟩ := (ClauseIndex.mem_family_iff F C).mp h
    exact ⟨j,(ClauseIndex.row_eq_image F j).symm⟩

private theorem finite_pc_complete {V : Type} [Fintype V] {F : Set (Clause V)}
    (unsat : ¬ Satisfiable F) : PCRefutable (cnfSystem F) (Fintype.card V) := by
  classical
  have derive := PCLocal.derive_finite F (1 : MvPolynomial V (ZMod 2)) (by
    intro x _
    by_contra h
    apply unsat
    refine ⟨fun j => decide (x j = 1),?_⟩
    intro C hc
    by_contra no
    exact h ⟨C,hc,no⟩)
  change PCDerivable (cnfSystem F) (Fintype.card V) 1
  simpa only [MvPolynomial.totalDegree_one, zero_max] using derive

set_option maxHeartbeats 900000 in
/-- Polynomial-calculus degree lower bounds over F₂ for unsatisfiable perfect 3DM.
The instance is three-partite and balanced, has maximum vertex degree three,
and has no incidence cycle of length at most twice the girth parameter. -/
theorem balanced_perfect_cover_pc_family :
    ∃ K A : Nat, 0 < K ∧ 0 < A ∧ ∀ h N : Nat, 2 ≤ h → 12*K ≤ N →
      ∃ (B : Finset (Fin 3 → Nat)) (k : Nat),
        N/(3*K) < B.card ∧ B.card ≤ A*2^h*N ∧ NoShort h B ∧
        0 < k ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
        (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
        (∀ C ∈ perfectCNF B, C.card ≤ 3) ∧ ¬ Satisfiable (perfectCNF B) ∧
        ¬ PCRefutable (cnfSystem (perfectCNF B)) (N/(3*K)) := by
  classical
  obtain ⟨K,A,Kpos,Apos,hard⟩ := PC.hard_3cnf_family
  refine ⟨K,882*A,Kpos,by positivity,?_⟩
  intro h N two large
  obtain ⟨n,C,small,unsat,lower,sourceSize⟩ := hard N (by omega)
  let len := ClauseIndex.lengths C
  let F := ClauseIndex.formula C
  have hPositive (j : Fin C.card) : 0 < len j :=
    Finset.card_pos.mpr (small _ (ClauseIndex.row_mem C j)).1
  have hWidth (j : Fin C.card) : len j ≤ 3 :=
    (small _ (ClauseIndex.row_mem C j)).2
  obtain ⟨s,hs,upper,⟨switch⟩⟩ := switch_exists h two
  let B := coverBoard hs switch F
  let need := coverDemand s F
  let P := trimBoard B need
  have degreeB := coverBoard_degree hs switch F
  have axiomB := cover_axiom_width B need degreeB
  let E := localEncoding hs switch F hPositive hWidth
  have budget12 : 12 ≤ N/K := (Nat.le_div_iff_mul_le Kpos).mpr large
  have rawLower (D : Nat) (budget : 3*D ≤ N/K)
      (refutes : PCRefutable (cnfSystem (boardCNF B need)) D) : False := by
    have rewound := E.replay_pc_refutation axiomB refutes
    have sourceCap : max (3*D) (max (3*2) (3+3*3)) ≤ N/K := by omega
    have sourceRefutes := pcDerivable_mono rewound sourceCap subset_rfl
    change PCRefutable (cnfSystem (sourceCNF (ClauseIndex.formula C))) (N/K) at sourceRefutes
    rw [indexed_source] at sourceRefutes
    exact lower sourceRefutes
  have noSmall : ¬ PCRefutable (cnfSystem (boardCNF B need)) 3 :=
    rawLower 3 (by omega)
  have full : ∀ p, incident P p ↔ need p := trim_required_iff_of_pc B need axiomB noSmall
  have noPC : ¬ PCRefutable (cnfSystem (perfectCNF P)) (N/(3*K)) := by
    intro proof
    apply rawLower (max (N/(3*K)) 3) ?_ (lift_trim_pc_refutation B need axiomB _ proof)
    have scale : 3*(N/(3*K)) ≤ N/K := by
      apply (Nat.le_div_iff_mul_le Kpos).mpr
      calc
        (3*(N/(3*K)))*K = (N/(3*K))*(3*K) := by ring
        _ ≤ N := Nat.div_mul_le_self N (3*K)
    omega
  have unsatP : ¬ Satisfiable (perfectCNF P) := by
    intro sat
    apply unsat
    rw [← indexed_source C]
    exact cover_satisfiable_source hs switch F (trim_satisfiable_source B need full sat)
  have degreeP := degree_trim B need degreeB
  have minSize : N/(3*K) < P.card := by
    by_contra! tiny
    apply noPC
    exact pcDerivable_mono (finite_pc_complete unsatP) (by simpa using tiny) subset_rfl
  let k := budget n len + 3*s*count ∅ F
  have bank (i : Fin 3) : (P.image (fun t => t i)).card = k := by
    have same : P.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F hPositive i
  have kpos : 0 < k := by
    obtain ⟨t,ht⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt minSize)
    rw [← bank 0]
    exact Finset.card_pos.mpr ⟨t 0, Finset.mem_image_of_mem _ ht⟩
  have occ : occurrences len ≤ 3*C.card := by
    unfold occurrences
    calc
      _ ≤ ∑ _ : Fin C.card, 3 := Finset.sum_le_sum fun j _ => hWidth j
      _ = 3*C.card := by simp [Nat.mul_comm]
  have nRows : count ∅ F ≤ 18*(A*N) := by
    have raw : count ∅ F ≤ 6 * slots n len := PEqualNP.SparseTriples.board_card ∅ F
    unfold slots at raw
    omega
  have switchBound : 6*s+1 ≤ 49*2^h := by
    have positive : 0 < (2:Nat)^h := by positivity
    omega
  have size : P.card ≤ (882*A)*2^h*N := by
    calc
      P.card ≤ B.card := Finset.card_le_card (trim_subset B need)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs switch F
      _ ≤ (49*2^h)*(18*(A*N)) := Nat.mul_le_mul switchBound nRows
      _ = (882*A)*2^h*N := by ring
  exact ⟨P,k,minSize,size,noShort_trim (coverBoard_long hs switch F) need,kpos,bank,
    degreeP,cover_axiom_width P (incident P) degreeP,unsatP,noPC⟩

end PEqualNP.ResolutionCover.PerfectCover
