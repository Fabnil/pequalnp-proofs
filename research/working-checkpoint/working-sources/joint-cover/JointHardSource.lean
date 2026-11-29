import SelectorEncoding
import ReindexCNF

namespace PEqualNP.ResolutionCover.SelectorCNF

open MvPolynomial PEqualNP.ProofComplexity PEqualNP.ProofComplexity.Helpers
open PEqualNP.Search (SoSRefutable)
open PEqualNP.Search.Helpers (tseitin)

private theorem clauses_nonempty_of_no_sos {V : Type} (G : Finset (Clause V))
    (lower : ¬ SoSRefutable (SoS.signCNF (↑G : Set (Clause V))) 0) :
    ∀ C ∈ G, C.Nonempty := by
  intro C hC
  by_contra empty
  have isEmpty := Finset.not_nonempty_iff_eq_empty.mp empty
  subst C
  let P := SoS.signCNF (↑G : Set (Clause V))
  have oneAx : (1 : MvPolynomial V ℝ) ∈ P :=
    Or.inr ⟨∅,hC,by simp [SoS.clausePoly]⟩
  have one := SoS.axiom_mem_eqSpan (D := 0) oneAx (by simp)
  exact lower ⟨-1,(SoS.eqSpan P 0).neg_mem one,0,AddSubmonoid.zero_mem _,by simp⟩

set_option maxHeartbeats 900000 in
/-- Linear-size 3-CNFs that are simultaneously hard over F₂ and over ℝ.
The two branches can have unrelated source variables and proof systems. -/
theorem joint_hard_3cnf_family :
    ∃ K A : Nat, 0 < K ∧ 0 < A ∧ ∀ N : Nat, 32*K ≤ N →
      ∃ (n : Nat) (C : Finset (Clause (Fin n))),
        (∀ L ∈ C, L.Nonempty ∧ L.card ≤ 3) ∧ ¬ Satisfiable (↑C : Set (Clause (Fin n))) ∧
        ¬ PCRefutable (cnfSystem (↑C : Set (Clause (Fin n)))) (max (3*(N/K)) 12) ∧
        ¬ SoSRefutable (SoS.signCNF (↑C : Set (Clause (Fin n)))) (3*(N/K)+8) ∧
        n+C.card ≤ A*N := by
  classical
  obtain ⟨Kp,Ap,Kppos,Appos,pcFamily⟩ := PC.hard_3cnf_family
  let K := 3*Kp+1536
  have Kpos : 0 < K := by dsimp [K]; omega
  refine ⟨K,3*Ap+55,Kpos,by omega,?_⟩
  intro N large
  have largePC : 2*Kp ≤ N := by dsimp [K] at large; omega
  have n0 : 0 < N := by omega
  obtain ⟨n,F,smallF,unsatF,pcHard,fsize⟩ := pcFamily N largePC
  obtain ⟨graph,charge,degree,widthG,unsatG,sosHard⟩ := SoS.cubic_tseitin_signCNF_family N n0
  let G := tseitin graph charge
  have ng : ∀ C ∈ G, C.Nonempty :=
    clauses_nonempty_of_no_sos G (sosHard 0 (by dsimp [K] at large; omega))
  let nf : ∀ C ∈ F, C.Nonempty := fun C hC => (smallF C hC).1
  have widthF : ∀ C ∈ F, C.card ≤ 3 := fun C hC => (smallF C hC).2
  let H := joint F G nf ng
  let n' := Fintype.card (Var F G)
  let e := Fintype.equivFin (Var F G)
  have smallH : ∀ C ∈ H, C.Nonempty ∧ C.card ≤ 3 := joint_small F G nf ng widthF widthG
  have unsatH : ¬ Satisfiable (↑H : Set (Clause (Var F G))) := by
    intro sat
    exact (joint_sat_iff F G nf ng).mp sat |>.elim unsatF unsatG
  let D := N/K
  have d32 : 32 ≤ D := (Nat.le_div_iff_mul_le Kpos).mpr large
  have divBound : D*K ≤ N := Nat.div_mul_le_self N K
  have pcBound : 3*D ≤ N/Kp := by
    apply (Nat.le_div_iff_mul_le Kppos).mpr
    calc
      (3*D)*Kp = D*(3*Kp) := by ring
      _ ≤ D*K := Nat.mul_le_mul_left _ (by dsimp [K]; omega)
      _ ≤ N := divBound
  have sosBound : 256*(3*D+12) < N := by
    have scale : D*1536 ≤ N := (Nat.mul_le_mul_left D (by dsimp [K]; omega)).trans divBound
    dsimp [K] at large
    omega
  have varCount : n' = 1+n+6*N+F.card+G.card := by
    dsimp only [n',Var]
    simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    omega
  have rightSize : G.card ≤ 16*N := by
    dsimp [G]
    have cap := TseitinCover.clauses_le graph charge degree
    omega
  have size : n'+(ReindexCNF.reindex e H).card ≤ (3*Ap+55)*N := by
    rw [ReindexCNF.card,varCount]
    have clauses : H.card ≤ 2*(F.card+G.card) := joint_card F G nf ng
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  refine ⟨n',ReindexCNF.reindex e H,?_,?_,?_,?_,size⟩
  · intro C hc
    obtain ⟨L,hL,rfl⟩ := ReindexCNF.mem_reindex.mp hc
    exact ⟨(ReindexCNF.clause_nonempty e L).mpr (smallH L hL).1,
      (ReindexCNF.clause_card e L).le.trans (smallH L hL).2⟩
  · exact fun sat => unsatH ((ReindexCNF.sat_iff e H).mp sat)
  · intro proof
    have jointProof := ReindexCNF.pc_back e H _ proof
    have leftProof := selector_pc_left (F := F) (G := G) (nonemptyF := nf) (nonemptyG := ng)
      widthF (fun A hA => (smallH A hA).2) jointProof
    change PCRefutable (cnfSystem (↑F : Set (Clause (Fin n)))) (max (max (3*D) 12) 6) at leftProof
    exact pcHard (pcDerivable_mono leftProof (by omega) subset_rfl)
  · intro proof
    have jointProof := ReindexCNF.sos_back e H _ proof
    have rightProof := selector_sos_right (F := F) (G := G) (nonemptyF := nf) (nonemptyG := ng)
      widthG jointProof
    change SoSRefutable (SoS.signCNF (↑G : Set (Clause (Fin (6*N))))) (3*D+10) at rightProof
    exact sosHard (3*D+10) (by omega) rightProof

end PEqualNP.ResolutionCover.SelectorCNF
