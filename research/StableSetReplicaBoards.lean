import GenericSwitchReplicaBoard
import LargeGirthSwitch

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists_with_moore)
open PEqualNP.ProofComplexity (Clause Satisfiable)
open PEqualNP.SparseTriples (occurrences)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple perfectCNF)
open scoped BigOperators

variable {n d r : ℕ}

theorem stableSetCNF_lengths_two (G : SimpleGraph (Fin n))
    (j : Fin (stableSetCNF G).card) : ClauseIndex.lengths (stableSetCNF G) j = 2 := by
  let C := ClauseIndex.row (stableSetCNF G) j
  have member : C ∈ stableSetCNF G := ClauseIndex.row_mem (stableSetCNF G) j
  obtain ⟨⟨u,v⟩, edge, eq⟩ := Finset.mem_image.mp member
  have different : u ≠ v := G.ne_of_adj ((mem_orientedEdges G (u,v)).mp edge)
  change C.card = 2
  rw [← eq]
  simp [edgeClause, different]

theorem stableSetCNF_occurrences_le (G : SimpleGraph (Fin n))
    (degree : ∀ u, (G.neighborSet u).ncard ≤ d) :
    occurrences (ClauseIndex.lengths (stableSetCNF G)) ≤ 2*(n*d) := by
  classical
  have neighborBound (u : Fin n) : (G.neighborFinset u).card ≤ d := by
    change G.degree u ≤ d
    rw [← G.ncard_neighborSet u]
    exact degree u
  let fiber (u : Fin n) := (G.neighborFinset u).image (Prod.mk u)
  have fibers : orientedEdges G = Finset.univ.biUnion fiber := by
    ext ⟨u,v⟩
    simp [fiber]
  have clauses : (stableSetCNF G).card ≤ n*d := calc
    _ ≤ (orientedEdges G).card := Finset.card_image_le
    _ = (Finset.univ.biUnion fiber).card := congrArg Finset.card fibers
    _ ≤ ∑ u : Fin n, (fiber u).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin n, d := Finset.sum_le_sum fun u _ =>
      Finset.card_image_le.trans (neighborBound u)
    _ = n*d := by simp
  unfold occurrences
  calc
    _ = ∑ _ : Fin (stableSetCNF G).card, 2 := by
      apply Finset.sum_congr rfl
      intro j _
      exact stableSetCNF_lengths_two G j
    _ = 2*(stableSetCNF G).card := by simp [Nat.mul_comm]
    _ ≤ 2*(n*d) := Nat.mul_le_mul_left 2 clauses

/-- One switch per raw row supplies both logarithmic incidence girth and
replicated coordinate taps for a bounded-degree stable set polytope. -/
theorem stableSet_switch_replica_board (G : SimpleGraph (Fin n))
    (nPos : 0 < n) (rPos : 0 < r)
    (degree : ∀ u, (G.neighborSet u).ncard ≤ d)
    (sizeGirth : 8*(253*(1+2*d))*n ≤ 2^(2*r)) :
    ∃ (R : ℕ) (B : Finset Triple) (q : ℕ) (tap : Fin n × Fin R → ↥B),
      2^r ≤ R ∧ R ≤ 8*2^(2*r) ∧ n*R ≤ B.card ∧
      B.card ≤ (253*(1+2*d))*n*R ∧ r ≤ B.card.log2 ∧ B.card.log2 ≤ 4*r ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧
      3 ≤ q ∧ B.card = 2*q ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ averageRead tap '' matchingPolytope B = stableSetPolytope G := by
  let C := stableSetCNF G
  let F := ClauseIndex.formula C
  have wide (j : Fin C.card) : 2 ≤ ClauseIndex.lengths C j :=
    (stableSetCNF_lengths_two G j).ge
  have src : sourceCNF F = (↑C : Set (Clause (Fin n))) := sourceCNF_indexed C
  have sat : Satisfiable (sourceCNF F) := by
    rw [src]
    exact ⟨fun _ => false,(stableSetCNF_satisfies_iff G _).mpr (fun _ _ _ => Or.inl rfl)⟩
  obtain ⟨R, lowR, highR, ⟨S⟩⟩ := switch_exists_with_moore r rPos
  have Rpos : 0 < R := (by positivity : 0 < (2:ℕ)^r).trans_le lowR
  obtain ⟨B,q,tap,lower,rawUpper,connected,long,qThree,half,banks,degreeThree,possible,injective,
    projects⟩ := switch_replica_cnf_half_board F nPos wide Rpos S sat
  have cap := stableSetCNF_occurrences_le G degree
  have size : n+occurrences (ClauseIndex.lengths C) ≤ (1+2*d)*n := calc
    _ ≤ n+2*(n*d) := Nat.add_le_add_left cap n
    _ = _ := by ring
  have upper : B.card ≤ (253*(1+2*d))*n*R := calc
    _ ≤ 252*(n+occurrences (ClauseIndex.lengths C))*R+1 := rawUpper
    _ ≤ 252*((1+2*d)*n)*R+1 := Nat.add_le_add_right
      (Nat.mul_le_mul_right R (Nat.mul_le_mul_left 252 size)) 1
    _ ≤ 252*((1+2*d)*n)*R+(1+2*d)*n*R := Nat.add_le_add_left
      (Nat.succ_le_of_lt (by positivity : 0 < (1+2*d)*n*R)) _
    _ = _ := by ring
  have atLeastR : R ≤ B.card :=
    (by simpa only [one_mul] using Nat.mul_le_mul_right R (show 1≤n by omega) :
      R ≤ n*R).trans lower
  have boardPos : 0 < B.card := Rpos.trans_le atLeastR
  have logLower : r ≤ B.card.log2 := (Nat.le_log2 boardPos.ne').mpr (lowR.trans atLeastR)
  have rows : B.card ≤ 2^(4*r) := calc
    _ ≤ (253*(1+2*d))*n*R := upper
    _ ≤ (253*(1+2*d))*n*(8*2^(2*r)) := Nat.mul_le_mul_left _ highR
    _ = (8*(253*(1+2*d))*n)*2^(2*r) := by ring
    _ ≤ 2^(2*r)*2^(2*r) := Nat.mul_le_mul_right _ sizeGirth
    _ = _ := by rw [← pow_add,show 2*r+2*r = 4*r by omega]
  have logUpper : B.card.log2 ≤ 4*r := by
    have bound := (Nat.log2_lt boardPos.ne').2
      (rows.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
    omega
  have girth : NoShort (B.card.log2/2) B := by
    intro l cycle
    exact long l (by omega)
  rw [src, stableSetCNF_polytope G] at projects
  exact ⟨R,B,q,tap,lowR,highR,lower,upper,logLower,logUpper,connected,girth,qThree,half,
    banks,degreeThree,possible,injective,projects⟩

end PEqualNP.ResolutionCover.Polytope
