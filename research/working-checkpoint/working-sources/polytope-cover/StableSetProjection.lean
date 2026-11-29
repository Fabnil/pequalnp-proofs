import MatchingPolytopeProjection

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ResolutionCover.PerfectCover (Triple)
open PEqualNP.SparseTriples (occurrences)

variable {n : Nat}

/-- Ordered adjacent pairs allow an edge set on the same coordinate type as the graph. -/
noncomputable def orientedEdges (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun e => G.Adj e.1 e.2)

@[simp] theorem mem_orientedEdges (G : SimpleGraph (Fin n)) (e : Fin n × Fin n) :
    e ∈ orientedEdges G ↔ G.Adj e.1 e.2 := by
  classical
  simp [orientedEdges]

private theorem orientedEdges_card_le (G : SimpleGraph (Fin n)) (d : Nat)
    (degree : ∀ u, (G.neighborSet u).ncard ≤ d) : (orientedEdges G).card ≤ n*d := by
  classical
  have neighborBound (u : Fin n) : (G.neighborFinset u).card ≤ d := by
    change G.degree u ≤ d
    rw [← G.ncard_neighborSet u]
    exact degree u
  let fiber (u : Fin n) := (G.neighborFinset u).image (Prod.mk u)
  have fibers : orientedEdges G = Finset.univ.biUnion fiber := by
    ext ⟨u,v⟩
    simp [fiber]
  rw [fibers]
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ : Fin n, d := Finset.sum_le_sum (fun u _ =>
      Finset.card_image_le.trans (neighborBound u))
    _ = n*d := by simp

def edgeClause (e : Fin n × Fin n) : Clause (Fin n) := {(e.1,false),(e.2,false)}

noncomputable def stableSetCNF (G : SimpleGraph (Fin n)) : Finset (Clause (Fin n)) :=
  (orientedEdges G).image edgeClause

theorem stableSetCNF_small (G : SimpleGraph (Fin n)) (C : Clause (Fin n))
    (hC : C ∈ stableSetCNF G) : C.Nonempty ∧ C.card ≤ 2 := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hC
  refine ⟨⟨(e.1,false),by simp [edgeClause]⟩,?_⟩
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem stableSetCNF_satisfies_iff (G : SimpleGraph (Fin n)) (b : Fin n → Bool) :
    Satisfies b (↑(stableSetCNF G) : Set (Clause (Fin n))) ↔
      ∀ u v, G.Adj u v → b u = false ∨ b v = false := by
  constructor
  · intro sat u v adjacent
    have inCNF : edgeClause (u,v) ∈ stableSetCNF G :=
      Finset.mem_image_of_mem _ ((mem_orientedEdges G (u,v)).mpr adjacent)
    obtain ⟨l,mem,holds⟩ := sat _ inCNF
    simp only [edgeClause,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact Or.inl holds
    · exact Or.inr holds
  · intro independent C hC
    obtain ⟨⟨u,v⟩,inEdges,rfl⟩ := Finset.mem_image.mp hC
    cases independent u v ((mem_orientedEdges G (u,v)).mp inEdges) with
    | inl left => exact ⟨(u,false),by simp [edgeClause],left⟩
    | inr right => exact ⟨(v,false),by simp [edgeClause],right⟩

/-- The convex hull of indicator vectors of independent sets of a graph. -/
noncomputable def stableSetPolytope (G : SimpleGraph (Fin n)) : Set (Fin n → ℝ) :=
  convexHull ℝ (point '' {b | ∀ u v, G.Adj u v → b u = false ∨ b v = false})

theorem stableSetCNF_polytope (G : SimpleGraph (Fin n)) :
    satPolytope (↑(stableSetCNF G) : Set (Clause (Fin n))) = stableSetPolytope G := by
  have same : {b | Satisfies b (↑(stableSetCNF G) : Set (Clause (Fin n)))} =
      {b | ∀ u v, G.Adj u v → b u = false ∨ b v = false} :=
    Set.ext (fun b => stableSetCNF_satisfies_iff G b)
  simp [satPolytope,satPoints,stableSetPolytope,same]

set_option maxHeartbeats 750000 in
/-- A degree-d graph on n vertices has its stable set polytope as a coordinate projection
of a balanced perfect 3DM polytope with n to 294(1+2d)2^h n allowed triples. -/
theorem stableSet_matching_projection (G : SimpleGraph (Fin n)) (nPos : 0 < n)
    (d h : Nat) (hTwo : 2 ≤ h) (degree : ∀ u, (G.neighborSet u).ncard ≤ d) :
    ∃ (B : Finset Triple) (k : Nat) (tap : Fin n → ↥B),
      n ≤ B.card ∧ B.card ≤ 294*(1+2*d)*2^h*n ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Function.Injective tap ∧
      readCoordinates tap '' matchingPolytope B = stableSetPolytope G := by
  let C := stableSetCNF G
  let len := ClauseIndex.lengths C
  let F := ClauseIndex.formula C
  have nonempty (j : Fin C.card) : 0 < len j :=
    Finset.card_pos.mpr (stableSetCNF_small G _ (ClauseIndex.row_mem C j)).1
  have sat : Satisfiable (sourceCNF F) := by
    change Satisfiable (sourceCNF (ClauseIndex.formula C))
    rw [sourceCNF_indexed C]
    exact ⟨fun _ => false,(stableSetCNF_satisfies_iff G _).mpr (fun _ _ _ => Or.inl rfl)⟩
  obtain ⟨B,k,tap,lower,upper,girth,kpos,parts,deg,inj,reads⟩ :=
    cnf_polytope_projection F h hTwo nPos nonempty sat
  have clauses : C.card ≤ n*d := Finset.card_image_le.trans (orientedEdges_card_le G d degree)
  have occ : occurrences len ≤ 2*C.card := by
    unfold occurrences
    calc
      _ ≤ ∑ _ : Fin C.card, 2 := Finset.sum_le_sum fun j _ =>
        (stableSetCNF_small G _ (ClauseIndex.row_mem C j)).2
      _ = _ := by simp [Nat.mul_comm]
  have size : B.card ≤ 294*(1+2*d)*2^h*n := by
    calc
      _ ≤ 294*2^h*(n+occurrences len) := upper
      _ ≤ 294*2^h*(n+2*(n*d)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have correct : readCoordinates tap '' matchingPolytope B = stableSetPolytope G := by
    rw [reads,show sourceCNF F = (↑C : Set (Clause (Fin n))) from sourceCNF_indexed C]
    exact stableSetCNF_polytope G
  exact ⟨B,k,tap,lower,size,girth,kpos,parts,deg,inj,correct⟩

/-- A bound of the form exp(c n/log n) for a stable set polytope yields an explicit
inequality bound in the number of triples. The input lower bound is a hypothesis. -/
theorem stableSet_matching_extension_bound (G : SimpleGraph (Fin n)) (nTwo : 2 ≤ n)
    (d h : Nat) (hTwo : 2 ≤ h) (degree : ∀ u, (G.neighborSet u).ncard ≤ d)
    (c : ℝ) (cpos : 0 < c)
    (hard : ∀ r : Nat, LinearFormulation (stableSetPolytope G) r →
      Real.exp (c*(n : ℝ)/Real.log n) ≤ (r : ℝ)) :
    ∃ (B : Finset Triple) (k : Nat),
      n ≤ B.card ∧ B.card ≤ 294*(1+2*d)*2^h*n ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      ∀ r : Nat, LinearFormulation (matchingPolytope B) r →
        Real.exp (c*(B.card : ℝ)/(294*(1+2*(d : ℝ))*(2 : ℝ)^h*Real.log B.card)) ≤ (r : ℝ) := by
  obtain ⟨B,k,tap,lower,size,girth,kpos,parts,deg,_,reads⟩ :=
    stableSet_matching_projection G (by omega) d h hTwo degree
  refine ⟨B,k,lower,size,girth,kpos,parts,deg,?_⟩
  intro r E
  have lifted := inequality_bound_of_projection (readCoordinates tap).toAffineMap reads hard r E
  let A : ℝ := 294*(1+2*(d : ℝ))*(2 : ℝ)^h
  have apos : 0 < A := by dsimp [A]; positivity
  have more : (n : ℝ) ≤ B.card := by exact_mod_cast lower
  have nOne : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have sourceLog : 0 < Real.log (n : ℝ) := Real.log_pos nOne
  have targetLog : 0 < Real.log (B.card : ℝ) := Real.log_pos (nOne.trans_le more)
  have logMono : Real.log (n : ℝ) ≤ Real.log (B.card : ℝ) :=
    Real.log_le_log (zero_lt_one.trans nOne) more
  have cap : (B.card : ℝ) ≤ A*(n : ℝ) := by
    dsimp [A]
    exact_mod_cast size
  have ratio :
      c*(B.card : ℝ)/(A*Real.log B.card) ≤ c*(n : ℝ)/Real.log n := by
    apply (div_le_div_iff₀ (mul_pos apos targetLog) sourceLog).mpr
    calc
      (c*(B.card : ℝ))*Real.log n ≤ (c*(A*(n : ℝ)))*Real.log n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap cpos.le) sourceLog.le
      _ ≤ (c*(A*(n : ℝ)))*Real.log B.card := mul_le_mul_of_nonneg_left logMono (by positivity)
      _ = (c*(n : ℝ))*(A*Real.log B.card) := by ring
  exact (Real.exp_le_exp.mpr ratio).trans lifted

end PEqualNP.ResolutionCover.Polytope
