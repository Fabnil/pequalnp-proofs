import SwitchReplicaTaps
import HalfCorrelationBoards
import AverageMatchingCoordinates

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.Outside.L_meta_61145 (Switch NoShort)
open PEqualNP.SparseTriples (Formula budget slots occurrences)
open PEqualNP.SparseDegree (count)
open HighGirth (coverBoard coverDemand coverBoard_card coverBoard_degree coverBoard_long)
open PerfectCover (Triple trimBoard trim_subset noShort_trim degree_trim incident perfectCNF tap
  trim_full_of_source_sat perfect_reads_source_of_sat source_lifts_perfect requiredLabels
  mem_requiredLabels card_requiredLabels boardEmbedding switchReplicaTap switchReplicaTap_injective
  switchReplicaTap_eq)
open ConnectedGap
open scoped BigOperators

/-- The switches replicate each variable of any satisfiable CNF with clauses
of length at least two. Connected half-layer padding preserves all of the reads. -/
theorem switch_replica_cnf_read_board_with_extension {v m h s : ℕ} {len : Fin m → ℕ} (F : Formula v m len)
    (vPos : 0 < v) (wide : ∀ j, 2 ≤ len j) (sPos : 0 < s) (S : Switch h s)
    (sat : Satisfiable (sourceCNF F)) :
    ∃ (B : Finset Triple) (q : ℕ)
      (_ : FixedCoverExtension (trimBoard (coverBoard sPos S F) (coverDemand s F)) B)
      (read : Fin v × Fin s → ↥B),
      v*s ≤ B.card ∧ B.card ≤ 252*(v+occurrences len)*s+1 ∧ BoardConnected B ∧ NoShort h B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective read ∧
      readCoordinates read '' matchingPolytope B =
        convexHull ℝ (Set.range (fun a : {a : Fin v → Bool // Satisfies a (sourceCNF F)} =>
          fun p : Fin v × Fin s => point a.1 p.1)) := by
  let A := coverBoard sPos S F
  let need := coverDemand s F
  let B := trimBoard A need
  let q := budget v len + 3*s*count ∅ F
  have qPos : 0 < q := by
    unfold q budget slots
    omega
  have full : ∀ p, incident B p ↔ need p := trim_full_of_source_sat sPos S F sat
  have banks (i : Fin 3) : (B.image (fun t => t i)).card = q := by
    have labels : B.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [labels]
    exact card_requiredLabels s F (fun j => (by decide : 0 < 2).trans_le (wide j)) i
  have surplus : 2*q+v ≤ B.card := by
    have raw := raw_cover_surplus F wide
    have trim := card_coverBoard_le_trim_add_variables sPos S F
    change (coverBoard sPos S F).card ≤ B.card+v at trim
    rw [coverBoard_card,show (6*s+1)*count ∅ F = 2*(3*s*count ∅ F)+count ∅ F by ring] at trim
    unfold q budget slots
    change 6*v+4*occurrences len ≤ count ∅ F at raw
    omega
  have switchCap : 6*s+1 ≤ 7*s := by omega
  have baseUpper : B.card ≤ 42*(v+occurrences len)*s := calc
    _ ≤ A.card := Finset.card_le_card (trim_subset A need)
    _ = (6*s+1)*count ∅ F := coverBoard_card sPos S F
    _ ≤ (7*s)*(6*(v+occurrences len)) :=
      Nat.mul_le_mul switchCap (PEqualNP.SparseTriples.board_card ∅ F)
    _ = _ := by ring
  have degree := degree_trim A need (coverBoard_degree sPos S F)
  have long := noShort_trim (coverBoard_long sPos S F) need
  obtain ⟨D,q',extension,_,upper,connected,girth,qThree,half,banksD,degreeD⟩ :=
    exists_half_connected_extension B (show 2*q+1 ≤ B.card by omega) qPos banks
      (occurrence_has_spare_components sPos S F) degree long
  have cap : D.card ≤ 252*(v+occurrences len)*s+1 := calc
    _ ≤ 6*B.card+1 := upper
    _ ≤ 6*(42*(v+occurrences len)*s)+1 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 baseUpper) 1
    _ = _ := by ring
  have matching : Satisfiable (perfectCNF B) := by
    obtain ⟨a,ha⟩ := sat
    obtain ⟨flags,valid,_⟩ := source_lifts_perfect sPos S F a ha
    exact ⟨flags,valid⟩
  let original : Fin v × Fin s → ↥B := switchReplicaTap sPos S F
  let repeated (a : {a : Fin v → Bool // Satisfies a (sourceCNF F)})
      (p : Fin v × Fin s) := point a.1 p.1
  have readIndicator (flags : ↥B → Bool) (valid : Satisfies flags (perfectCNF B))
      (a : Fin v → Bool) (reads : ∀ i, flags (tap sPos S F i) = a i) :
      readCoordinates original (point flags) = fun p => point a p.1 := by
    rw [point_read]
    funext p
    have bit : flags (original p) = a p.1 :=
      (switchReplicaTap_eq sPos S F sat flags valid p).trans (reads p.1)
    simp [point,bit]
  have projects : readCoordinates original '' matchingPolytope B =
      convexHull ℝ (Set.range repeated) := by
    change readCoordinates original '' convexHull ℝ (satPoints (perfectCNF B)) = _
    rw [LinearMap.image_convexHull]
    congr 1
    ext y
    constructor
    · rintro ⟨_,⟨flags,valid,rfl⟩,rfl⟩
      let a (i : Fin v) := flags (tap sPos S F i)
      have fit : Satisfies a (sourceCNF F) := perfect_reads_source_of_sat sPos S F sat flags valid
      exact ⟨⟨a,fit⟩,(readIndicator flags valid a (fun _ => rfl)).symm⟩
    · rintro ⟨⟨a,ha⟩,rfl⟩
      obtain ⟨flags,valid,reads⟩ := source_lifts_perfect sPos S F a ha
      exact ⟨point flags,⟨flags,valid,rfl⟩,readIndicator flags valid a reads⟩
  let lift := boardEmbedding extension.included
  have inj : Function.Injective (lift ∘ original) :=
    lift.injective.comp (switchReplicaTap_injective sPos S F)
  have lower : v*s ≤ D.card := by
    simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
      Fintype.card_le_of_injective (lift ∘ original) inj
  refine ⟨D,q',extension,lift ∘ original,lower,cap,connected,girth,qThree,half,banksD,degreeD,
    extension.satisfiable matching,inj,?_⟩
  have compose : readCoordinates (lift ∘ original) '' matchingPolytope D =
      readCoordinates original '' (readCoordinates lift '' matchingPolytope D) := by
    rw [Set.image_image]
    rfl
  rw [compose, fixedCoverExtension_read_projection extension]
  exact projects

/-- The switches replicate each variable of any satisfiable CNF with clauses
of length at least two. Connected half-layer padding preserves all reads. -/
theorem switch_replica_cnf_read_board {v m h s : ℕ} {len : Fin m → ℕ} (F : Formula v m len)
    (vPos : 0 < v) (wide : ∀ j, 2 ≤ len j) (sPos : 0 < s) (S : Switch h s)
    (sat : Satisfiable (sourceCNF F)) :
    ∃ (B : Finset Triple) (q : ℕ) (read : Fin v × Fin s → ↥B),
      v*s ≤ B.card ∧ B.card ≤ 252*(v+occurrences len)*s+1 ∧ BoardConnected B ∧ NoShort h B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective read ∧
      readCoordinates read '' matchingPolytope B =
        convexHull ℝ (Set.range (fun a : {a : Fin v → Bool // Satisfies a (sourceCNF F)} =>
          fun p : Fin v × Fin s => point a.1 p.1)) := by
  obtain ⟨B,q,_,read,properties⟩ := switch_replica_cnf_read_board_with_extension F vPos wide sPos S sat
  exact ⟨B,q,read,properties⟩

/-- Average the compatible reads to recover exactly the satisfying-assignment
polytope, with an ℓ₁ contraction from the distinct replicas. -/
theorem switch_replica_cnf_half_board {v m h s : ℕ} {len : Fin m → ℕ} (F : Formula v m len)
    (vPos : 0 < v) (wide : ∀ j, 2 ≤ len j) (sPos : 0 < s) (S : Switch h s)
    (sat : Satisfiable (sourceCNF F)) :
    ∃ (B : Finset Triple) (q : ℕ) (read : Fin v × Fin s → ↥B),
      v*s ≤ B.card ∧ B.card ≤ 252*(v+occurrences len)*s+1 ∧ BoardConnected B ∧ NoShort h B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective read ∧
      averageRead read '' matchingPolytope B = satPolytope (sourceCNF F) := by
  obtain ⟨B,q,read,lower,upper,connected,girth,qLarge,half,banks,degree,possible,injective,projects⟩ :=
    switch_replica_cnf_read_board F vPos wide sPos S sat
  refine ⟨B,q,read,lower,upper,connected,girth,qLarge,half,banks,degree,possible,injective,?_⟩
  have result := averageRead_image_eq_convexHull read sPos (matchingPolytope B)
    (fun a : {a : Fin v → Bool // Satisfies a (sourceCNF F)} => point a.1) projects
  rw [result]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨a,fit⟩,rfl⟩
    exact ⟨a,fit,rfl⟩
  · rintro ⟨a,fit,rfl⟩
    exact ⟨⟨a,fit⟩,rfl⟩

end PEqualNP.ResolutionCover.Polytope
