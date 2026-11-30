import GenericSwitchReplicaBoard

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity (Clause Satisfies Satisfiable)
open PEqualNP.Outside.L_meta_61145 (Switch NoShort)
open PEqualNP.SparseTriples (occurrences)
open PerfectCover (Triple perfectCNF)
open CorrelationTrace (Pair indexed indexed_card indexed_small indexedInput indexedOutput
  indexedOutput_injective indexedExtend indexedExtend_output indexedExtend_satisfies
  indexed_satisfies_iff matrix)
open ConnectedGap (BoardConnected)
open scoped BigOperators

private theorem indexed_occurrences_bound (n : ℕ) :
    occurrences (ClauseIndex.lengths (indexed n)) ≤ 9*(n*n) := by
  calc
    _ ≤ ∑ _ : Fin (indexed n).card, 3 :=
      Finset.sum_le_sum fun j _ => (indexed_small n _ (ClauseIndex.row_mem (indexed n) j)).2
    _ = 3*(indexed n).card := by simp [Nat.mul_comm]
    _ ≤ 3*(3*n*n) := Nat.mul_le_mul_left 3 (indexed_card n)
    _ = _ := by ring

/-- The internal mode rows of the chosen switch replicate correlation coordinates
on a connected half-slice board without replicating the source formula. -/
theorem switch_replica_half_board (n : ℕ) {h s : ℕ} (nPos : 0 < n) (sPos : 0 < s)
    (S : Switch h s) :
    ∃ (B : Finset Triple) (q : ℕ) (read : Pair n × Fin s → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 2773*n*n*s ∧ BoardConnected B ∧ NoShort h B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective read ∧
      readCoordinates read '' matchingPolytope B =
        convexHull ℝ (Set.range (fun a : Fin n → Bool => fun p : Pair n × Fin s =>
          correlationVertex a p.1)) := by
  let len := ClauseIndex.lengths (indexed n)
  let F := ClauseIndex.formula (indexed n)
  have vPos : 0 < n+n*n := nPos.trans_le (Nat.le_add_right _ _)
  have wide (j : Fin (indexed n).card) : 2 ≤ len j := correlation_lengths_ge_two n j
  have sourceIndex : sourceCNF F = (↑(indexed n) : Set (Clause (Fin (n+n*n)))) :=
    sourceCNF_indexed (indexed n)
  have sourceValid (a : Fin n → Bool) : Satisfies (indexedExtend a) (sourceCNF F) := by
    rw [sourceIndex]
    exact indexedExtend_satisfies a
  have sat : Satisfiable (sourceCNF F) := ⟨indexedExtend (fun _ => false),sourceValid _⟩
  obtain ⟨B,q,rawRead,rawLower,rawUpper,connected,girth,qThree,half,banks,degree,matching,
    rawInjective,rawProjects⟩ := switch_replica_cnf_read_board F vPos wide sPos S sat
  have lower : n+n*n ≤ B.card := by
    have enough := Nat.mul_le_mul_left (n+n*n) (show 1 ≤ s by omega)
    exact (by simpa only [mul_one] using enough : n+n*n ≤ (n+n*n)*s).trans rawLower
  have square : n ≤ n*n := by
    simpa only [mul_one] using Nat.mul_le_mul_left n (show 1 ≤ n by omega)
  have size : n+n*n+occurrences len ≤ 11*(n*n) := by
    have bound : occurrences len ≤ 9*(n*n) := indexed_occurrences_bound n
    omega
  have upper : B.card ≤ 2773*n*n*s := calc
    _ ≤ 252*(n+n*n+occurrences len)*s+1 := rawUpper
    _ ≤ 252*(11*(n*n))*s+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right s (Nat.mul_le_mul_left 252 size)) 1
    _ = 2772*(n*n*s)+1 := by ring
    _ ≤ 2772*(n*n*s)+n*n*s := Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity)) _
    _ = _ := by ring
  let select (p : Pair n × Fin s) : Fin (n+n*n) × Fin s := (indexedOutput p.1,p.2)
  have selectInjective : Function.Injective select := by
    intro p r same
    have copies : p.2 = r.2 := congrArg (fun t : Fin (n+n*n) × Fin s => t.2) same
    exact Prod.ext (indexedOutput_injective n (congrArg Prod.fst same)) copies
  have readIndicator (a : Fin (n+n*n) → Bool) (x : Fin n → Bool)
      (values : ∀ p : Pair n, a (indexedOutput p) = matrix x p) :
      readCoordinates select (fun p => point a p.1) = fun p => correlationVertex x p.1 := by
    funext p
    change (if a (indexedOutput p.1) then (1:ℝ) else 0) = correlationVertex x p.1
    rw [values]
    exact congrFun (point_matrix x) p.1
  refine ⟨B,q,rawRead ∘ select,lower,upper,connected,girth,qThree,half,banks,degree,matching,
    rawInjective.comp selectInjective,?_⟩
  have compose : readCoordinates (rawRead ∘ select) '' matchingPolytope B =
      readCoordinates select '' (readCoordinates rawRead '' matchingPolytope B) := by
    rw [Set.image_image]
    rfl
  rw [compose,rawProjects,LinearMap.image_convexHull]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨⟨a,fit⟩,rfl⟩,rfl⟩
    rw [sourceIndex] at fit
    let x (i : Fin n) := a (indexedInput i)
    exact ⟨x,(readIndicator a x ((indexed_satisfies_iff a).mp fit)).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨⟨indexedExtend x,sourceValid x⟩,rfl⟩,
      readIndicator (indexedExtend x) x (indexedExtend_output x)⟩

end PEqualNP.ResolutionCover.Polytope
