import AssignmentSaturationCompiler
import CircuitCover
import FiniteCover

namespace PEqualNP.ResolutionCover.Saturation

open PEqualNP.CircuitLowerBounds (Circuit)
open Assignment (Input Approximates BipartitePerfect AtMostMatched matrixWires)
open AffineMonotone (MaxOnly eval baseline)
open MonotoneReal (inputWeights bitValue)

variable {n s : ℕ}

/-- The Boolean matrix consisting of the edges of a single permutation. -/
def permMatrix (p : Equiv.Perm (Fin n)) (ij : Fin n × Fin n) : Bool :=
  decide (ij.2 = p ij.1)

def relabelColumns (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin n → Bool)
    (ij : Fin n × Fin n) : Bool := x (ij.1, σ.symm ij.2)

theorem relabel_permMatrix (σ p : Equiv.Perm (Fin n)) :
    relabelColumns σ (permMatrix p) = permMatrix (p.trans σ) := by
  funext ij
  exact decide_eq_decide.mpr σ.symm_apply_eq

theorem relabel_atMostMatched (σ : Equiv.Perm (Fin n)) {q : ℕ}
    {x : Fin n × Fin n → Bool} (limited : AtMostMatched q x) :
    AtMostMatched q (relabelColumns σ x) := by
  intro p
  exact limited (p.trans σ.symm)

private noncomputable def columnInputMap (σ : Equiv.Perm (Fin n))
    (j : Fin (Fintype.card (Input n 1))) : Fin (Fintype.card (Input n 1)) :=
  let e := Fintype.equivFin (Input n 1)
  let v := e.symm j
  e (v.1, (v.2.1, σ.symm v.2.2))

private theorem relabel_matrixInput (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin n → Bool) :
    List.ofFn (fun j => x ((Fintype.equivFin (Input n 1)).symm (columnInputMap σ j)).2) =
      matrixInput n (relabelColumns σ x) := by
  unfold matrixInput
  congr 1
  funext j
  simp [columnInputMap, relabelColumns]

/-- Permutation masks at which the real circuit already attains its all-one value. -/
noncomputable def permSaturators (n : ℕ) (F : (Input n 1 → ℝ) → ℝ) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun p => F (inputWeights (matrixWires n 1) (permMatrix p)) = F (fun _ => 1)

@[simp] theorem mem_permSaturators {F : (Input n 1 → ℝ) → ℝ} {p : Equiv.Perm (Fin n)} :
    p ∈ permSaturators n F ↔
      F (inputWeights (matrixWires n 1) (permMatrix p)) = F (fun _ => 1) := by
  classical
  simp [permSaturators]

private theorem eval_reaches_baseline_of_subgraph (C : AffineMonotone.Circuit (Input n 1) s)
    {x y : Fin n × Fin n → Bool} (inside : ∀ ij, x ij = true → y ij = true)
    (hit : eval C (inputWeights (matrixWires n 1) x) C.output = baseline C C.output) :
    eval C (inputWeights (matrixWires n 1) y) C.output = baseline C C.output := by
  apply le_antisymm (Assignment.eval_point_le_baseline C (fun v => y v.2) C.output)
  rw [← hit]
  apply Assignment.eval_monotone C C.output
  intro v
  change bitValue (x v.2) ≤ bitValue (y v.2)
  cases bit : x v.2 with
  | false => cases y v.2 <;> simp [bitValue]
  | true => simp [inside v.2 bit]

private theorem compile_matrix_baseline (C : AffineMonotone.Circuit (Input n 1) s)
    (maxOnly : MaxOnly C) :
    ∃ B : Circuit, EarlierMonotone (Fintype.card (Input n 1)) B ∧
      B.output < Fintype.card (Input n 1) + B.size ∧
      B.size ≤ ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card ∧
      ∀ x, B.eval (matrixInput n x) = true ↔
        eval C (inputWeights (matrixWires n 1) x) C.output = baseline C C.output := by
  obtain ⟨B, shape, ready, size, detects⟩ := compile_baseline_eq C maxOnly
  refine ⟨B, shape, ready, ?_, ?_⟩
  · simpa only [Input, Fintype.card_prod, Fintype.card_fin, one_mul] using size
  · intro x
    let flat := fun i => x ((Fintype.equivFin (Input n 1)).symm i).2
    have decoded : (fun v => flat (Fintype.equivFin (Input n 1) v)) = fun v => x v.2 := by
      funext v
      simp [flat]
    have answer := detects flat
    rw [decoded] at answer
    exact answer

/-- A family of column relabellings that covers the permutation masks by
saturating inputs gives an ordinary monotone matching separator. -/
theorem covered_assignment_compiler (q k : ℕ) (C : AffineMonotone.Circuit (Input n 1) s)
    (maxOnly : MaxOnly C) (shifts : Fin k → Equiv.Perm (Fin n))
    (cover : ∀ p : Equiv.Perm (Fin n), ∃ j : Fin k,
      p.trans (shifts j) ∈ permSaturators n (fun w => eval C w C.output))
    (negatives : ∀ x, AtMostMatched q x →
      eval C (inputWeights (matrixWires n 1) x) C.output < baseline C C.output) :
    ∃ E : Circuit, EarlierMonotone (Fintype.card (Input n 1)) E ∧
      E.output < Fintype.card (Input n 1) + E.size ∧
      E.size ≤ k * ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card + (k-1) ∧
      AssignmentSeparator n q E := by
  classical
  obtain ⟨B, shape, ready, size, detects⟩ := compile_matrix_baseline C maxOnly
  let maps := List.ofFn (fun i => columnInputMap (shifts i))
  have length : maps.length = k := List.length_ofFn
  have nonempty : maps ≠ [] := by
    obtain ⟨i, _⟩ := cover (Equiv.refl (Fin n))
    intro empty
    rw [empty] at length
    exact Nat.not_lt_zero i.val (length.symm ▸ i.isLt)
  obtain ⟨E, exactSize, shapeE, readyE, detectsE⟩ := disjoin_copies B shape ready maps nonempty
  have tests (x : Fin n × Fin n → Bool) : E.eval (matrixInput n x) = true ↔
      ∃ i, B.eval (matrixInput n (relabelColumns (shifts i) x)) = true := by
    rw [matrixInput, detectsE]
    constructor
    · rintro ⟨ρ, member, pass⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
      exact ⟨i, relabel_matrixInput (shifts i) x ▸ pass⟩
    · rintro ⟨i, pass⟩
      refine ⟨columnInputMap (shifts i), List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
      rwa [relabel_matrixInput]
  refine ⟨E, shapeE, readyE, ?_, ?_⟩
  · rw [exactSize, length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left k size) _
  · intro x
    constructor
    · rintro ⟨p, edges⟩
      obtain ⟨i, covers⟩ := cover p
      apply (tests x).mpr
      refine ⟨i, (detects _).mpr ?_⟩
      apply eval_reaches_baseline_of_subgraph C (x := relabelColumns (shifts i) (permMatrix p))
      · intro ij bit
        have edge : (shifts i).symm ij.2 = p ij.1 := of_decide_eq_true bit
        change x (ij.1, (shifts i).symm ij.2) = true
        rw [edge]
        exact edges ij.1
      · rw [relabel_permMatrix]
        exact mem_permSaturators.mp covers
    · intro limited
      cases answer : E.eval (matrixInput n x) with
      | false => rfl
      | true =>
        obtain ⟨i, hit⟩ := (tests x).mp answer
        exact (ne_of_lt (negatives _ (relabel_atMostMatched _ limited)) ((detects _).mp hit)).elim

/-- The finite covering criterion is applied to column permutations of the
same compiled circuit. Only a strict gap below the baseline is used on negatives. -/
theorem partial_saturation_assignment_lower_bound (q L k : ℕ)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (enough : n.factorial *
      (n.factorial - (permSaturators n (fun w => eval C w C.output)).card)^k < n.factorial^k)
    (negatives : ∀ x, AtMostMatched q x →
      eval C (inputWeights (matrixWires n 1) x) C.output < baseline C C.output)
    (lower : AssignmentLower n q L) :
    L ≤ k * ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card + (k-1) := by
  obtain ⟨shifts, cover⟩ := exists_perm_trans_cover
    (permSaturators n (fun w => eval C w C.output)) k
    (by simpa only [Fintype.card_perm, Fintype.card_fin] using enough)
  obtain ⟨E, shape, ready, size, separates⟩ :=
    covered_assignment_compiler q k C maxOnly shifts cover negatives
  exact (lower E shape ready separates).trans size

theorem partial_saturation_approx_assignment_lower_bound (q L k : ℕ)
    (C : AffineMonotone.Circuit (Input n 1) s) (maxOnly : MaxOnly C) (ε : ℝ)
    (gap : 2*ε < (n : ℝ)-(q : ℝ)) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (enough : n.factorial *
      (n.factorial - (permSaturators n (fun w => eval C w C.output)).card)^k < n.factorial^k)
    (lower : AssignmentLower n q L) :
    L ≤ k * ScaledMaxPlus.compressionBudget (n*n) C.nonlinearGates.card + (k-1) := by
  apply partial_saturation_assignment_lower_bound q L k C maxOnly enough _ lower
  intro x limited
  let F := fun w => eval C w C.output
  have top := (Assignment.matrix_assignment_caps n 1 q F ε approx (fun _ => true)).1
    ⟨Equiv.refl _, fun _ => rfl⟩
  have below := (Assignment.matrix_assignment_caps n 1 q F ε approx x).2 limited
  simp only [Nat.cast_one, one_mul, Assignment.matrix_inputWeights_true] at top below
  change F (inputWeights (matrixWires n 1) x) < F (fun _ => 1)
  linarith only [below, top, gap]

end PEqualNP.ResolutionCover.Saturation
