import AffineGateCuts
import MaxPrefixCount
import MonotoneRealAffineAppend

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open scoped BigOperators

variable {V : Type} {s t : ℕ}

/-- The inputs and zero node, two affine forms and a maximum for each
maximum gate, and one affine form for the final read. -/
def compressionBudget (d a : ℕ) : ℕ :=
  2*(a+1)*(d+a+1)

private def RealizesBefore (C : Circuit V s) (j : ℕ) (D : MonotoneReal.Circuit V t)
    (read : CutInputs C → Fin t) : Prop :=
  ∀ w : V → ℝ,
    (∀ i, D.eval w (read (.inl i)) = w i) ∧
    ∀ m : ↥C.maximumGates, m.val.val < j → D.eval w (read (.inr m)) = eval C w m.val

private theorem read_affine [Fintype V] (C : Circuit V s) (j : ℕ)
    (D : MonotoneReal.Circuit V t) (read : CutInputs C → Fin t)
    (known : RealizesBefore C j D read) (w : V → ℝ) (g : Fin s) (earlier : g.val < j) :
    cutBias C g + ∑ u, cutCoeff C g u * D.eval w (read u) = eval C w g :=
  cutAffine_eq_of_known C g w (fun u => D.eval w (read u)) (known w).1
    (fun m hm => (known w).2 m (hm.trans_lt earlier))

private theorem advance_at_maximum [Fintype V] (C : Circuit V s) (g : Fin s)
    (l r : Fin g.val) (gate : C.gates g = .maximum l r)
    (D : MonotoneReal.Circuit V t) (read : CutInputs C → Fin t)
    (known : RealizesBefore C g.val D read) :
    ∃ (t' : ℕ) (E : MonotoneReal.Circuit V t') (read' : CutInputs C → Fin t'),
      t' ≤ t+(2*(Fintype.card (CutInputs C)+1)+1) ∧ RealizesBefore C (g.val+1) E read' := by
  classical
  let gl := child g l
  let gr := child g r
  obtain ⟨tl, DL, liftL, sizeL, keepL, valueL⟩ := MonotoneReal.appendAffine D read
    (cutBias C gl) (cutCoeff C gl) (cutCoeff_nonneg C gl)
  obtain ⟨tr, DR, liftR, sizeR, keepR, valueR⟩ := MonotoneReal.appendAffine DL (liftL ∘ read)
    (cutBias C gr) (cutCoeff C gr) (cutCoeff_nonneg C gr)
  obtain ⟨E, lift, keep, value⟩ := MonotoneReal.appendMaximum DR (liftR DL.output) DR.output
  let reused := lift ∘ liftR ∘ liftL ∘ read
  let read' : CutInputs C → Fin (tr+1)
    | .inl i => reused (.inl i)
    | .inr m => if m.val = g then E.output else reused (.inr m)
  have left (w : V → ℝ) : DL.eval w DL.output = eval C w gl := by
    rw [valueL]
    exact read_affine C g.val D read known w gl (child_lt g l)
  have right (w : V → ℝ) : DR.eval w DR.output = eval C w gr := by
    rw [valueR]
    simp_rw [Function.comp_apply, keepL]
    exact read_affine C g.val D read known w gr (child_lt g r)
  have current (w : V → ℝ) : E.eval w E.output = eval C w g := by
    rw [value, keepR, left, right]
    conv_rhs => rw [eval, gate]
  have previous (w : V → ℝ) (u : CutInputs C) : E.eval w (reused u) = D.eval w (read u) := by
    simp only [reused, Function.comp_apply, keep, keepR, keepL]
  refine ⟨tr+1, E, read', by omega, ?_⟩
  intro w
  refine ⟨fun i => (previous w (.inl i)).trans ((known w).1 i), ?_⟩
  intro m done
  by_cases atGate : m.val = g
  · simpa [read', atGate] using current w
  · have earlier : m.val.val < g.val := by
      have unequal : m.val.val ≠ g.val := fun h => atGate (Fin.ext h)
      omega
    simp only [read', ite_eq_right atGate]
    exact (previous w (.inr m)).trans ((known w).2 m earlier)

/-- A scaled max-plus DAG with d inputs and a maximum gates has an equivalent
monotone real DAG of size `compressionBudget d a`. The size is independent of
the number of addition, scaling and constant gates in the given DAG. -/
theorem compress_to_monotone_real [Fintype V] (C : Circuit V s) :
    ∃ (t' : ℕ) (D : MonotoneReal.Circuit V t'),
      t' ≤ compressionBudget (Fintype.card V) C.maximumGates.card ∧
      ∀ w, D.eval w D.output = eval C w C.output := by
  classical
  let q := Fintype.card (CutInputs C)
  let base := Fintype.card V+1
  let cost := 2*(q+1)+1
  have prefixes (j : ℕ) : j ≤ s → ∃ (t : ℕ) (D : MonotoneReal.Circuit V t)
      (read : CutInputs C → Fin t),
      t ≤ base+cost*prefixMaxCount C j ∧ RealizesBefore C j D read := by
    induction j with
    | zero =>
      intro _
      let D := MonotoneReal.inputAndZero (V := V)
      let read : CutInputs C → Fin base :=
        Sum.elim (MonotoneReal.inputNode (V := V)) (fun _ => D.output)
      refine ⟨base, D, read, by simp [prefixMaxCount_zero], ?_⟩
      intro w
      refine ⟨fun i => MonotoneReal.eval_inputAndZero w i, fun m hm => ?_⟩
      exact False.elim (Nat.not_lt_zero _ hm)
    | succ j ih =>
      intro within
      let g : Fin s := ⟨j, by omega⟩
      obtain ⟨t, D, read, budget, known⟩ := ih (by omega)
      have counts := prefixMaxCount_step C g
      by_cases isMax : g ∈ C.maximumGates
      · have maximum : ∃ l r : Fin g.val, C.gates g = .maximum l r := by
          have truth := (C.mem_maximumGates g).mp isMax
          cases gate : C.gates g <;> simp [Circuit.isMaximum, gate] at truth
          exact ⟨_, _, rfl⟩
        obtain ⟨l, r, gate⟩ := maximum
        obtain ⟨t', E, read', size, realized⟩ := advance_at_maximum C g l r gate D read known
        have count : prefixMaxCount C (j+1) = prefixMaxCount C j+1 := by
          simpa only [ite_eq_left isMax, g] using counts
        refine ⟨t', E, read', ?_, realized⟩
        rw [count, Nat.mul_add, Nat.mul_one]
        change t' ≤ t+cost at size
        omega
      · have count : prefixMaxCount C (j+1) = prefixMaxCount C j := by
          simpa only [ite_eq_right isMax, Nat.add_zero, g] using counts
        refine ⟨t, D, read, count.symm ▸ budget, ?_⟩
        intro w
        refine ⟨(known w).1, fun m hm => ?_⟩
        have unequal : m.val.val ≠ j := by
          intro eq
          have same : m.val = g := Fin.ext eq
          exact isMax (same ▸ m.property)
        exact (known w).2 m (by omega)
  obtain ⟨t, D, read, size, known⟩ := prefixes s le_rfl
  obtain ⟨t', E, _, appendSize, _, value⟩ := MonotoneReal.appendAffine D read
    (cutBias C C.output) (cutCoeff C C.output) (cutCoeff_nonneg C C.output)
  refine ⟨t', E, ?_, fun w => ?_⟩
  · have totalSize : t' ≤ base+cost*prefixMaxCount C s+(q+1) := by
      change t' ≤ t+q+1 at appendSize
      omega
    rw [prefixMaxCount_full C] at totalSize
    have count : base+cost*C.maximumGates.card+(q+1) =
        compressionBudget (Fintype.card V) C.maximumGates.card := by
      simp only [base, cost, q, Fintype.card_sum, Fintype.card_coe, compressionBudget]
      ring
    exact count ▸ totalSize
  · rw [value]
    exact read_affine C s D read known w C.output C.output.isLt

end PEqualNP.ResolutionCover.ScaledMaxPlus
