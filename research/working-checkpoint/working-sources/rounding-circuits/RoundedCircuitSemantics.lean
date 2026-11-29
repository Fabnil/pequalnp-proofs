import RoundedTables

namespace PEqualNP.ResolutionCover.LevelCircuits

open scoped BigOperators

variable {V : Type} {s m : ℕ}

noncomputable def decodeInputs (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (z : Bits V C.nonlinearGates m → Bool) : AffineMonotone.CutInputs C → ℝ
  | .inl v => MonotoneReal.bitValue (z (.inl v))
  | .inr h => A.value 0 + ∑ t : Fin m, A.delta t * MonotoneReal.bitValue (z (.inr (h,t)))

noncomputable def cutValue [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (g : Fin s) (z : Bits V C.nonlinearGates m → Bool) : ℝ :=
  AffineMonotone.cutBias C g + ∑ u, AffineMonotone.cutCoeff C g u * decodeInputs C A z u

theorem affineThreshold_reads [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (g : Fin s) (θ : ℝ) (z : Bits V C.nonlinearGates m → Bool) :
    (affineThreshold C A g θ).accept z ↔ θ ≤ cutValue C A g z :=
  affineThreshold_accept_iff C A g θ z

private noncomputable def includeBottom (i : Fin (m+1)) {B : Type} (T : Threshold B) : Threshold B :=
  if i = 0 then ⟨0, fun _ => 0, fun _ => le_rfl⟩ else T

private theorem includeBottom_accept {B : Type} [Fintype B] (i : Fin (m+1)) (T : Threshold B)
    (z : B → Bool) : (includeBottom i T).accept z ↔ i = 0 ∨ T.accept z := by
  by_cases lowest : i = 0
  · simp [includeBottom, lowest, Threshold.accept]
  · simp [includeBottom, lowest]

/-- The lowest rank is unconditional so that out-of-range operands are clipped
before the finite table is read. All positive ranks keep their affine cutoff. -/
noncomputable def roundedCompile (C : AffineMonotone.Circuit V s) (A : Alphabet m) (θ : ℝ) :
    Program V C.nonlinearGates m :=
  let base := compile C A θ
  { base with
    left := fun g i => includeBottom i (base.left g i)
    right := fun g i => includeBottom i (base.right g i) }

noncomputable def roundedValue [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m) (θ : ℝ)
    (x : V → Bool) : ℝ :=
  cutValue C A C.output ((roundedCompile C A θ).finalBits x)

theorem roundedCompile_accept [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m) (θ : ℝ)
    (x : V → Bool) : (roundedCompile C A θ).eval x = true ↔ θ ≤ roundedValue C A θ x := by
  rw [Program.eval_true_iff]
  exact affineThreshold_reads C A C.output θ _

private theorem bool_eq_from_acceptance {b c : Bool} (accept : b = true ↔ c = true) : b = c := by
  cases b <;> cases c <;> simp_all

/-- The compiled level bits encode the result of rounding both operands,
applying the binary operation and rounding its answer. -/
theorem rounded_gate_value [Fintype V] (C : AffineMonotone.Circuit V s) (A : Alphabet m)
    (θ : ℝ) (x : V → Bool) (g : ↥C.nonlinearGates) (f : ℝ × ℝ → ℝ) (mono : Monotone f)
    (l r : Fin g.val.val) (gate : C.gates g.val = .nonlinear f mono l r) :
    let P := roundedCompile C A θ
    let z := P.priorBits x g
    decodeInputs C A (P.finalBits x) (.inr g) =
      A.roundDown (f (A.roundDown (cutValue C A (AffineMonotone.child g.val l) z),
        A.roundDown (cutValue C A (AffineMonotone.child g.val r) z))) := by
  dsimp only
  let P := roundedCompile C A θ
  let z := P.priorBits x g
  let y := cutValue C A (AffineMonotone.child g.val l) z
  let w := cutValue C A (AffineMonotone.child g.val r) z
  let j := A.floorRank (f (A.roundDown y, A.roundDown w))
  change decodeInputs C A (P.finalBits x) (.inr g) = A.value j
  have left (i : Fin (m+1)) : (P.left g i).accept z ↔ i = 0 ∨ A.value i ≤ y := by
    simp only [P, roundedCompile, includeBottom_accept, compile, gate, affineThreshold_reads, y]
  have right (i : Fin (m+1)) : (P.right g i).accept z ↔ i = 0 ∨ A.value i ≤ w := by
    simp only [P, roundedCompile, includeBottom_accept, compile, gate, affineThreshold_reads, w]
  have row (t : Fin m) (i k : Fin (m+1)) :
      P.table g t i k = true ↔ A.value t.succ ≤ f (A.value i,A.value k) := by
    simp [P, roundedCompile, compile, gate]
  have levels (t : Fin m) : P.level x g t = decide (A.value t.succ ≤ A.value j) := by
    apply bool_eq_from_acceptance
    rw [Program.level_true_iff]
    change (∃ i k, (P.left g i).accept z ∧ (P.right g k).accept z ∧ P.table g t i k = true) ↔ _
    simp only [left, right, row, decide_eq_true_eq]
    exact table_roundDown_correct A f mono y w t
  simp only [decodeInputs, Program.finalBits_inr]
  simp_rw [levels]
  exact reconstruct_level A j

end PEqualNP.ResolutionCover.LevelCircuits
