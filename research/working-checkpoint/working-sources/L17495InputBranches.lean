import PEqualNP.Defs

namespace PnpResearch.L17495InputBranches

open PEqualNP.CircuitLowerBounds

private def differences : Finset (Fin 13) := {0,1,3,9}

def quad (Q : Finset (Fin 13)) : Prop :=
  Q.card = 4 ∧ ∀ l : Fin 13, {p ∈ Q | p - l ∈ differences}.card ≤ 2

def quadInput (Q : Finset (Fin 13)) : List Bool :=
  (List.ofFn fun p : Fin 13 => decide (p ∈ Q)) ++
  List.ofFn fun l : Fin 13 => decide (∀ p ∈ Q, p - l ∉ differences)

private def detectingQuad (w : Fin 26) : Finset (Fin 13) :=
  let shift := if w.val < 13 then Fin.ofNat 13 w.val else Fin.ofNat 13 (w.val - 13) - 3
  {shift, shift+1, shift+2, shift+5}

-- The quadrangle {0,1,2,5} misses line 3. Its translates hit every raw wire.
private theorem detectingQuad_spec : ∀ w : Fin 26,
    quad (detectingQuad w) ∧ (quadInput (detectingQuad w)).getD w.val false = true := by
  unfold quad detectingQuad quadInput differences
  decide +kernel

private theorem input_length (Q : Finset (Fin 13)) : (quadInput Q).length = 26 := by
  simp [quadInput]

private theorem foldsAtInput (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (gs.foldl (fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]) x).getD w false =
      x.getD w false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    · rw [List.getD_append _ _ _ _ hw]
    · simp
      omega

/-- A wire false on every displayed quadrangle test cannot be a raw input. -/
theorem output_of_quadrangle_silence (C : Circuit) (w : ℕ)
    (silent : ∀ Q, quad Q → (C.wires (quadInput Q)).getD w false = false) :
    26 ≤ w := by
  by_contra! small
  let w' : Fin 26 := ⟨w,small⟩
  obtain ⟨valid,triggers⟩ := detectingQuad_spec w'
  have rejects := silent (detectingQuad w') valid
  change (C.gates.foldl (fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)])
    (quadInput (detectingQuad w'))).getD w false = false at rejects
  rw [foldsAtInput _ _ _ (by simpa [input_length] using small)] at rejects
  exact (by decide : true ≠ false) (triggers.symm.trans rejects)

/-- This gives the index part of the two-gate case of L-meta-17495. -/
theorem gate_outputs_only (C : Circuit) (u v : ℕ)
    (silent : ∀ Q, quad Q →
      (C.wires (quadInput Q)).getD u false = false ∧
        (C.wires (quadInput Q)).getD v false = false) :
    26 ≤ u ∧ 26 ≤ v :=
  ⟨output_of_quadrangle_silence C u (fun Q h => (silent Q h).1),
    output_of_quadrangle_silence C v (fun Q h => (silent Q h).2)⟩

private theorem quad_has_two_cover {Q : Finset (Fin 13)} (valid : quad Q) :
    Q.card = 4 ∧ ∀ l : Fin 13, ∃ a b : Fin 13, ∀ p ∈ Q,
      p-l ∈ differences → p = a ∨ p = b := by
  refine ⟨valid.1,?_⟩
  intro l
  let S := {p ∈ Q | p-l ∈ differences}
  have cap : S.card ≤ 2 := valid.2 l
  by_cases h : S.card = 2
  · obtain ⟨a,b,_,eq⟩ := Finset.card_eq_two.mp h
    refine ⟨a,b,fun p hp near => ?_⟩
    have mem : p ∈ S := Finset.mem_filter.mpr ⟨hp,near⟩
    simpa [eq] using mem
  · have one : S.card ≤ 1 := by omega
    obtain ⟨a,hsub⟩ := Finset.card_le_one_iff_subset_singleton.mp one
    exact ⟨a,a,fun p hp near => Or.inl (Finset.mem_singleton.mp
      (hsub (Finset.mem_filter.mpr ⟨hp,near⟩)))⟩

/-- Exact input case from the checked split R_meta_17495_1. -/
theorem left_input_case :
  ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),   PEqualNP.MetaComplexity.Monotone2 x1 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →       x2 < (26 : ℕ) → x2 < (26 : ℕ) + x1.size →         x3 < (26 : ℕ) + x1.size →           (∀ x8 ∈ x1.gates, x2 ∉ x8.inputs ∧ x3 ∉ x8.inputs) →             have x9 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};             have x10 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x10 x11 : Fin (13 : ℕ)) => (List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 = x10)) ++ List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 = x11);             have x11 : Finset (Fin (13 : ℕ)) → List Bool := fun (x11 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 ∈ x11)) ++ List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (∀ x13 ∈ x11, x13 - x12 ∉ x9);             have x12 : Finset (Fin (13 : ℕ)) → Prop := fun (x12 : Finset (Fin (13 : ℕ))) => x12.card = (4 : ℕ) ∧ ∀ (x13 : Fin (13 : ℕ)), {x14 ∈ x12 | x14 - x13 ∈ x9}.card ≤ (2 : ℕ);             have x13 : ℕ → List Bool → Bool := fun (x13 : ℕ) (x14 : List Bool) => (x1.wires x14).getD x13 Bool.false;             (∀ (x14 x15 : Fin (13 : ℕ)), x14 - x15 ∈ x9 → x13 x2 (x10 x14 x15) = Bool.true ∨ x13 x3 (x10 x14 x15) = Bool.true) → (∀ (x15 : Finset (Fin (13 : ℕ))), x12 x15 → x13 x2 (x11 x15) = Bool.false ∧ x13 x3 (x11 x15) = Bool.false) → (∃ (x16 : Fin (13 : ℕ)) (x17 : Fin (13 : ℕ)), x16 - x17 ∈ x9 ∧ x13 x2 (x10 x16 x17) = Bool.true ∧ x13 x3 (x10 x16 x17) = Bool.false) → (∃ (x17 : Fin (13 : ℕ)) (x18 : Fin (13 : ℕ)), x17 - x18 ∈ x9 ∧ x13 x3 (x10 x17 x18) = Bool.true ∧ x13 x2 (x10 x17 x18) = Bool.false) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.or → (63 : ℕ) ≤ x1.size := by
  intro C u v mono back raw ub vb unread D pair neg isQuad wire pos quiet
  have lower := output_of_quadrangle_silence C u (fun Q valid => (quiet Q valid).1)
  exact (Nat.not_le_of_lt raw lower).elim

/-- Exact input case from the checked split R_meta_17495_2. -/
theorem right_input_case :
  ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),
      PEqualNP.MetaComplexity.Monotone2 x1 →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →
          x2 < (26 : ℕ) + x1.size →
            x3 < (26 : ℕ) →
              (∀ x8 ∈ x1.gates, x2 ∉ x8.inputs ∧ x3 ∉ x8.inputs) →
                have x9 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};
                have x10 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x10 x11 : Fin (13 : ℕ)) => (List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 = x10)) ++ List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 = x11);
                have x11 : Finset (Fin (13 : ℕ)) → List Bool := fun (x11 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (x12 ∈ x11)) ++ List.ofFn fun (x12 : Fin (13 : ℕ)) => Decidable.decide (∀ x13 ∈ x11, x13 - x12 ∉ x9);
                have x12 : Finset (Fin (13 : ℕ)) → Prop := fun (x12 : Finset (Fin (13 : ℕ))) => x12.card = (4 : ℕ) ∧ ∀ (x13 : Fin (13 : ℕ)), ∃ (a b : Fin (13 : ℕ)), ∀ x14 ∈ x12, x14 - x13 ∈ x9 → x14 = a ∨ x14 = b;
                have x13 : ℕ → List Bool → Bool := fun (x13 : ℕ) (x14 : List Bool) => (x1.wires x14).getD x13 Bool.false;
                (∀ (x14 x15 : Fin (13 : ℕ)), x14 - x15 ∈ x9 → x13 x2 (x10 x14 x15) = Bool.true ∨ x13 x3 (x10 x14 x15) = Bool.true) →
                  (∀ (x15 : Finset (Fin (13 : ℕ))), x12 x15 → x13 x2 (x11 x15) = Bool.false ∧ x13 x3 (x11 x15) = Bool.false) →
                    (∃ (x16 : Fin (13 : ℕ)) (x17 : Fin (13 : ℕ)), x16 - x17 ∈ x9 ∧ x13 x2 (x10 x16 x17) = Bool.true ∧ x13 x3 (x10 x16 x17) = Bool.false) →
                      (∃ (x17 : Fin (13 : ℕ)) (x18 : Fin (13 : ℕ)), x17 - x18 ∈ x9 ∧ x13 x3 (x10 x17 x18) = Bool.true ∧ x13 x2 (x10 x17 x18) = Bool.false) →
                        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.or → (63 : ℕ) ≤ x1.size := by
  intro C u v mono back ub raw unread D pair neg isQuad wire pos quiet
  have lower := output_of_quadrangle_silence C v (fun Q valid => (quiet Q (quad_has_two_cover valid)).2)
  exact (Nat.not_le_of_lt raw lower).elim

end PnpResearch.L17495InputBranches

#print axioms PnpResearch.L17495InputBranches.gate_outputs_only
#print axioms PnpResearch.L17495InputBranches.left_input_case
#print axioms PnpResearch.L17495InputBranches.right_input_case
