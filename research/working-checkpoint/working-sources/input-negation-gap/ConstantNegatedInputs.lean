import MinimumColorGapMatching

namespace PEqualNP.ResolutionCover.BinaryWeights

variable {V U : Type}

/-- The circuit receives all weights and complemented copies at the designated coordinates. -/
def complementedInputs (bad : Finset V) (w : V → ℝ) : V ⊕ ↥bad → ℝ :=
  Sum.elim w (fun v => 1-w v.val)

def fixedComplementWires (σ : V → ℝ ⊕ U) (bad : Finset V) :
    V ⊕ ↥bad → ℝ ⊕ U :=
  Sum.elim σ (fun v => .inl (1-(σ v.val).elim id (fun _ => 0)))

theorem fixedComplementWires_eval (σ : V → ℝ ⊕ U) (bad : Finset V)
    (fixed : ∀ v ∈ bad, ∃ value, σ v = .inl value) (w : U → ℝ) :
    (fun j => (fixedComplementWires σ bad j).elim id w) =
      complementedInputs bad (fun v => (σ v).elim id w) := by
  funext j
  cases j with
  | inl v => rfl
  | inr v =>
    obtain ⟨value, same⟩ := fixed v.val v.property
    simp [fixedComplementWires, complementedInputs, same]

end PEqualNP.ResolutionCover.BinaryWeights
