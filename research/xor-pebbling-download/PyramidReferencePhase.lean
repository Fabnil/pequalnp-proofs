import PhaseNormalization
import XorPebbleResolution

namespace PyramidReferencePhase

open PEqualNP.ProofComplexity PhaseNormalization XorPebbleResolution

abbrev Pos := ℕ × ℕ

def control : Pos := (0, 0)

/-- Finite triangular pyramid axioms. A row increases toward the sink. -/
def pyramid (H : ℕ) : Set (Clause (Pos × Bool)) :=
  {D |
    (∃ j ≤ H, ∃ s, D = positivePair ((0, j) : Pos) s) ∨
    (∃ (r j : ℕ), r + 1 + j ≤ H ∧ ∃ s t b,
      D = (negativePair (r, j) s ∪ negativePair (r, j + 1) t) ∪
        positivePair (r + 1, j) b) ∨
    (∃ s, D = negativePair ((H, 0) : Pos) s)}

def referenceParity (v : Pos) : Bool := decide (v.2 ≠ 0)

private theorem positive_at_odd (v : Pos) (s : Bool) (f : Pos → Bool) (h : v.2 ≠ 0) :
    ClauseSat (rewire referenceParity f) (positivePair v s) := by
  cases hv : f v <;> cases s <;>
    simp [ClauseSat, positivePair, raw, rewire, referenceParity, hv, h]

private theorem negative_at_even (v : Pos) (s : Bool) (f : Pos → Bool) (h : v.2 = 0) :
    ClauseSat (rewire referenceParity f) (negativePair v s) := by
  cases hv : f v <;> cases s <;>
    simp [ClauseSat, negativePair, raw, rewire, referenceParity, hv, h]

theorem reference_model (H : ℕ) (f : Pos → Bool) (hf : f control = false) :
    Satisfies (rewire referenceParity f) (pyramid H \ {positiveSource control}) := by
  intro D hD
  have h := hD.1
  rcases h with ⟨j, _, s, rfl⟩ | ⟨r, j, _, s, t, b, rfl⟩ | ⟨s, rfl⟩
  · by_cases hj : j = 0
    · subst j
      cases s
      · exact ⟨raw control false false, by simp [control, positivePair, raw], by
          simpa [raw, rewire] using hf⟩
      · exfalso
        apply hD.2
        change positivePair control true ∈ ({positiveSource control} : Set _)
        rw [Set.mem_singleton_iff]
        unfold positiveSource positivePair raw
        exact Finset.pair_comm _ _
    · exact positive_at_odd (0, j) s f hj
  · by_cases hj : j = 0
    · obtain ⟨l, hl, ht⟩ := negative_at_even (r, j) s f hj
      exact ⟨l, Finset.mem_union_left _ (Finset.mem_union_left _ hl), ht⟩
    · obtain ⟨l, hl, ht⟩ := positive_at_odd (r + 1, j) b f hj
      exact ⟨l, Finset.mem_union_right _ hl, ht⟩
  · exact negative_at_even (H, 0) s f rfl

/-- Any retained width-three configuration derived without the download
has two equivalent phase queries, each of width at most two. -/
theorem pyramid_width_three_response (H : ℕ) (p : Pos → Bool)
    {Γ : Set (Clause (Pos × Bool))} {π : List (Clause (Pos × Bool))}
    (hπ : IsDerivation (pyramid H \ {positiveSource control}) π)
    (hΓ : ∀ D ∈ Γ, D ∈ π) (hw : ∀ D ∈ Γ, D.card ≤ 3) :
    (ExtendsParity (insert (positiveSource control) Γ) p ↔
      Satisfiable (phaseCNF Γ p control true) ∨
      (p control = true ∧ Satisfiable (phaseCNF Γ p control false))) ∧
    (∀ b, ∀ D ∈ phaseCNF Γ p control b, D.card ≤ 2) := by
  refine ⟨source_response_iff Γ p control, ?_⟩
  intro b
  exact phase_cnf_width Γ p referenceParity control b false 2 (by decide) hw
    (retained_valid_on_fixed_phase hπ hΓ referenceParity control false (reference_model H))

#print axioms reference_model
#print axioms pyramid_width_three_response

end PyramidReferencePhase
