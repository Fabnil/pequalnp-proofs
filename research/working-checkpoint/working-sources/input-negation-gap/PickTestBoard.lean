import MinimumColorGapMatching

namespace PEqualNP.SparsePartite

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover (sourceCNF)
open PEqualNP.ResolutionCover.BinaryWeights (MarkedSourceBoard marked_source_board)
open PEqualNP.ResolutionCover.PerfectCover (perfectCNF)

variable {k m h : ℕ} {U : Type} [Fintype U]

/-- Each mark reads a vertex selection or an input-edge test. -/
abbrev MarkKind (k m : ℕ) (U : Type) := Vertex k m ⊕ U

theorem markKind_card (k m : ℕ) (U : Type) [Fintype U] :
    Fintype.card (MarkKind k m U) = k*m+Fintype.card U := by
  simp only [MarkKind, Vertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

noncomputable def pickTestVariable (k m : ℕ) (U : Type) [Fintype U] :
    MarkKind k m U ↪ Fin (Fintype.card (Var k m U)) where
  toFun z := encode k m U (z.elim (fun v => pick v.1 v.2) signal)
  inj' := by
    intro z z' eq
    have same := (encode k m U).injective eq
    rcases z with ⟨i,a⟩ | e <;> rcases z' with ⟨j,b⟩ | e' <;> simp_all [pick, signal]

abbrev PickTestBoard (pairs : TestPairs k m U) (h : ℕ) :=
  MarkedSourceBoard (formula pairs) (pickTestVariable k m U) h

private theorem source_satisfies_pick_test_fill (pairs : TestPairs k m U) (choice : Fin k → Fin m) :
    Satisfies (fill pairs choice ∘ (encode k m U).symm) (sourceCNF (formula pairs)) := by
  apply (source_holds_iff pairs _).mpr
  refine (holds_iff_fill pairs _).mpr ⟨choice, funext fun v => ?_⟩
  simp

theorem pick_test_board (pairs : TestPairs k m U) (kPos : 0 < k) (mPos : 0 < m) (h : ℕ) (hTwo : 2 ≤ h) :
    Nonempty (PickTestBoard pairs h) := by
  have positive : 0 < Fintype.card (Var k m U) := by
    rw [variable_count]
    omega
  exact marked_source_board (formula pairs) (pickTestVariable k m U) positive
    ⟨_, source_satisfies_pick_test_fill pairs (fun _ => ⟨0,mPos⟩)⟩ h hTwo

variable {pairs : TestPairs k m U}

theorem pick_test_lower (M : PickTestBoard pairs h) :
    2*k*m+k+Fintype.card U ≤ M.board.card := by
  simpa only [variable_count] using M.lower

theorem pick_test_size (M : PickTestBoard pairs h) :
    M.board.card ≤ 294*2^h*(11*k*m+3*k+8*Fintype.card U) := by
  simpa only [slot_count pairs] using M.size

theorem pick_test_reads (M : PickTestBoard pairs h) (b : ↥M.board → Bool)
    (valid : Satisfies b (perfectCNF M.board)) :
    ∃ choice : Fin k → Fin m,
      (∀ i a, b (M.mark (.inl (i,a))) = decide (a = choice i)) ∧
      (∀ e, b (M.mark (.inr e)) = fill pairs choice (signal e)) := by
  obtain ⟨α, sat, reads⟩ := M.reads b valid
  obtain ⟨choice, filled⟩ := (holds_iff_fill pairs _).mp ((source_holds_iff pairs α).mp sat)
  refine ⟨choice, ?_, ?_⟩
  · intro i a
    exact (reads (.inl (i,a))).trans (congrFun filled (pick i a))
  · intro e
    exact (reads (.inr e)).trans (congrFun filled (signal e))

theorem pick_test_lifts (M : PickTestBoard pairs h) (choice : Fin k → Fin m) :
    ∃ b : ↥M.board → Bool, Satisfies b (perfectCNF M.board) ∧
      (∀ i a, b (M.mark (.inl (i,a))) = decide (a = choice i)) ∧
      (∀ e, b (M.mark (.inr e)) = fill pairs choice (signal e)) := by
  let α := fill pairs choice ∘ (encode k m U).symm
  obtain ⟨b, valid, reads⟩ := M.lifts α (source_satisfies_pick_test_fill pairs choice)
  have filled (z : Var k m U) : α (encode k m U z) = fill pairs choice z := by simp [α]
  refine ⟨b, valid, ?_, ?_⟩
  · intro i a
    exact (reads (.inl (i,a))).trans (filled (pick i a))
  · intro e
    exact (reads (.inr e)).trans (filled (signal e))

end PEqualNP.SparsePartite
