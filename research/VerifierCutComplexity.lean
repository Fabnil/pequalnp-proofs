import TwoEdgeVerifierCut

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

/-- A bound for each layer of a cut, charged for the state width, endpoint
circuits and the sum of the uniform edge budgets. -/
def HasLayeredGraphCutBudget (L : ℕ) (bound : ℕ → ℕ) : Prop :=
  ∀ {m g h e : ℕ} {G : LayeredCutGraph m L},
    Cb (Fin m) g G.start →
    Cb (Fin m) h G.finish →
    (∀ i, Cb (Fin m ⊕ Fin m) e
      (fun x => G.edge i (x ∘ Sum.inl) (x ∘ Sum.inr))) →
    ¬ G.HasFullPath →
    ∃ c, LayeredGraphCut G c ∧ ∀ i, Cb (Fin m) (bound (m+g+h+L*e)) (c i)

/-- Two edges suffice to transfer a cut circuit bound to disjoint verifiers. -/
theorem hasVerifierSeparatorBudget_of_twoEdgeCutBudget {bound : ℕ → ℕ}
    (mono : Monotone bound) (oracle : HasLayeredGraphCutBudget 2 bound) :
    HasVerifierSeparatorBudget (fun u => bound (13*u+6)+1) := by
  intro m a b g h U V left right disjoint
  obtain ⟨c, cut, compiled⟩ := oracle (TwoEdgeVerifierCut.cb_graph_start U V)
    (TwoEdgeVerifierCut.cb_graph_finish U V) (TwoEdgeVerifierCut.cb_graph_edge U V left right)
    ((TwoEdgeVerifierCut.safe_iff_disjoint U V).mpr disjoint)
  obtain ⟨s, separates, small⟩ := TwoEdgeVerifierCut.compiled_cut_into_separator U V cut (compiled 1)
  have size : TwoEdgeVerifierCut.width m a b + 1+1+2*TwoEdgeVerifierCut.edgeBudget m g h ≤
      13*(m+a+b+g+h)+6 := by
    have witnessCap : max g h ≤ g+h := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    unfold TwoEdgeVerifierCut.width TwoEdgeVerifierCut.edgeBudget
    omega
  exact ⟨s, separates, small.mono (Nat.add_le_add_right (mono size) 1)⟩

end PEqualNP.ResolutionCover.SliceComparator
