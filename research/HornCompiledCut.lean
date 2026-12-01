import HornPriorityCut
import HornRankList
import CbEssentialSupport

namespace PEqualNP.ResolutionCover.SliceComparator.HornCut.Blocks

open PEqualNP.Outside.L_lib_823 (Cb)

variable {I : Type} {m L : ℕ} (A : Blocks I m L)
variable (visible : Interface m L) (D : Refutation (A.splitRules visible))

private theorem seen_port_injective (i : Fin (L+1)) :
    ∀ p q, seenAt visible i p → seenAt visible i q → p.1.2 = q.1.2 → p = q := by
  intro p q hp hq equal
  exact Prod.ext (Prod.ext (hp.1.trans hq.1.symm) equal) (hp.2.2.trans hq.2.2.symm)

/-- One test per visible derived input, with the producer's side as its label. -/
noncomputable def priorityTests (i : Fin (L+1)) : List (Fin m × Bool) :=
  D.rankedTests (seenAt visible i) (fun p => p.1.2) (fun r => decide (i.val < (A.event r).val))

theorem priority_eq_evaluate (i : Fin (L+1)) (x : LayeredWord m) :
    A.priority visible D i x =
      DecisionList.evaluate (A.priorityTests visible D i)
        (decide (i.val < (A.event D.last).val)) x := by
  exact (D.evaluate_rankedTests (seenAt visible i) (fun p => p.1.2)
    (fun r => decide (i.val < (A.event r).val)) x).symm

theorem priorityTests_length_le (i : Fin (L+1)) :
    (A.priorityTests visible D i).length ≤ (visible i).card :=
  D.rankedTests_length_le _ _ _ _ (fun _ h => h.2.1) (seen_port_injective visible i)

theorem priorityTests_ports_nodup (i : Fin (L+1)) :
    ((A.priorityTests visible D i).map Prod.fst).Nodup :=
  D.rankedTests_ports_nodup _ _ _ (seen_port_injective visible i)

theorem cb_priority (i : Fin (L+1)) :
    Cb (Fin m) (2 * ((visible i).card - 1) + 1) (A.priority visible D i) := by
  have cap := A.priorityTests_length_le visible D i
  have fit := DecisionList.cb_evaluate (A.priorityTests visible D i)
    (decide (i.val < (A.event D.last).val))
  exact (fit.mono (by omega)).congr (fun x => (A.priority_eq_evaluate visible D i x).symm)

/-- Safety gives a coherent read-once priority circuit at every layer. -/
theorem safe_compiled_priority_cut (safe : ¬ A.graph.HasFullPath) :
    ∃ D : Refutation (A.splitRules (fun _ => Finset.univ)),
      LayeredGraphCut A.graph (A.priority (fun _ => Finset.univ) D) ∧
      ∀ i, Cb (Fin m) (2 * (m - 1) + 1) (A.priority (fun _ => Finset.univ) D i) := by
  have supported : CutInterfaceAbstraction.Supported (fun _ => Finset.univ) A.graph.reachableCut := by
    intro i x y agree
    rw [show x = y from funext fun j => agree j (Finset.mem_univ j)]
  obtain ⟨cert, valid, _⟩ := A.exists_priority_cut_of_supported (visible := fun _ => Finset.univ)
    (A.graph.reachableCut_valid safe) supported
  refine ⟨cert, valid, fun i => ?_⟩
  simpa only [Finset.card_univ, Fintype.card_fin] using
    A.cb_priority (fun _ => Finset.univ) cert i

theorem compiled_cut_replacement {s : ℕ} {c : Fin (L+1) → LayeredWord m → Bool}
    (valid : LayeredGraphCut A.graph c) (compiled : ∀ i, Cb (Fin m) s (c i)) :
    ∃ (visible : Interface m L) (D : Refutation (A.splitRules visible)),
      LayeredGraphCut A.graph (A.priority visible D) ∧
      CutInterfaceAbstraction.Supported visible (A.priority visible D) ∧
      (∀ i, (visible i).card ≤ s+1) ∧
      ∀ i, Cb (Fin m) (2*s+1) (A.priority visible D i) := by
  classical
  have support (i : Fin (L+1)) : ∃ S : Finset (Fin m), S.card ≤ s+1 ∧
      ∀ x y, CutInterfaceAbstraction.Agree S x y → c i x = c i y :=
    cb_essential_support (compiled i)
  choose reads count depends using support
  obtain ⟨cert, coherent, supported⟩ := A.exists_priority_cut_of_supported (visible := reads) valid depends
  refine ⟨reads, cert, coherent, supported, count, fun i => ?_⟩
  have cap := count i
  exact (A.cb_priority reads cert i).mono (by omega)

end PEqualNP.ResolutionCover.SliceComparator.HornCut.Blocks
