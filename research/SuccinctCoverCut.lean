import MaskedGraphCut

namespace PEqualNP.ResolutionCover.SliceComparator.SuccinctCoverCut

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open WitnessMaskedSeparator (Hits)

variable {m n a g d s : ℕ}

def Covers (membership : LayeredWord n → LayeredWord m) (chosen : Finset (Fin m)) : Prop :=
  ∀ w, ∃ i ∈ chosen, membership w i = true

/-- The positive word is the incidence vector of one universe element. -/
noncomputable def incidenceVerifier (membership : LayeredWord n → LayeredWord m) :
    FiniteVerifier m n := by
  classical
  exact fun y w => decide (y = membership w)

theorem hits_incidence_iff (membership : LayeredWord n → LayeredWord m) (A : Finset (Fin m)) :
    Hits (incidenceVerifier membership) A ↔ Covers membership A := by
  constructor
  · intro hits w
    exact hits (membership w) w (by simp [incidenceVerifier])
  · intro cover y w valid
    simp only [incidenceVerifier,decide_eq_true_eq] at valid
    rw [valid]
    exact cover w

noncomputable def graph (membership : LayeredWord n → LayeredWord m)
    (decoder : LayeredWord a → LayeredWord n) : LayeredCutGraph (m+a) 2 :=
  MaskedGraphCut.graph (incidenceVerifier membership) decoder

theorem cover_graph_safe (membership : LayeredWord n → LayeredWord m)
    (decoder : LayeredWord a → LayeredWord n) (coverAll : Covers membership Finset.univ) :
    ¬ (graph membership decoder).HasFullPath := by
  apply MaskedGraphCut.graph_safe
  intro w
  apply Bool.eq_false_of_not_eq_true
  intro equal
  simp only [incidenceVerifier,decide_eq_true_eq] at equal
  obtain ⟨i,_,on⟩ := coverAll w
  rw [← equal] at on
  contradiction

/-- A cover of size s+1 and a coherent cut of per-layer size s are
equivalent under masking of any s+1 auxiliary wires. -/
theorem compiled_cover_cut_iff (membership : LayeredWord n → LayeredWord m)
    (decoder : LayeredWord a → LayeredWord n) (budget : 1 ≤ s)
    (masks : ∀ T : Finset (Fin a), T.card ≤ s+1 → ∀ w : LayeredWord n,
      ∃ aux : LayeredWord a, decoder aux = w ∧ ∀ j ∈ T, aux j = false) :
    (∃ c, LayeredGraphCut (graph membership decoder) c ∧
      ∀ i, Cb (Fin (m+a)) s (c i)) ↔
      ∃ A : Finset (Fin m), A.card ≤ s+1 ∧ Covers membership A := by
  rw [graph, MaskedGraphCut.compiledCut_iff_hitting_set _ _ budget masks]
  simp only [hits_incidence_iff]

private abbrev Tape (m n : ℕ) := (Fin m ⊕ Fin n) ⊕ Fin m

theorem cb_incidenceVerifier {membership : LayeredWord n → LayeredWord m}
    (computed : Cmp (Fin n) (Fin m) g membership) :
    Cb (Fin m ⊕ Fin n) (g+6*m+1) (verifierCircuit (incidenceVerifier membership)) := by
  let same (i : Fin m) (Y : Tape m n → Bool) : Bool :=
    !(xor (Y (.inl (.inl i))) (Y (.inr i)))
  have bit (i : Fin m) : Cb (Tape m n) 5 (same i) :=
    ((Cb.var (ι:=Tape m n) (.inl (.inl i))).xor (Cb.var (ι:=Tape m n) (.inr i))).not
  have joined := Cb.bigAnd bit
  rw [Fintype.card_fin] at joined
  have wires := (Cmp.sel (ι := Fin m ⊕ Fin n) Sum.inr computed).keep
  have size : g+(m*(5+1)+1) ≤ g+6*m+1 := by omega
  apply ((Cb.comp wires joined).mono size).congr
  intro X
  have equalBit (a b : Bool) : (!(xor a b)) = true ↔ a = b := by
    cases a <;> cases b <;> decide
  apply Bool.eq_iff_iff.mpr
  simp only [same,Sum.elim_inl,Sum.elim_inr,equalBit,verifierCircuit,incidenceVerifier,decide_eq_true_eq]
  exact funext_iff.symm

theorem cb_cover_graph_edge_zero {membership : LayeredWord n → LayeredWord m}
    {decoder : LayeredWord a → LayeredWord n}
    (computed : Cmp (Fin n) (Fin m) g membership) (decode : Cmp (Fin a) (Fin n) d decoder) :
    Cb (Fin (m+a) ⊕ Fin (m+a)) (d+(g+6*m+1))
      (fun X => (graph membership decoder).edge 0 (X ∘ Sum.inl) (X ∘ Sum.inr)) :=
  MaskedGraphCut.cb_graph_edge_zero _ _ (cb_incidenceVerifier computed) decode

end PEqualNP.ResolutionCover.SliceComparator.SuccinctCoverCut
