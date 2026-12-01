import WitnessMaskedSeparator
import ZeroSinkCut

namespace PEqualNP.ResolutionCover.SliceComparator.MaskedGraphCut

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {n a r s : ℕ}

abbrev dataAuxIndex (n a : ℕ) : Fin n ⊕ Fin a ≃ Fin (n + a) := finSumFinEquiv

def pack (y : LayeredWord n) (aux : LayeredWord a) : LayeredWord (n + a) :=
  Sum.elim y aux ∘ (dataAuxIndex n a).symm

def data (X : LayeredWord (n + a)) : LayeredWord n := X ∘ dataAuxIndex n a ∘ Sum.inl

def auxiliary (X : LayeredWord (n + a)) : LayeredWord a := X ∘ dataAuxIndex n a ∘ Sum.inr

@[simp] theorem data_pack (y : LayeredWord n) (aux : LayeredWord a) : data (pack y aux) = y := by
  funext i
  simp [data, pack]

@[simp] theorem auxiliary_pack (y : LayeredWord n) (aux : LayeredWord a) :
    auxiliary (pack y aux) = aux := by
  funext i
  simp [auxiliary, pack]

variable (V : FiniteVerifier n r) (D : LayeredWord a → LayeredWord r)

/-- The middle state supplies both the datum and the decoder input. -/
def maskedVerifier : FiniteVerifier (n + a) (n + a) :=
  fun Y _ => V (data Y) (D (auxiliary Y))

abbrev graph : LayeredCutGraph (n + a) 2 := ZeroSinkCut.graph (maskedVerifier V D)

theorem safe_iff : ¬ (graph V D).HasFullPath ↔ V (fun _ => false) (D (fun _ => false)) = false := by
  rw [ZeroSinkCut.safe_iff]
  exact ⟨fun all => all (fun _ => false), fun zero _ => zero⟩

theorem graph_safe (noZero : ∀ w, V (fun _ => false) w = false) : ¬ (graph V D).HasFullPath :=
  (safe_iff V D).mpr (noZero _)

private theorem compiledSeparator_iff :
    (∃ F, Cb (Fin (n + a)) s F ∧ ZeroSinkCut.Separates (maskedVerifier V D) F) ↔
      ∃ F, Cb (Fin n ⊕ Fin a) s F ∧ WitnessMaskedSeparator.Separates V D F := by
  constructor
  · rintro ⟨F, compiled, zero, accepts⟩
    let unpack (X : Fin n ⊕ Fin a → Bool) : LayeredWord (n + a) :=
      X ∘ (dataAuxIndex n a).symm
    refine ⟨fun X => F (unpack X), Cmp.sel (dataAuxIndex n a).symm compiled, zero, ?_⟩
    intro X verified
    have dataEq : data (unpack X) = X ∘ Sum.inl := by funext i; simp [data, unpack]
    have auxEq : auxiliary (unpack X) = X ∘ Sum.inr := by funext i; simp [auxiliary, unpack]
    apply accepts (unpack X) (fun _ => false)
    simpa only [maskedVerifier, dataEq, auxEq] using verified
  · rintro ⟨F, compiled, zero, accepts⟩
    exact ⟨fun Y => F (Y ∘ dataAuxIndex n a), Cmp.sel (dataAuxIndex n a) compiled,
      zero, fun Y _ verified => accepts (Y ∘ dataAuxIndex n a) verified⟩

/-- With masking against at most s+1 auxiliary reads, the cut budget is exactly the
budget of an OR on a hitting set of data coordinates. -/
theorem compiledCut_iff_hitting_set (positive : 1 ≤ s)
    (masks : ∀ T : Finset (Fin a), T.card ≤ s + 1 → ∀ w : LayeredWord r,
      ∃ aux : LayeredWord a, D aux = w ∧ ∀ j ∈ T, aux j = false) :
    (∃ c, LayeredGraphCut (graph V D) c ∧ ∀ i, Cb (Fin (n + a)) s (c i)) ↔
      ∃ A : Finset (Fin n), A.card ≤ s + 1 ∧ WitnessMaskedSeparator.Hits V A :=
  (ZeroSinkCut.compiledCut_iff (maskedVerifier V D) positive).trans
    ((compiledSeparator_iff V D).trans (WitnessMaskedSeparator.exists_cb_separator_iff_hitting_set
      (V := V) (D := D) positive masks))

theorem cb_maskedVerifier {g d : ℕ} (compiled : Cb (Fin n ⊕ Fin r) g (verifierCircuit V))
    (decoder : Cmp (Fin a) (Fin r) d D) :
    Cb (Fin (n + a) ⊕ Fin (n + a)) (d + g) (verifierCircuit (maskedVerifier V D)) := by
  let Ports := Fin (n + a) ⊕ Fin (n + a)
  have reads : Cmp Ports (Fin n) 0 (fun X => data (X ∘ Sum.inl)) :=
    Cmp.wire (fun i => Sum.inl (dataAuxIndex n a (.inl i)))
  have decoded : Cmp Ports (Fin r) d (fun X => D (auxiliary (X ∘ Sum.inl))) :=
    Cmp.sel (fun j => Sum.inl (dataAuxIndex n a (.inr j))) decoder
  apply ((Cb.comp (reads.pair decoded) compiled).mono (S' := d + g) (by simp)).congr
  intro X
  simp [verifierCircuit, maskedVerifier, Function.comp_def]

theorem cb_graph_edge_zero {g d : ℕ} (compiled : Cb (Fin n ⊕ Fin r) g (verifierCircuit V))
    (decoder : Cmp (Fin a) (Fin r) d D) :
    Cb (Fin (n + a) ⊕ Fin (n + a)) (d + g)
      (fun X => (graph V D).edge 0 (X ∘ Sum.inl) (X ∘ Sum.inr)) :=
  ZeroSinkCut.cb_edge_zero (maskedVerifier V D) (cb_maskedVerifier V D compiled decoder)

end PEqualNP.ResolutionCover.SliceComparator.MaskedGraphCut
