import WitnessMaskedSeparator
import ZeroSinkCut

namespace PEqualNP.ResolutionCover.SliceComparator.UpwardZeroSinkCut

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open WitnessMaskedSeparator (Hits)

variable {n s : ℕ}

/-- Close the positive support upwards in the middle state. -/
noncomputable def upward (V : FiniteVerifier n n) : FiniteVerifier n n :=
  fun y _ => by
    classical
    exact decide (∃ x w : LayeredWord n, x ≤ y ∧ V x w = true)

theorem upward_true_iff (V : FiniteVerifier n n) (y u : LayeredWord n) :
    upward V y u = true ↔ ∃ x w : LayeredWord n, x ≤ y ∧ V x w = true := by
  simp [upward]

theorem hits_upward_iff (V : FiniteVerifier n n) (A : Finset (Fin n)) :
    Hits (upward V) A ↔ Hits V A := by
  constructor
  · intro hit x w yes
    exact hit x w ((upward_true_iff V x w).mpr ⟨x,w,le_rfl,yes⟩)
  · intro hit y u yes
    obtain ⟨x,w,below,accepts⟩ := (upward_true_iff V y u).mp yes
    obtain ⟨i,inA,on⟩ := hit x w accepts
    exact ⟨i,inA,(Bool.le_iff_imp.mp (below i)) on⟩

private theorem hitting_set_of_separator {V : FiniteVerifier n n} {S : LayeredWord n → Bool}
    (compiled : Cb (Fin n) s S) (separates : ZeroSinkCut.Separates V S) :
    ∃ A : Finset (Fin n), A.card ≤ s+1 ∧ Hits V A := by
  classical
  obtain ⟨A, small, depends⟩ := cb_essential_support compiled
  refine ⟨A,small,?_⟩
  intro y w accepted
  by_contra misses
  have agree (i : Fin n) (inA : i ∈ A) : y i = ZeroSinkCut.zeroWord i := by
    exact Bool.eq_false_of_not_eq_true fun on => misses ⟨i,inA,on⟩
  have allFalse := (depends y ZeroSinkCut.zeroWord agree).trans separates.1
  exact Bool.false_ne_true (allFalse.symm.trans (separates.2 y w accepted))

private theorem separator_of_hitting_set {V : FiniteVerifier n n} (positive : 1 ≤ s)
    {A : Finset (Fin n)} (small : A.card ≤ s+1) (hits : Hits V A) :
    ∃ S, Cb (Fin n) s S ∧ ZeroSinkCut.Separates V S := by
  classical
  let wire : Fin n ⊕ Empty → Fin n := Sum.elim id Empty.elim
  let S (y : LayeredWord n) := WitnessMaskedSeparator.dataDisjunction A (y ∘ wire)
  have on_iff (y : LayeredWord n) : S y = true ↔ ∃ i ∈ A, y i = true := by
    simp only [S, WitnessMaskedSeparator.dataDisjunction, Function.comp_apply, wire,
      Sum.elim_inl, id_eq]
    let d : Decidable (∃ i ∈ A, y i = true) :=
      Finset.decidableExistsAndFinsetCoe (s := A) (p := fun i => y i = true)
    exact ⟨fun yes => @of_decide_eq_true _ d yes, fun yes => @decide_eq_true _ d yes⟩
  refine ⟨S,?_,⟨?_,fun y w accepted => (on_iff y).mpr (hits y w accepted)⟩⟩
  · by_cases present : A.Nonempty
    · exact (Cmp.sel wire (WitnessMaskedSeparator.cb_dataDisjunction present)).mono (by omega)
    · have empty := Finset.not_nonempty_iff_eq_empty.mp present
      apply ((Cb.const false).mono positive).congr
      intro y
      apply (Bool.eq_false_of_not_eq_true _).symm
      simpa [empty] using on_iff y
  · exact Bool.eq_false_of_not_eq_true fun yes => by
      simpa using (on_iff ZeroSinkCut.zeroWord).mp yes

theorem compiled_cut_iff_hitting_set (V : FiniteVerifier n n) (positive : 1 ≤ s) :
    (∃ c, LayeredGraphCut (ZeroSinkCut.graph V) c ∧ ∀ i, Cb (Fin n) s (c i)) ↔
      ∃ A : Finset (Fin n), A.card ≤ s+1 ∧ Hits V A := by
  rw [ZeroSinkCut.compiledCut_iff V positive]
  exact ⟨fun ⟨_,fit,sep⟩ => hitting_set_of_separator fit sep,
    fun ⟨_,small,hits⟩ => separator_of_hitting_set positive small hits⟩

/-- Closing the positive support upwards preserves every budget s ≥ 1. -/
theorem compiled_cut_upward_iff (V : FiniteVerifier n n) (positive : 1 ≤ s) :
    (∃ c, LayeredGraphCut (ZeroSinkCut.graph (upward V)) c ∧ ∀ i, Cb (Fin n) s (c i)) ↔
      (∃ c, LayeredGraphCut (ZeroSinkCut.graph V) c ∧ ∀ i, Cb (Fin n) s (c i)) := by
  rw [compiled_cut_iff_hitting_set _ positive, compiled_cut_iff_hitting_set _ positive]
  exact ⟨fun ⟨A, small, hit⟩ => ⟨A,small,(hits_upward_iff V A).mp hit⟩,
    fun ⟨A, small, hit⟩ => ⟨A,small,(hits_upward_iff V A).mpr hit⟩⟩

theorem safe_upward_iff (V : FiniteVerifier n n) :
    ¬ (ZeroSinkCut.graph (upward V)).HasFullPath ↔ ¬ (ZeroSinkCut.graph V).HasFullPath := by
  rw [ZeroSinkCut.safe_iff, ZeroSinkCut.safe_iff]
  constructor
  · intro noZero w
    apply Bool.eq_false_of_not_eq_true
    intro accepted
    have above := (upward_true_iff V ZeroSinkCut.zeroWord w).mpr
      ⟨ZeroSinkCut.zeroWord,w,le_rfl,accepted⟩
    exact Bool.false_ne_true ((noZero w).symm.trans above)
  · intro noZero u
    apply Bool.eq_false_of_not_eq_true
    intro accepted
    obtain ⟨x,w,below,good⟩ := (upward_true_iff V ZeroSinkCut.zeroWord u).mp accepted
    have zero : x = ZeroSinkCut.zeroWord :=
      funext fun i => Bool.eq_false_of_not_eq_true fun on =>
        Bool.false_ne_true ((Bool.le_iff_imp.mp (below i)) on)
    rw [zero, noZero w] at good
    exact Bool.false_ne_true good

end PEqualNP.ResolutionCover.SliceComparator.UpwardZeroSinkCut
