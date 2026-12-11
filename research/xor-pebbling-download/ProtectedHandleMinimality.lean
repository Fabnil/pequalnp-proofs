import Mathlib

namespace ProtectedHandleMinimality

variable {I : Type*} [DecidableEq I]

/-- `joined T i` means that the two directions of retained handle `i` lie in one
boundary component using handle set `T`. The hypotheses isolate the two changes
to boundary components under a single deletion and a split followed by a join. -/
theorem keep_at_most_two_extra (active mandatory : Finset I)
    (joined : Finset I → I → Prop) (sub : mandatory ⊆ active)
    (initial : ∃ i ∈ active, joined active i)
    (delete_separate : ∀ (T : Finset I) (e i : I), e ∈ T → i ∈ T → e ≠ i →
      ¬joined T e → joined T i → joined (T.erase e) i)
    (delete_split_join : ∀ (T : Finset I) (e f i : I),
      e ∈ T → f ∈ T → i ∈ T → e ≠ f → e ≠ i → f ≠ i →
      joined T e → joined T f → joined T i → ¬joined (T.erase e) f →
      joined ((T.erase e).erase f) i) :
    ∃ T ⊆ active, mandatory ⊆ T ∧ T.card ≤ mandatory.card + 2 ∧ ∃ i ∈ T, joined T i := by
  classical
  let candidates := active.powerset.filter fun T => mandatory ⊆ T ∧ ∃ i ∈ T, joined T i
  have nonempty : candidates.Nonempty :=
    ⟨active, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, sub, initial⟩⟩
  obtain ⟨T, hT, minimal⟩ := candidates.exists_min_image Finset.card nonempty
  obtain ⟨hT', keep, witness⟩ := Finset.mem_filter.mp hT
  have inside : T ⊆ active := Finset.mem_powerset.mp hT'
  have cannot (U : Finset I) (hUT : U ⊆ T) (small : U.card < T.card)
      (keepU : mandatory ⊆ U) (hw : ∃ i ∈ U, joined U i) : False :=
    (not_lt_of_ge (minimal U (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hUT.trans inside), keepU, hw⟩))) small
  have stays {U : Finset I} (hU : mandatory ⊆ U) {e : I} (free : e ∉ mandatory) :
      mandatory ⊆ U.erase e := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact free hx, hU hx⟩
  have allOptional {e : I} (he : e ∈ T) (free : e ∉ mandatory) : joined T e := by
    by_contra separate
    obtain ⟨i, hi, joinedI⟩ := witness
    have different : e ≠ i := by rintro rfl; exact separate joinedI
    exact cannot (T.erase e) (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem he) (stays keep free)
      ⟨i, Finset.mem_erase.mpr ⟨different.symm, hi⟩, delete_separate T e i he hi different separate joinedI⟩
  refine ⟨T, inside, keep, ?_, witness⟩
  by_contra excess
  have many : 2 < (T \ mandatory).card := by
    have count := Finset.card_sdiff_add_card_eq_card keep
    omega
  obtain ⟨e, he, f, hf, i, hi, ef, ei, fi⟩ := Finset.two_lt_card.mp many
  obtain ⟨eT, eFree⟩ := Finset.mem_sdiff.mp he
  obtain ⟨fT, fFree⟩ := Finset.mem_sdiff.mp hf
  obtain ⟨iT, iFree⟩ := Finset.mem_sdiff.mp hi
  have fLeft : f ∈ T.erase e := Finset.mem_erase.mpr ⟨ef.symm, fT⟩
  have iLeft : i ∈ T.erase e := Finset.mem_erase.mpr ⟨ei.symm, iT⟩
  have firstCan't : ¬joined (T.erase e) f := by
    intro h
    exact cannot (T.erase e) (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem eT)
      (stays keep eFree) ⟨f, fLeft, h⟩
  exact cannot ((T.erase e).erase f) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    ((Finset.card_erase_lt_of_mem fLeft).trans (Finset.card_erase_lt_of_mem eT))
    (stays (stays keep eFree) fFree)
    ⟨i, Finset.mem_erase.mpr ⟨fi.symm, iLeft⟩,
      delete_split_join T e f i eT fT iT ef ei fi (allOptional eT eFree) (allOptional fT fFree)
        (allOptional iT iFree) firstCan't⟩

end ProtectedHandleMinimality

#print axioms ProtectedHandleMinimality.keep_at_most_two_extra
