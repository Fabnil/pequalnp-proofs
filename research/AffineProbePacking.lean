import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace PEqualNP.CircuitLowerBounds.AffineProbePacking

open Module

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

def probeSpan (W : I → Submodule K V) : List I → Submodule K V
  | [] => ⊥
  | i :: rest => W i ⊔ probeSpan W rest

def IsPacking (W : I → Submodule K V) : List I → Prop
  | [] => True
  | i :: rest => Disjoint (W i) (probeSpan W rest) ∧ IsPacking W rest

theorem le_probeSpan (W : I → Submodule K V) {is : List I} {i : I} (hi : i ∈ is) :
    W i ≤ probeSpan W is := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_sup_left
    · exact (ih hi).trans le_sup_right

theorem finrank_probeSpan [FiniteDimensional K V] (W : I → Submodule K V)
    {is : List I} (h : IsPacking W is) :
    finrank K (probeSpan W is) = (is.map (fun i => finrank K (W i))).sum := by
  induction is with
  | nil =>
    change finrank K (⊥ : Submodule K V) = 0
    exact finrank_bot K V
  | cons i is ih =>
    obtain ⟨hd, hp⟩ := h
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W i) (probeSpan W is)
    rw [hd.eq_bot, finrank_bot, add_zero, ih hp] at hadd
    exact hadd

private theorem exists_maximal_pack (W : I → Submodule K V) (s : Finset I) :
    ∃ is : List I, is.Nodup ∧ (∀ i ∈ is, i ∈ s) ∧ IsPacking W is ∧
      ∀ i ∈ s, W i ≠ ⊥ → ¬ Disjoint (W i) (probeSpan W is) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], List.nodup_nil, by simp, trivial, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨is, hn, hm, hp, hmax⟩ := ih
    by_cases hadd : W i ≠ ⊥ ∧ Disjoint (W i) (probeSpan W is)
    · refine ⟨i :: is, List.nodup_cons.mpr ⟨fun h => hi (hm i h), hn⟩, ?_,
        ⟨hadd.2, hp⟩, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hm j hj)
      · intro j hj hnz hd
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hnz (by simpa only [inf_idem] using (hd.mono_right le_sup_left).eq_bot)
        · exact hmax j hj hnz (hd.mono_right le_sup_right)
    · refine ⟨is, hn, fun j hj => Finset.mem_insert_of_mem (hm j hj), hp, ?_⟩
      intro j hj hnz hd
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hadd ⟨hnz, hd⟩
      · exact hmax j hj hnz hd

/-- A maximal independently observable collection of probe spaces has a span
    of additive rank. Quotienting by it decreases every positive input rank. -/
theorem exists_rank_reducing_pack [FiniteDimensional K V]
    (W : I → Submodule K V) (s : Finset I) (r : ℕ) (hr : ∀ i ∈ s, finrank K (W i) ≤ r) :
    ∃ is : List I, is.Nodup ∧ (∀ i ∈ is, i ∈ s) ∧ IsPacking W is ∧
      finrank K (probeSpan W is) ≤ r * is.length ∧
      ∀ i ∈ s, W i = ⊥ ∨
        finrank K ((W i).map (probeSpan W is).mkQ) < finrank K (W i) := by
  obtain ⟨is, hn, hm, hp, hmax⟩ := exists_maximal_pack W s
  refine ⟨is, hn, hm, hp, ?_, ?_⟩
  · rw [finrank_probeSpan W hp]
    clear hmax hp hn
    induction is with
    | nil => simp
    | cons j is ih =>
      have htail := ih (fun i hi => hm i (List.mem_cons_of_mem _ hi))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      have hj := hr j (hm j List.mem_cons_self)
      omega
  · intro i hi
    by_cases hb : W i = ⊥
    · exact Or.inl hb
    · refine Or.inr (lt_of_not_ge fun h => hmax i hi hb ?_)
      simpa only [Submodule.ker_mkQ] using
        (Submodule.disjoint_ker_of_finrank_le (probeSpan W is).mkQ h)

open LinearMap in
/-- Every tuple of readings on a packed family is realized by one functional.
    Finite uniform functionals therefore give independent uniform readings. -/
theorem exists_functional_for_pack (W : I → Submodule K V)
    {is : List I} (h : IsPacking W is) (reply : ∀ i, Module.Dual K (W i)) :
    ∃ f : Module.Dual K V, ∀ i ∈ is, (W i).dualRestrict f = reply i := by
  induction is with
  | nil => exact ⟨0, by simp⟩
  | cons i is ih =>
    obtain ⟨hd, hp⟩ := h
    obtain ⟨old, hold⟩ := ih hp
    let U := probeSpan W is
    let addBlocks : (W i × U) →ₗ[K] V := (W i).subtype.coprod U.subtype
    have hinj : Function.Injective addBlocks := by
      apply ker_eq_bot.mp
      have hrange : Disjoint (range (W i).subtype) (range U.subtype) := by
        simpa only [Submodule.range_subtype] using hd
      simp [addBlocks, ker_coprod_of_disjoint_range _ _ hrange]
    obtain ⟨f, hf⟩ := dualMap_surjective_of_injective hinj
      ((reply i).coprod (U.dualRestrict old))
    refine ⟨f, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · ext w
      have value := LinearMap.congr_fun hf (w, 0)
      simpa [addBlocks, Submodule.dualRestrict] using value
    · ext w
      let w' : U := ⟨(w : V), le_probeSpan W hj w.property⟩
      have value := LinearMap.congr_fun hf (0, w')
      have agreed := LinearMap.congr_fun (hold j hj) w
      change old (w : V) = (reply j) w at agreed
      exact (show f (w : V) = old (w : V) by
        simpa [addBlocks, Submodule.dualRestrict, w'] using value).trans agreed

end PEqualNP.CircuitLowerBounds.AffineProbePacking
