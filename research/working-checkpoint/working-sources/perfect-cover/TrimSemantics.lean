import TrimAxioms
import HighGirthResolutionTripleCover

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_meta_61145 (NoShort)

private def candidates (B : Finset Triple) (p : Fin 3 × Nat) : Finset {t // t ∈ B} :=
  Finset.univ.filter (fun t : {t // t ∈ B} => t.val p.1 = p.2)

private noncomputable def extendFlags (B : Finset Triple) (need : Fin 3 × Nat → Prop)
    (f : {t // t ∈ trimBoard B need} → Bool) (t : {t // t ∈ B}) : Bool := by
  classical
  exact if kept : t.val ∈ trimBoard B need then f ⟨t.val,kept⟩ else false

private theorem extend_on_trim (B : Finset Triple) (need : Fin 3 × Nat → Prop)
    (f : {t // t ∈ trimBoard B need} → Bool) (t : {t // t ∈ trimBoard B need}) :
    extendFlags B need f (embedRow B need t) = f t := by
  unfold extendFlags
  have present : (embedRow B need t).val ∈ trimBoard B need := t.property
  rw [dite_eq_left present]
  exact congrArg f (Subtype.ext (embedRow_val B need t))

private theorem count_extend (B : Finset Triple) (need : Fin 3 × Nat → Prop)
    (f : {t // t ∈ trimBoard B need} → Bool) (p : Fin 3 × Nat) :
    ((candidates B p).filter (fun t => extendFlags B need f t = true)).card =
      ((candidates (trimBoard B need) p).filter (fun t => f t = true)).card := by
  classical
  have mapped :
      (candidates B p).filter (fun t => extendFlags B need f t = true) =
        ((candidates (trimBoard B need) p).filter (fun t => f t = true)).map (embedRow B need) := by
    ext t
    simp only [Finset.mem_filter, candidates, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨label,selected⟩
      by_cases keep : t.val ∈ trimBoard B need
      · let r : {x // x ∈ trimBoard B need} := ⟨t.val,keep⟩
        have same : embedRow B need r = t := Subtype.ext rfl
        refine ⟨r,⟨label,?_⟩,same⟩
        rwa [← extend_on_trim B need f r, same]
      · have excluded : extendFlags B need f t = false := by simp [extendFlags,keep]
        rw [excluded] at selected
        cases selected
    · rintro ⟨u,⟨label,selected⟩,rfl⟩
      exact ⟨label,(extend_on_trim B need f u).trans selected⟩
  rw [mapped,Finset.card_map]

/-- When all demands survive pruning, a perfect cover of the remaining board satisfies the
original demand. The extra flags are set to false. -/
theorem trim_satisfiable_source (B : Finset Triple) (need : Fin 3 × Nat → Prop)
    (full : ∀ p, incident (trimBoard B need) p ↔ need p)
    (sat : Satisfiable (perfectCNF (trimBoard B need))) : Satisfiable (boardCNF B need) := by
  classical
  obtain ⟨f,good⟩ := sat
  have counts := (satisfies_cover_iff f (candidates (trimBoard B need))
    (incident (trimBoard B need))).mp good
  refine ⟨extendFlags B need f, (satisfies_cover_iff _ (candidates B) need).mpr ?_⟩
  intro p
  rw [count_extend B need f p, counts p]
  by_cases active : need p
  · rw [ite_eq_left active, ite_eq_left ((full p).mpr active)]
  · rw [ite_eq_right active, ite_eq_right (fun h => active ((full p).mp h))]

theorem noShort_trim {h : Nat} {B : Finset Triple} (noShort : NoShort h B)
    (need : Fin 3 × Nat → Prop) : NoShort h (trimBoard B need) := by
  intro l limit
  rintro ⟨e,a,he,ha,visits⟩
  exact noShort l limit ⟨e,a,he,ha,fun j =>
    ⟨trim_subset B need (visits j).1,(visits j).2⟩⟩

theorem degree_trim (B : Finset Triple) (need : Fin 3 × Nat → Prop)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (i : Fin 3) (j : Nat) :
    (degreeFiber (trimBoard B need) i j).card ≤ 3 := by
  have sub : degreeFiber (trimBoard B need) i j ⊆ degreeFiber B i j := by
    intro t hit
    obtain ⟨member,label⟩ := mem_degreeFiber.mp hit
    exact mem_degreeFiber.mpr ⟨trim_subset B need member,label⟩
  exact (Finset.card_le_card sub).trans (degree i j)

private noncomputable def selected (B : Finset Triple) (f : {t // t ∈ B} → Bool) :
    Finset Triple :=
  (Finset.univ.filter (fun t => f t = true)).image Subtype.val

private theorem count_selected (B : Finset Triple) (f : {t // t ∈ B} → Bool) (p : Fin 3 × Nat) :
    ((candidates B p).filter (fun t => f t = true)).card =
      (degreeFiber (selected B f) p.1 p.2).card := by
  unfold degreeFiber selected candidates
  rw [Finset.filter_image,Finset.card_image_of_injective _ Subtype.val_injective]
  simp only [Finset.filter_filter,and_comm]

/-- Satisfying the CNF is equivalent to choosing a perfect matching of the three projections. -/
theorem perfectCNF_satisfiable_iff (B : Finset Triple) :
    Satisfiable (perfectCNF B) ↔
      ∃ (W : Finset Triple), W ⊆ B ∧
        letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
        ∀ i j, (degreeFiber W i j).card = if incident B (i,j) then 1 else 0 := by
  classical
  constructor
  · rintro ⟨flags,good⟩
    refine ⟨selected B flags,?_,?_⟩
    · intro t hit
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hit
      exact r.property
    · intro i j
      have count := (satisfies_cover_iff flags (candidates B) (incident B)).mp good (i,j)
      rw [count_selected] at count
      exact count
  · rintro ⟨W,contained,perfect⟩
    let flags (t : {t // t ∈ B}) : Bool := decide (t.val ∈ W)
    have all : selected B flags = W := by
      ext t
      constructor
      · intro hit
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hit
        exact of_decide_eq_true (Finset.mem_filter.mp hr).2
      · intro hit
        let r : {t // t ∈ B} := ⟨t,contained hit⟩
        exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true hit⟩,rfl⟩
    refine ⟨flags,(satisfies_cover_iff flags (candidates B) (incident B)).mpr ?_⟩
    intro p
    rw [count_selected,all]
    exact perfect p.1 p.2

end PEqualNP.ResolutionCover.PerfectCover
