import SubboardCovers

namespace PEqualNP.ResolutionCover.FlexibleGap

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PerfectCover (Triple perfectCNF incident perfect_iff_unique boardEmbedding)
open Polytope (point weightedScore)
open scoped BigOperators

variable {B : Finset Triple}

def RowForced (t : ↥B) : Prop := ∀ flags, Satisfies flags (perfectCNF B) → flags t = true

def RowFlexible (t : ↥B) : Prop :=
  (∃ flags, Satisfies flags (perfectCNF B) ∧ flags t = true) ∧
  (∃ flags, Satisfies flags (perfectCNF B) ∧ flags t = false)

def AllRowsFlexible (B : Finset Triple) : Prop := ∀ t : ↥B, RowFlexible t

noncomputable def forcedRows (B : Finset Triple) : Finset Triple := by
  classical
  exact B.filter fun t => ∃ h : t ∈ B, RowForced ⟨t,h⟩

noncomputable def flexibleRows (B : Finset Triple) : Finset Triple := by
  classical
  exact B.filter fun t => ∃ h : t ∈ B, RowFlexible ⟨t,h⟩

theorem forced_subset (B : Finset Triple) : forcedRows B ⊆ B := by
  classical
  exact Finset.filter_subset _ _

theorem flexible_subset (B : Finset Triple) : flexibleRows B ⊆ B := by
  classical
  exact Finset.filter_subset _ _

theorem mem_forcedRows (t : ↥B) : t.val ∈ forcedRows B ↔ RowForced t := by
  classical
  rw [forcedRows, Finset.mem_filter]
  exact ⟨fun ⟨_,_,forced⟩ => forced, fun forced => ⟨t.property,t.property,forced⟩⟩

theorem mem_flexibleRows (t : ↥B) : t.val ∈ flexibleRows B ↔ RowFlexible t := by
  classical
  rw [flexibleRows, Finset.mem_filter]
  exact ⟨fun ⟨_,_,flexible⟩ => flexible, fun flexible => ⟨t.property,t.property,flexible⟩⟩

private theorem forced_or_flexible {flags : ↥B → Bool} (fit : Satisfies flags (perfectCNF B))
    (t : ↥B) (hit : flags t = true) : t.val ∈ forcedRows B ∨ t.val ∈ flexibleRows B := by
  by_cases forced : RowForced t
  · exact Or.inl ((mem_forcedRows t).mpr forced)
  · obtain ⟨miss, h⟩ := not_forall.mp forced
    have fitMiss : Satisfies miss (perfectCNF B) := by
      by_contra invalid
      exact h fun valid => (invalid valid).elim
    have no : miss t = false := Bool.eq_false_iff.mpr (fun bit => h fun _ => bit)
    exact Or.inr ((mem_flexibleRows t).mpr ⟨⟨flags,fit,hit⟩,⟨miss,fitMiss,no⟩⟩)

private theorem forced_ne_flexible_coord {r t : ↥B} (forced : r.val ∈ forcedRows B)
    (flexible : t.val ∈ flexibleRows B) (i : Fin 3) : r.val i ≠ t.val i := by
  intro same
  obtain ⟨⟨flags,fit,hit⟩,⟨miss,fitMiss,no⟩⟩ := (mem_flexibleRows t).mp flexible
  obtain ⟨_,_,unique⟩ := (perfect_iff_unique B flags).mp fit i (t.val i) ⟨t.val,t.property,rfl⟩
  have force := (mem_forcedRows r).mp forced
  have eq := (unique r ⟨same,force flags fit⟩).trans (unique t ⟨rfl,hit⟩).symm
  simpa only [eq, no, Bool.false_eq_true] using force miss fitMiss

private theorem forced_flexible_disjoint (B : Finset Triple) :
    Disjoint (forcedRows B) (flexibleRows B) := by
  apply Finset.disjoint_left.mpr
  intro t forced flexible
  let row : ↥B := ⟨t, flexible_subset B flexible⟩
  exact forced_ne_flexible_coord (r:=row) (t:=row) forced flexible 0 rfl

noncomputable def flexibleIncl (B : Finset Triple) : ↥(flexibleRows B) ↪ ↥B :=
  boardEmbedding (flexible_subset B)

noncomputable def restrictFlexible (B : Finset Triple) (flags : ↥B → Bool) : ↥(flexibleRows B) → Bool :=
  flags ∘ flexibleIncl B

noncomputable def liftFlexible (B : Finset Triple) (flags : ↥(flexibleRows B) → Bool)
    (t : ↥B) : Bool := by
  classical
  exact if h : t.val ∈ flexibleRows B then flags ⟨t.val,h⟩ else decide (t.val ∈ forcedRows B)

private theorem liftFlexible_selected (flags : ↥(flexibleRows B) → Bool) (t : ↥B) :
    liftFlexible B flags t = true ↔ t.val ∈ forcedRows B ∨
      ∃ ht : t.val ∈ flexibleRows B, flags ⟨t.val,ht⟩ = true := by
  classical
  by_cases flexible : t.val ∈ flexibleRows B
  · have notForced : t.val ∉ forcedRows B := fun hf =>
      Finset.disjoint_left.mp (forced_flexible_disjoint B) hf flexible
    simp [liftFlexible, flexible, notForced]
  · simp [liftFlexible, flexible]

theorem restrictFlexible_satisfies {flags : ↥B → Bool} (fit : Satisfies flags (perfectCNF B)) :
    Satisfies (restrictFlexible B flags) (perfectCNF (flexibleRows B)) := by
  apply (perfect_iff_unique _ _).mpr
  rintro i j ⟨t,ht,coord⟩
  let witness : ↥B := ⟨t,flexible_subset B ht⟩
  obtain ⟨r,hr,unique⟩ := (perfect_iff_unique B flags).mp fit i j ⟨t,witness.property,coord⟩
  have flexible : r.val ∈ flexibleRows B := (forced_or_flexible fit r hr.2).resolve_left
    (fun forced => forced_ne_flexible_coord (r:=r) (t:=witness) forced ht i (hr.1.trans coord.symm))
  refine ⟨⟨r.val,flexible⟩,hr,?_⟩
  intro u hu
  exact Subtype.ext (congrArg (fun t : ↥B => t.val) (unique (flexibleIncl B u) hu))

theorem liftFlexible_satisfies (valid : Satisfiable (perfectCNF B))
    {flags : ↥(flexibleRows B) → Bool} (fit : Satisfies flags (perfectCNF (flexibleRows B))) :
    Satisfies (liftFlexible B flags) (perfectCNF B) := by
  obtain ⟨base,baseFit⟩ := valid
  apply (perfect_iff_unique _ _).mpr
  intro i j present
  obtain ⟨r,hr,baseUnique⟩ := (perfect_iff_unique B base).mp baseFit i j present
  rcases forced_or_flexible baseFit r hr.2 with force | flex
  · refine ⟨r,⟨hr.1,(liftFlexible_selected flags r).mpr (.inl force)⟩,?_⟩
    intro t ht
    rcases (liftFlexible_selected flags t).mp ht.2 with forceT | ⟨flexT,_⟩
    · exact baseUnique t ⟨ht.1,(mem_forcedRows t).mp forceT base baseFit⟩
    · exact (forced_ne_flexible_coord force flexT i (hr.1.trans ht.1.symm)).elim
  · obtain ⟨s,hs,unique⟩ := (perfect_iff_unique _ flags).mp fit i j ⟨r.val,flex,hr.1⟩
    let w := flexibleIncl B s
    refine ⟨w,⟨hs.1,(liftFlexible_selected flags w).mpr (.inr ⟨s.property,hs.2⟩)⟩,?_⟩
    intro t ht
    rcases (liftFlexible_selected flags t).mp ht.2 with forceT | ⟨flexT,h⟩
    · exact (forced_ne_flexible_coord (r:=t) (t:=w) forceT s.property i
        (ht.1.trans hs.1.symm)).elim
    · exact Subtype.ext (congrArg (fun u : ↥(flexibleRows B) => u.val)
        (unique ⟨t.val,flexT⟩ ⟨ht.1,h⟩))

theorem restrictFlexible_liftFlexible (flags : ↥(flexibleRows B) → Bool) :
    restrictFlexible B (liftFlexible B flags) = flags := by
  funext t
  change (if h : t.val ∈ flexibleRows B then flags ⟨t.val,h⟩ else
    decide (t.val ∈ forcedRows B)) = flags t
  exact dite_eq_left t.property

theorem liftFlexible_restrictFlexible {flags : ↥B → Bool} (fit : Satisfies flags (perfectCNF B)) :
    liftFlexible B (restrictFlexible B flags) = flags := by
  classical
  funext t
  by_cases flexible : t.val ∈ flexibleRows B
  · unfold liftFlexible
    rw [dite_eq_left flexible]
    rfl
  · cases hit : flags t
    · have notForced : t.val ∉ forcedRows B := by
        intro forced
        simpa only [hit, Bool.false_eq_true] using (mem_forcedRows t).mp forced flags fit
      simp [liftFlexible, flexible, notForced]
    · have forced := (forced_or_flexible fit t hit).resolve_right flexible
      simp [liftFlexible, flexible, forced]

/-- Every retained row can be selected and can be omitted in the reduced board. -/
theorem flexibleRows_all (B : Finset Triple) : AllRowsFlexible (flexibleRows B) := by
  intro t
  obtain ⟨⟨yes,yesFit,hit⟩,⟨no,noFit,miss⟩⟩ := (mem_flexibleRows (flexibleIncl B t)).mp t.property
  exact ⟨⟨restrictFlexible B yes,restrictFlexible_satisfies yesFit,hit⟩,
    ⟨restrictFlexible B no,restrictFlexible_satisfies noFit,miss⟩⟩

/-- An occurring coordinate of degree one would force its only row. -/
theorem degree_ge_two_of_flexible (flexible : AllRowsFlexible B) {i : Fin 3} {j : ℕ}
    (present : incident B (i,j)) : 2 ≤ (degreeFiber B i j).card := by
  obtain ⟨r,hr,coord⟩ := present
  obtain ⟨flags,fit,miss⟩ := (flexible ⟨r,hr⟩).2
  obtain ⟨t,hit,_⟩ := (perfect_iff_unique B flags).mp fit i j ⟨r,hr,coord⟩
  have differ : t.val ≠ r := by
    intro same
    have eq : t = ⟨r,hr⟩ := Subtype.ext same
    rw [eq, miss] at hit
    cases hit.2
  exact Finset.one_lt_card.mpr ⟨t.val,mem_degreeFiber.mpr ⟨t.property,hit.1⟩,
    r,mem_degreeFiber.mpr ⟨hr,coord⟩,differ⟩

noncomputable def forcedWeight (B : Finset Triple) (w : ↥B → ℝ) : ℝ :=
  ∑ t : ↥(forcedRows B), w (boardEmbedding (forced_subset B) t)

/-- Each original perfect cover scores the sum of its flexible score and the
weights of the rows common to all perfect covers. -/
theorem weightedScore_flexible (w : ↥B → ℝ) {flags : ↥B → Bool}
    (fit : Satisfies flags (perfectCNF B)) :
    weightedScore w (point flags) = forcedWeight B w +
      weightedScore (w ∘ flexibleIncl B) (point (restrictFlexible B flags)) := by
  classical
  let term (t : Triple) : ℝ := if h : t ∈ B then w ⟨t,h⟩ * point flags ⟨t,h⟩ else 0
  have score : weightedScore w (point flags) = ∑ t ∈ B, term t := by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun t _ => by simp [term, t.property]
  have force : (∑ t ∈ forcedRows B, term t) = forcedWeight B w := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro t _
    have ht := forced_subset B t.property
    have bit := (mem_forcedRows (⟨t.val,ht⟩ : ↥B)).mp t.property flags fit
    change term t.val = w ⟨t.val,ht⟩
    simp [term, ht, point, bit]
  have flex : (∑ t ∈ flexibleRows B, term t) =
      weightedScore (w ∘ flexibleIncl B) (point (restrictFlexible B flags)) := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro t _
    change term t.val = w (flexibleIncl B t) * point (restrictFlexible B flags) t
    dsimp only [term]
    rw [dite_eq_left (flexible_subset B t.property)]
    rfl
  rw [score, ← force, ← flex, ← Finset.sum_union (forced_flexible_disjoint B)]
  symm
  apply Finset.sum_subset (Finset.union_subset (forced_subset B) (flexible_subset B))
  intro t ht absent
  have zero : flags ⟨t,ht⟩ = false := Bool.eq_false_iff.mpr fun hit =>
    absent (Finset.mem_union.mpr (forced_or_flexible fit ⟨t,ht⟩ hit))
  simp [term, ht, point, zero]

end PEqualNP.ResolutionCover.FlexibleGap
