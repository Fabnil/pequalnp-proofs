import Mathlib

namespace PEqualNP.Research.OrderedCoverStrengthening

variable {Cell : Type*} [DecidableEq Cell]

def coverPath (choose : List (Finset Cell) → Finset Cell) (table : Finset Cell) :
    ℕ → List (Finset Cell) → List (Finset Cell)
  | 0, _ => []
  | n + 1, history =>
    let cover := choose history
    cover :: coverPath choose table n ((cover ∩ table) :: history)

def covered (path : List (Finset Cell)) : Finset Cell := path.toFinset.biUnion id

theorem mem_covered {path : List (Finset Cell)} {a : Cell} :
    a ∈ covered path ↔ ∃ cover ∈ path, a ∈ cover := by
  simp [covered]

/-- The first missing guide bit is in a cover computed by both histories. -/
theorem first_missing_cover (choose : List (Finset Cell) → Finset Cell)
    {current guide : Finset Cell} (below : current ⊆ guide)
    (n : ℕ) (history : List (Finset Cell))
    (missing : ¬ covered (coverPath choose guide n history) ∩ guide ⊆ current) :
    ∃ cover ∈ coverPath choose current n history,
      cover ∈ coverPath choose guide n history ∧
        ∃ a ∈ cover, a ∈ guide ∧ a ∉ current := by
  induction n generalizing history with
  | zero => exact (missing (by simp [coverPath, covered])).elim
  | succ n ih =>
    let cover := choose history
    by_cases head : cover ∩ guide ⊆ current
    · have same : cover ∩ guide = cover ∩ current := by
        ext a
        simp only [Finset.mem_inter]
        exact ⟨fun h => ⟨h.1, head (Finset.mem_inter.mpr h)⟩,
          fun h => ⟨h.1, below h.2⟩⟩
      have tail : ¬ covered (coverPath choose guide n ((cover ∩ guide) :: history)) ∩
          guide ⊆ current := by
        intro tail
        apply missing
        intro h hmem
        obtain ⟨hcovered, hguide⟩ := Finset.mem_inter.mp hmem
        obtain ⟨member, hpath, hmember⟩ := mem_covered.mp hcovered
        rcases List.mem_cons.mp hpath with rfl | hpath
        · exact head (Finset.mem_inter.mpr ⟨hmember, hguide⟩)
        · exact tail (Finset.mem_inter.mpr ⟨mem_covered.mpr ⟨member, hpath, hmember⟩, hguide⟩)
      obtain ⟨member, hcur, hguide, witness⟩ := ih _ tail
      refine ⟨member, ?_, ?_, witness⟩
      · exact List.mem_cons_of_mem _ (same ▸ hcur)
      · exact List.mem_cons_of_mem _ hguide
    · have miss : ∃ a ∈ cover ∩ guide, a ∉ current := Finset.not_subset.mp head
      obtain ⟨a, ha, hnot⟩ := miss
      exact ⟨cover, List.mem_cons_self, List.mem_cons_self,
        a, (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2, hnot⟩

def hits (table support : Finset Cell) : Prop := ∃ a ∈ support, a ∈ table

def originalGroup (antecedent : Finset Cell) (supports : Finset (Finset Cell))
    (table : Finset Cell) : Prop :=
  antecedent ⊆ table → ∀ support ∈ supports, hits table support

def strengthenedGroup (antecedent : Finset Cell) (supports : Finset (Finset Cell))
    (guide cover table : Finset Cell) : Prop :=
  antecedent ⊆ table → cover ∩ guide ⊆ table ∧
    ∀ support ∈ supports, ¬ hits (cover ∩ guide) support → hits table (support \ cover)

theorem strengthened_implies_original {antecedent guide cover table : Finset Cell}
    {supports : Finset (Finset Cell)}
    (strengthened : strengthenedGroup antecedent supports guide cover table) :
    originalGroup antecedent supports table := by
  intro active support member
  obtain ⟨forced, residual⟩ := strengthened active
  by_cases covered : hits (cover ∩ guide) support
  · obtain ⟨a, ha, hcovered⟩ := covered
    exact ⟨a, ha, forced hcovered⟩
  · obtain ⟨a, ha, hmark⟩ := residual support member covered
    exact ⟨a, (Finset.mem_sdiff.mp ha).1, hmark⟩

theorem original_implies_strengthened_of_forced {antecedent guide cover table : Finset Cell}
    {supports : Finset (Finset Cell)} (below : table ⊆ guide)
    (original : originalGroup antecedent supports table) (forced : cover ∩ guide ⊆ table) :
    strengthenedGroup antecedent supports guide cover table := by
  intro active
  refine ⟨forced, fun support member survives => ?_⟩
  obtain ⟨a, ha, hmark⟩ := original active support member
  have outside : a ∉ cover := fun inside => survives ⟨a, ha, Finset.mem_inter.mpr ⟨inside, below hmark⟩⟩
  exact ⟨a, Finset.mem_sdiff.mpr ⟨ha, outside⟩, hmark⟩

/-- With unit residuals, the strengthened group is closed under intersection. -/
theorem strengthened_inter {antecedent guide cover left right : Finset Cell}
    {supports : Finset (Finset Cell)}
    (short : ∀ support ∈ supports, ¬ hits (cover ∩ guide) support → (support \ cover).card ≤ 1)
    (leftModel : strengthenedGroup antecedent supports guide cover left)
    (rightModel : strengthenedGroup antecedent supports guide cover right) :
    strengthenedGroup antecedent supports guide cover (left ∩ right) := by
  intro active
  obtain ⟨leftForced, leftResidual⟩ := leftModel (fun _ ha => (Finset.mem_inter.mp (active ha)).1)
  obtain ⟨rightForced, rightResidual⟩ := rightModel (fun _ ha => (Finset.mem_inter.mp (active ha)).2)
  refine ⟨fun _ ha => Finset.mem_inter.mpr ⟨leftForced ha, rightForced ha⟩,
    fun support member survives => ?_⟩
  obtain ⟨a, ha, hleft⟩ := leftResidual support member survives
  obtain ⟨b, hb, hright⟩ := rightResidual support member survives
  have equal := Finset.card_le_one.mp (short support member survives) a ha b hb
  subst b
  exact ⟨a, ha, Finset.mem_inter.mpr ⟨hleft, hright⟩⟩

/-- If a model of the original group fails its strengthening, a cover computed from
the current table contains a missing mark that every extending strengthened model needs. -/
theorem active_group_progress (choose : List (Finset Cell) → Finset Cell)
    (n : ℕ) (history : List (Finset Cell)) {antecedent current target guide : Finset Cell}
    {supports : Finset (Finset Cell)} (below : current ⊆ target) (targetBelow : target ⊆ guide)
    (original : originalGroup antecedent supports current)
    (targetModel : strengthenedGroup antecedent supports guide
      (covered (coverPath choose guide n history)) target)
    (fails : ¬ strengthenedGroup antecedent supports guide
      (covered (coverPath choose guide n history)) current) :
    ∃ cover ∈ coverPath choose current n history, ∃ a ∈ cover, a ∈ target ∧ a ∉ current := by
  classical
  have currentBelow : current ⊆ guide := below.trans targetBelow
  have active : antecedent ⊆ current := by
    by_contra inactive
    exact fails (fun h => (inactive h).elim)
  have missing : ¬ covered (coverPath choose guide n history) ∩ guide ⊆ current :=
    fun forced => fails (original_implies_strengthened_of_forced currentBelow original forced)
  obtain ⟨cover, currentPath, guidePath, a, ha, inGuide, fresh⟩ :=
    first_missing_cover choose currentBelow n history missing
  have inTarget := (targetModel (active.trans below)).1
    (Finset.mem_inter.mpr ⟨mem_covered.mpr ⟨cover, guidePath, ha⟩, inGuide⟩)
  exact ⟨cover, currentPath, a, ha, inTarget, fresh⟩

end PEqualNP.Research.OrderedCoverStrengthening

#print axioms PEqualNP.Research.OrderedCoverStrengthening.first_missing_cover
#print axioms PEqualNP.Research.OrderedCoverStrengthening.strengthened_implies_original
#print axioms PEqualNP.Research.OrderedCoverStrengthening.original_implies_strengthened_of_forced
#print axioms PEqualNP.Research.OrderedCoverStrengthening.strengthened_inter
#print axioms PEqualNP.Research.OrderedCoverStrengthening.active_group_progress
