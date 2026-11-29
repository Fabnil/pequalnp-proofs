import Php54EarlyUnits
import PlacementClassification

namespace PnpResearch.Php54SixthPrefix

open PEqualNP.ProofComplexity PEqualNP.Search
open PnpResearch.Php54EarlyUnits
open PnpResearch.Php54Placement (kills frame MatchingTriple CornerTriple)

private theorem fixed_negative {q v : Big} :
    fixed q (v, false) = true ↔ kills q v := by
  simp [fixed, kills]

theorem no_hit_if_dead
    (lowerSmall : SmallerLowerBound) {older : List (Clause Big)}
    (size : older.length ≤ 5) (run : IsRUPRun (PHP 5 4) older)
    {q : Big} {C D : Clause Big} (memC : C ∈ older) (memD : D ∈ older)
    (killed : dead (fun l => fixed q l = true) C) :
    hit q D = false := by
  have lower := projection_length_of_dead lowerSmall run memC killed
  rw [restrictRun, List.length_map] at lower
  cases hD : hit q D
  · rfl
  · have strict :
        (older.filter (fun C => !hit q C)).length < older.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨D, memD, by simp [hD]⟩
    omega

/-- Through step five, a negative unit excludes all other negative cells in its row and column. -/
theorem negative_unit_separation
    (lowerSmall : SmallerLowerBound) {older : List (Clause Big)}
    (size : older.length ≤ 5) (run : IsRUPRun (PHP 5 4) older)
    {v w : Big} (unit : {(v, false)} ∈ older) {D : Clause Big}
    (memD : D ∈ older) (negative : (w, false) ∈ D) (different : w ≠ v) :
    w.1 ≠ v.1 ∧ w.2 ≠ v.2 := by
  have killed : dead (fun l => fixed v l = true) ({(v, false)} : Clause Big) := by
    intro l h
    obtain rfl := Finset.mem_singleton.mp h
    simp [fixed, negLit]
  have off := no_hit_if_dead lowerSmall size run unit memD killed
  have not_axis : ¬(w.1 = v.1 ∨ w.2 = v.2) := by
    intro axis
    have hitOn : hit v D = true :=
      decide_eq_true ⟨(w, false), negative, fixed_negative.mpr ⟨different, axis⟩⟩
    rw [off] at hitOn
    cases hitOn
  exact not_or.mp not_axis

private theorem same_hit_clause
    (lowerSmall : SmallerLowerBound) {u : Big} {older : List (Clause Big)}
    (size : older.length = 5) (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older))
    {q : Big} (hu : kills q u) {C D : Clause Big}
    (memC : C ∈ older) (memD : D ∈ older)
    (hitC : hit q C = true) (hitD : hit q D = true) : C = D := by
  have quota := countHits_before_positive_unit lowerSmall run (fixed_negative.mpr hu)
  rw [List.countP_eq_length_filter, size] at quota
  have first := List.mem_filter.mpr ⟨memC, hitC⟩
  have second := List.mem_filter.mpr ⟨memD, hitD⟩
  have nonempty := List.length_pos_of_mem first
  obtain ⟨H, sole⟩ := List.length_eq_one_iff.mp
    (show (older.filter (hit q)).length = 1 by omega)
  rw [sole] at first second
  exact (List.mem_singleton.mp first).trans (List.mem_singleton.mp second).symm

def negativeClauses (older : List (Clause Big)) : Finset (Clause Big) :=
  older.toFinset.filter fun C => ∃ v : Big, (v, false) ∈ C

def hasNegative (C : Clause Big) : Bool := decide (∃ v : Big, (v, false) ∈ C)

private def occupied (u : Big) (C : Clause Big) : Finset Big :=
  Finset.univ.filter fun q => kills q u ∧ hit q C = true

private theorem frame_subset_occupied {u v : Big} {C : Clause Big} (mem : (v, false) ∈ C) :
    frame u v ⊆ occupied u C := by
  intro q hq
  have pair := (Finset.mem_filter.mp hq).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pair.1, by
    exact decide_eq_true ⟨(v, false), mem, fixed_negative.mpr pair.2⟩⟩

private theorem occupied_disjoint
    (lowerSmall : SmallerLowerBound) {u : Big} {older : List (Clause Big)}
    (size : older.length = 5) (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older))
    {C D : Clause Big} (memC : C ∈ older) (memD : D ∈ older) (ne : C ≠ D) :
    Disjoint (occupied u C) (occupied u D) := by
  apply Finset.disjoint_left.mpr
  intro q hC hD
  have first := (Finset.mem_filter.mp hC).2
  have second := (Finset.mem_filter.mp hD).2
  exact ne (same_hit_clause lowerSmall size run first.1 memC memD first.2 second.2)

theorem negative_frames_disjoint
    (lowerSmall : SmallerLowerBound) {u : Big} {older : List (Clause Big)}
    (size : older.length = 5) (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older))
    {C D : Clause Big} (memC : C ∈ older) (memD : D ∈ older) (ne : C ≠ D)
    {a b : Big} (negA : (a, false) ∈ C) (negB : (b, false) ∈ D) :
    Disjoint (frame u a) (frame u b) :=
  Disjoint.mono (frame_subset_occupied negA) (frame_subset_occupied negB)
    (occupied_disjoint lowerSmall size run memC memD ne)

/-- Among the clauses preceding a sixth-step positive unit, at most three can contain a negative literal. -/
theorem negative_clause_count
    (lowerSmall : SmallerLowerBound) {u : Big} {older : List (Clause Big)}
    (size : older.length = 5) (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older)) :
    (negativeClauses older).card ≤ 3 := by
  classical
  let N := negativeClauses older
  have disjoint : (N : Set (Clause Big)).PairwiseDisjoint (occupied u) := by
    intro C hC D hD ne
    have memC := List.mem_toFinset.mp (Finset.mem_filter.mp hC).1
    have memD := List.mem_toFinset.mp (Finset.mem_filter.mp hD).1
    exact occupied_disjoint lowerSmall size run memC memD ne
  have included : N.biUnion (occupied u) ⊆ frame u u := by
    intro q hq
    obtain ⟨C, _, present⟩ := Finset.mem_biUnion.mp hq
    have occ := (Finset.mem_filter.mp present).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, occ, occ⟩
  have total : (∑ C ∈ N, (occupied u C).card) ≤ 7 := by
    rw [← Finset.card_biUnion disjoint, ← PnpResearch.Php54Placement.target_frame_card u]
    exact Finset.card_le_card included
  have lower : (∑ _ ∈ N, 2) ≤ ∑ C ∈ N, (occupied u C).card := by
    apply Finset.sum_le_sum
    intro C hC
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hC).2
    exact (PnpResearch.Php54Placement.frame_card_ge_two u v).trans
      (Finset.card_le_card (frame_subset_occupied hv))
  simp only [Finset.sum_const, Nat.nsmul_eq_mul] at lower
  change N.card ≤ 3
  omega

theorem negative_step_count
    (lowerSmall : SmallerLowerBound) {u : Big} {older : List (Clause Big)}
    (size : older.length = 5) (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older)) :
    (older.filter hasNegative).length ≤ 3 := by
  have nd : (older.filter hasNegative).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro C
    by_cases mem : C ∈ older.filter hasNegative
    · obtain ⟨v, hv⟩ := of_decide_eq_true (List.mem_filter.mp mem).2
      have two := PnpResearch.Php54Placement.frame_card_ge_two u v
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (frame u v).card by omega)
      have killsBoth := (Finset.mem_filter.mp hq).2
      have hqC : hit q C = true := decide_eq_true ⟨(v, false), hv, fixed_negative.mpr killsBoth.2⟩
      have quota := countHits_before_positive_unit lowerSmall run (fixed_negative.mpr killsBoth.1)
      have hC : older.count C ≤ older.countP (hit q) := by
        rw [List.count_eq_countP]
        apply List.countP_mono_left
        intro D _ hD
        have same : D = C := beq_iff_eq.mp hD
        simpa [same] using hqC
      have monotone := List.Sublist.count_le C (List.filter_sublist (p := hasNegative) (l := older))
      omega
    · simp [List.count_eq_zero_of_not_mem mem]
  have equal : (older.filter hasNegative).toFinset = negativeClauses older := by
    ext C
    simp [negativeClauses, hasNegative]
  have card := List.toFinset_card_of_nodup nd
  rw [equal] at card
  rw [← card]
  exact negative_clause_count lowerSmall size run

/-- Three distinct clauses with negative literals have one of two geometries for any choice of representatives. -/
theorem classify_three_negative_clauses
    (lowerSmall : SmallerLowerBound) {u : Big} {older : List (Clause Big)}
    (size : older.length = 5) (run : IsRUPRun (PHP 5 4) ({(u, true)} :: older))
    {C D E : Clause Big} (memC : C ∈ older) (memD : D ∈ older) (memE : E ∈ older)
    (neCD : C ≠ D) (neCE : C ≠ E) (neDE : D ≠ E)
    {a b c : Big} (negA : (a, false) ∈ C) (negB : (b, false) ∈ D) (negC : (c, false) ∈ E) :
    MatchingTriple u a b c ∨ CornerTriple u a b c := by
  exact PnpResearch.Php54Placement.classify
    (negative_frames_disjoint lowerSmall size run memC memD neCD negA negB)
    (negative_frames_disjoint lowerSmall size run memC memE neCE negA negC)
    (negative_frames_disjoint lowerSmall size run memD memE neDE negB negC)

private theorem corner_neighbor {u a b c v : Big} (shape : CornerTriple u a b c)
    (present : v ∈ ({a, b, c} : Finset Big)) :
    ∃ w ∈ ({a, b, c} : Finset Big), w ≠ v ∧ (w.1 = v.1 ∨ w.2 = v.2) := by
  obtain ⟨i, j, hi, hj, geometry⟩ := shape
  rw [geometry] at present ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at present
  rcases present with rfl | rfl | rfl
  · refine ⟨(i, j), by simp, ?_, Or.inr rfl⟩
    intro equal
    exact hi (congrArg Prod.fst equal)
  · refine ⟨(i, j), by simp, ?_, Or.inl rfl⟩
    intro equal
    exact hj (congrArg Prod.snd equal)
  · refine ⟨(u.1, j), by simp, ?_, Or.inr rfl⟩
    intro equal
    exact hi (congrArg Prod.fst equal).symm

/-- A corner triple cannot have a representative in a negative unit among the first five steps. -/
theorem corner_excludes_unit
    (lowerSmall : SmallerLowerBound) {u a b c : Big} {older : List (Clause Big)}
    (size : older.length ≤ 5) (run : IsRUPRun (PHP 5 4) older)
    {C D E : Clause Big} (memC : C ∈ older) (memD : D ∈ older) (memE : E ∈ older)
    (negA : (a, false) ∈ C) (negB : (b, false) ∈ D) (negC : (c, false) ∈ E)
    (shape : CornerTriple u a b c) :
    ∀ v ∈ ({a, b, c} : Finset Big), ({(v, false)} : Clause Big) ∉ older := by
  have appears (w : Big) (hw : w ∈ ({a, b, c} : Finset Big)) :
      ∃ G ∈ older, (w, false) ∈ G := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨C, memC, negA⟩
    · exact ⟨D, memD, negB⟩
    · exact ⟨E, memE, negC⟩
  intro v present unit
  obtain ⟨w, hw, different, common⟩ := corner_neighbor shape present
  obtain ⟨G, memG, negative⟩ := appears w hw
  exact (not_or.mpr (negative_unit_separation lowerSmall size run unit memG negative different)) common

end PnpResearch.Php54SixthPrefix
