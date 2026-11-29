import LayeredNotMatchingLowerBound

namespace PEqualNP.ResolutionCover.InternalNot

open scoped BigOperators

/-- The rank of a value counts the allowed levels strictly below it. -/
noncomputable def levelRank (levels : Finset ℝ) (value : ℝ) : ℕ :=
  (levels.filter fun u => u < value).card

private theorem levels_below_subset (levels : Finset ℝ) {x y : ℝ} (le : x ≤ y) :
    levels.filter (· < x) ⊆ levels.filter (· < y) := by
  intro u hu
  obtain ⟨mem, below⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨mem, below.trans_le le⟩

theorem levelRank_mono (levels : Finset ℝ) : Monotone (levelRank levels) :=
  fun _ _ le => Finset.card_le_card (levels_below_subset levels le)

theorem levelRank_injOn (levels : Finset ℝ) : Set.InjOn (levelRank levels) (levels : Set ℝ) := by
  apply StrictMonoOn.injOn
  intro x hx y _ less
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨levels_below_subset levels less.le, ?_⟩
  intro same
  have belowY : x ∈ levels.filter (· < y) := Finset.mem_filter.mpr ⟨hx, less⟩
  rw [← same] at belowY
  exact (lt_irrefl x) (Finset.mem_filter.mp belowY).2

theorem levelRank_le_width (levels : Finset ℝ) {value : ℝ} (allowed : value ∈ levels) :
    levelRank levels value ≤ levels.card - 1 := by
  have le : levelRank levels value ≤ levels.card := Finset.card_filter_le _ _
  have ne : levelRank levels value ≠ levels.card := fun eq =>
    (lt_irrefl value) ((Finset.card_filter_eq_iff.mp eq) value allowed)
  omega

variable {V : Type} {s d r : ℕ}

/-- A NOT gate contributes the number of possible strict drops to its layer budget. -/
noncomputable def Circuit.respectsLevelBudget (C : Circuit V s)
    (levels : Fin s → Finset ℝ) (cap : Fin d → ℕ) : Prop := by
  classical
  exact (∀ g ∈ C.notGates, wireNotDepth C g ≤ d) ∧
    ∀ i : Fin d, (∑ g ∈ C.notGates.filter (fun g => wireNotDepth C g = i.val + 1),
      ((levels g).card - 1)) ≤ cap i

/-- The layer budgets bound the length of a chain with no adjacent equal NOT values. -/
theorem exists_pinned_quantized_box (C : Circuit V s) (endpoints : Fin (r+1) → V → ℝ)
    (ordered : Monotone endpoints) (levels : Fin s → Finset ℝ) (cap : Fin d → ℕ)
    (budget : C.respectsLevelBudget levels cap)
    (vals : ∀ i g, g ∈ C.notGates → eval C (endpoints i) g ∈ levels g)
    (enough : (∏ i, (cap i+1)) ≤ r) :
    ∃ (i : Fin r) (D : AffineMonotone.Circuit V s),
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
      ∀ w, endpoints i.castSucc ≤ w → w ≤ endpoints i.succ →
        ∀ g, AffineMonotone.eval D w g = eval C w g := by
  classical
  obtain ⟨depth, layerCap⟩ := budget
  let layer := notLayer C depth
  let width (g : ↥C.notGates) := (levels g.val).card - 1
  let states (a : Fin (r+1)) (g : ↥C.notGates) := levelRank (levels g.val) (eval C (endpoints a) g.val)
  have valid (a : Fin (r+1)) (g : ↥C.notGates) : states a g ≤ width g :=
    levelRank_le_width _ (vals a g.val g.property)
  have reads (a b : Fin (r+1)) (g : ↥C.notGates) (same : states a g = states b g) :
      eval C (endpoints a) g.val = eval C (endpoints b) g.val :=
    (levelRank_injOn (levels g.val)) (vals a g.val g.property) (vals b g.val g.property) same
  have bounded (i : Fin d) : (∑ g ∈ Finset.univ.filter (fun g => layer g = i), width g) ≤ cap i := by
    let includeGate : ↥C.notGates ↪ Fin s := ⟨Subtype.val, Subtype.val_injective⟩
    let fiber := Finset.univ.filter (fun g => layer g = i)
    have image : fiber.map includeGate = C.notGates.filter (fun g => wireNotDepth C g = i.val+1) := by
      ext g
      constructor
      · intro inside
        obtain ⟨t, present, rfl⟩ := Finset.mem_map.mp inside
        have inLayer : layer t = i := (Finset.mem_filter.mp present).2
        have atDepth : (layer t).val+1 = wireNotDepth C t.val := notLayer_depth C depth t
        refine Finset.mem_filter.mpr ⟨t.property, ?_⟩
        change wireNotDepth C t.val = i.val+1
        rw [← atDepth, inLayer]
      · intro inside
        obtain ⟨present, atDepth⟩ := Finset.mem_filter.mp inside
        let t : ↥C.notGates := ⟨g, present⟩
        have inLayer : layer t = i := by
          apply Fin.ext
          have exactDepth : (layer t).val+1 = wireNotDepth C g := notLayer_depth C depth t
          omega
        exact Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inLayer⟩, rfl⟩
    have capAt := layerCap i
    rw [← image, Finset.sum_map] at capAt
    exact capAt
  have descending (a b : Fin (r+1)) (ab : a ≤ b) (i : Fin d)
      (earlier : ∀ g, layer g < i → states a g = states b g)
      (g : ↥C.notGates) (atLayer : layer g = i) : states b g ≤ states a g := by
    apply levelRank_mono (levels g.val)
    apply eval_not_antitone_of_depth_eq C _ _ (ordered ab) g.val g.property
    intro j jNot shallower
    let t : ↥C.notGates := ⟨j,jNot⟩
    have earlierLayer : layer t < i := by
      have tDepth : (layer t).val+1 = wireNotDepth C j := notLayer_depth C depth t
      have gDepth : (layer g).val+1 = wireNotDepth C g.val := notLayer_depth C depth g
      rw [atLayer] at gDepth
      change (layer t).val < i.val
      omega
    exact reads a b t (earlier t earlierLayer)
  obtain ⟨i, same⟩ := exists_equal_adjacent_layer_ranks layer states width cap valid bounded descending enough
  refine ⟨i, pin_box_of_endpoint_agreement C endpoints i ?_⟩
  intro g gNot
  exact reads _ _ ⟨g,gNot⟩ (congrFun same ⟨g,gNot⟩)

end PEqualNP.ResolutionCover.InternalNot
