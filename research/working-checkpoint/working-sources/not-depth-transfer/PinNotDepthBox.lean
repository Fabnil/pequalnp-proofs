import NotDepth
import LayerStateCount

namespace PEqualNP.ResolutionCover.InternalNot

variable {V : Type} {s d r : ℕ}

/-- Maximum wire depth and a separate bound on each layer of NOT gates. -/
noncomputable def Circuit.respectsNotDepthBudget (C : Circuit V s)
    (cap : Fin d → ℕ) : Prop := by
  classical
  exact (∀ g ∈ C.notGates, wireNotDepth C g ≤ d) ∧
    ∀ i : Fin d, (C.notGates.filter (fun g => wireNotDepth C g = i.val+1)).card ≤ cap i

theorem notDepthBudget_of_total (C : Circuit V s) (b : ℕ)
    (depth : ∀ g ∈ C.notGates, wireNotDepth C g ≤ d) (count : C.notGates.card ≤ b) :
    C.respectsNotDepthBudget (fun _ : Fin d => b) := by
  classical
  exact ⟨depth, fun i => (Finset.card_filter_le _ _).trans count⟩

theorem notDepthBudget_one_iff (C : Circuit V s) (b : ℕ) :
    C.respectsNotDepthBudget (fun _ : Fin 1 => b) ↔
      (∀ g ∈ C.notGates, wireNotDepth C g ≤ 1) ∧ C.notGates.card ≤ b := by
  classical
  constructor
  · rintro ⟨depth, cap⟩
    have whole : (C.notGates.filter (fun g => wireNotDepth C g = (0 : Fin 1).val+1)) = C.notGates :=
      Finset.filter_eq_self.mpr (fun g gNot => by
        have positive := wireNotDepth_pos_of_not C g gNot
        have upper := depth g gNot
        change wireNotDepth C g = 1
        omega)
    exact ⟨depth, by simpa only [whole] using cap 0⟩
  · rintro ⟨depth,count⟩
    exact notDepthBudget_of_total C b depth count

private noncomputable def notLayer (C : Circuit V s)
    (depth : ∀ g ∈ C.notGates, wireNotDepth C g ≤ d) (g : ↥C.notGates) : Fin d :=
  ⟨wireNotDepth C g.val-1, by
    have positive := wireNotDepth_pos_of_not C g.val g.property
    have upper := depth g.val g.property
    omega⟩

private theorem notLayer_depth (C : Circuit V s)
    (depth : ∀ g ∈ C.notGates, wireNotDepth C g ≤ d) (g : ↥C.notGates) :
    (notLayer C depth g).val+1 = wireNotDepth C g.val := by
  have positive := wireNotDepth_pos_of_not C g.val g.property
  change wireNotDepth C g.val-1+1 = wireNotDepth C g.val
  omega

private theorem notLayer_card (C : Circuit V s)
    (depth : ∀ g ∈ C.notGates, wireNotDepth C g ≤ d) (i : Fin d) :
    (Finset.univ.filter (fun g : ↥C.notGates => notLayer C depth g = i)).card =
      (C.notGates.filter (fun g => wireNotDepth C g = i.val+1)).card := by
  classical
  let includeGate : ↥C.notGates ↪ Fin s := ⟨Subtype.val, Subtype.val_injective⟩
  let layer := Finset.univ.filter (fun g : ↥C.notGates => notLayer C depth g = i)
  have eq : layer.map includeGate = C.notGates.filter (fun g => wireNotDepth C g = i.val+1) := by
    ext g
    constructor
    · intro inside
      obtain ⟨t, present, rfl⟩ := Finset.mem_map.mp inside
      have atLayer := (Finset.mem_filter.mp present).2
      have same := notLayer_depth C depth t
      rw [atLayer] at same
      exact Finset.mem_filter.mpr ⟨t.property, same.symm⟩
    · intro inside
      obtain ⟨present, atDepth⟩ := Finset.mem_filter.mp inside
      let t : ↥C.notGates := ⟨g, present⟩
      have atLayer : notLayer C depth t = i := by
        apply Fin.ext
        have same := notLayer_depth C depth t
        change (notLayer C depth t).val+1 = wireNotDepth C g at same
        omega
      exact Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,atLayer⟩, rfl⟩
  rw [← eq, Finset.card_map]

private noncomputable def notBit (C : Circuit V s) (w : V → ℝ) (g : ↥C.notGates) : Bool := by
  classical
  exact decide (eval C w g.val = 1)

private theorem eval_eq_of_notBit_eq (C : Circuit V s) (w z : V → ℝ) (g : ↥C.notGates)
    (wBit : eval C w g.val = 0 ∨ eval C w g.val = 1)
    (zBit : eval C z g.val = 0 ∨ eval C z g.val = 1)
    (same : notBit C w g = notBit C z g) : eval C w g.val = eval C z g.val := by
  rcases wBit with zeroW | oneW <;> rcases zBit with zeroZ | oneZ <;>
    simp_all [notBit]

private theorem notBit_le_of_eval_le (C : Circuit V s) (w z : V → ℝ) (g : ↥C.notGates)
    (wBit : eval C w g.val = 0 ∨ eval C w g.val = 1)
    (zBit : eval C z g.val = 0 ∨ eval C z g.val = 1)
    (lower : eval C z g.val ≤ eval C w g.val) : notBit C z g ≤ notBit C w g := by
  rcases wBit with zeroW | oneW <;> rcases zBit with zeroZ | oneZ <;>
    simp_all [notBit]
  norm_num at lower

/-- Layer capacities replace the number of all Boolean signatures in the
pinned-interval argument. -/
theorem exists_pinned_depth_box (C : Circuit V s) (endpoints : Fin (r+1) → V → ℝ)
    (ordered : Monotone endpoints) (cap : Fin d → ℕ)
    (budget : C.respectsNotDepthBudget cap)
    (bits : ∀ i g, g ∈ C.notGates → eval C (endpoints i) g = 0 ∨ eval C (endpoints i) g = 1)
    (enough : (∏ i, (cap i+1)) ≤ r) :
    ∃ (i : Fin r) (D : AffineMonotone.Circuit V s),
      D.nonlinearGates = C.nonlinearGates ∧ D.output = C.output ∧
      ∀ w, endpoints i.castSucc ≤ w → w ≤ endpoints i.succ →
        ∀ g, AffineMonotone.eval D w g = eval C w g := by
  classical
  obtain ⟨depth, layerCap⟩ := budget
  let layer := notLayer C depth
  let states : Fin (r+1) → ↥C.notGates → Bool := fun a => notBit C (endpoints a)
  have bounded (i : Fin d) : (Finset.univ.filter (fun g => layer g = i)).card ≤ cap i := by
    change (Finset.univ.filter (fun g => notLayer C depth g = i)).card ≤ cap i
    rw [notLayer_card]
    exact layerCap i
  have descending (a b : Fin (r+1)) (ab : a ≤ b) (i : Fin d)
      (earlier : ∀ g, layer g < i → states a g = states b g)
      (g : ↥C.notGates) (atLayer : layer g = i) : states b g ≤ states a g := by
    apply notBit_le_of_eval_le C _ _ g (bits a g.val g.property) (bits b g.val g.property)
    apply eval_not_antitone_of_depth_eq C _ _ (ordered ab) g.val g.property
    intro j jNot shallower
    let t : ↥C.notGates := ⟨j,jNot⟩
    have earlierLayer : layer t < i := by
      have tDepth := notLayer_depth C depth t
      have gDepth := notLayer_depth C depth g
      change (layer t).val+1 = wireNotDepth C j at tDepth
      change (layer g).val+1 = wireNotDepth C g.val at gDepth
      rw [atLayer] at gDepth
      change (layer t).val < i.val
      omega
    exact eval_eq_of_notBit_eq C _ _ t (bits a j jNot) (bits b j jNot) (earlier t earlierLayer)
  obtain ⟨i, same⟩ := exists_equal_adjacent_layer_states layer states cap bounded descending enough
  have agreement (g : Fin s) (gNot : g ∈ C.notGates) :
      eval C (endpoints i.castSucc) g = eval C (endpoints i.succ) g :=
    eval_eq_of_notBit_eq C _ _ ⟨g,gNot⟩ (bits i.castSucc g gNot) (bits i.succ g gNot)
      (congrFun same ⟨g,gNot⟩)
  obtain ⟨D, dCount, dOutput, fixed⟩ := pin_box_of_endpoint_agreement C endpoints i agreement
  exact ⟨i,D,dCount,dOutput,fixed⟩

end PEqualNP.ResolutionCover.InternalNot
