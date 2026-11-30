import SharedMaxAdd
import ExtendAffineProbe

namespace PEqualNP.ResolutionCover.SharedMaxAdd

open ExplicitReal
open Polytope (point weightedScore)
open scoped BigOperators Classical

noncomputable def groupedWeight {V I : Type} (domain : Finset V) (group : V → I)
    (w : V → ℝ) (i : I) : ℝ :=
  ∑ v ∈ domain.filter (fun v => group v = i), w v

/-- Each raw weight is read once and added to its group's accumulator. All
group totals are retained as taps of a single circuit. -/
theorem exists_grouped_weight_circuit {V I : Type} (domain : Finset V) (group : V → I) :
    ∃ (s : ℕ) (C : Circuit V s) (tap : I → Fin s), UnitMaxAffine C ∧
      s = 2*domain.card+1 ∧
      ∀ w i, eval C w (tap i) = groupedWeight domain group w i := by
  classical
  induction domain using Finset.induction_on with
  | empty =>
    let Z : Circuit V 1 := ⟨fun _ => .affine 0 [], 0⟩
    refine ⟨1,Z,fun _ => 0,?_,by simp,?_⟩
    · intro j
      simp [Z, Gate.IsUnitMaxAffine]
    · intro w i
      rw [eval]
      simp [Z, groupedWeight]
  | @insert v old absent ih =>
    obtain ⟨s,P,tap,hP,size,oldSum⟩ := ih
    let raw : Gate V s := .input v
    let Q := appendGate P raw
    let add : Gate V (s+1) := .affine 0 [((tap (group v)).castSucc,unitWeight),(Fin.last s,unitWeight)]
    let C := appendGate Q add
    let wire (i : I) : Fin (s+1+1) :=
      if group v = i then Fin.last (s+1) else (tap i).castSucc.castSucc
    have shape : add.IsUnitMaxAffine := by simp [add, Gate.IsUnitMaxAffine, unitWeight]
    refine ⟨s+1+1,C,wire,unit_appendGate Q add (unit_appendGate P raw hP trivial) shape,?_,?_⟩
    · rw [Finset.card_insert_of_notMem absent, size]
      omega
    · intro w i
      have newest : eval C w (Fin.last (s+1)) =
          eval P w (tap (group v)) + w v := by
        change eval (appendGate Q add) w (Fin.last (s+1)) = _
        rw [eval_appendGate_last]
        simp only [add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Rat.cast_zero, zero_add]
        change (unitWeight.val : ℝ) * eval (appendGate P raw) w (tap (group v)).castSucc +
          (unitWeight.val : ℝ) * eval (appendGate P raw) w (Fin.last s) = _
        rw [eval_appendGate_previous, eval_appendGate_last]
        simp [raw,unitWeight]
      have existing : eval C w (tap i).castSucc.castSucc = eval P w (tap i) := by
        change eval (appendGate (appendGate P raw) add) w (tap i).castSucc.castSucc = _
        rw [eval_appendGate_previous, eval_appendGate_previous]
      by_cases member : group v = i
      · have fresh : v ∉ old.filter (fun t => group t = i) :=
          fun h => absent (Finset.mem_filter.mp h).1
        rw [show wire i = Fin.last (s+1) from ite_eq_left member, newest,
          member, oldSum, groupedWeight, groupedWeight, Finset.filter_insert, ite_eq_left member,
          Finset.sum_insert fresh, add_comm]
      · rw [show wire i = (tap i).castSucc.castSucc from ite_eq_right member,
          existing, oldSum, groupedWeight, groupedWeight, Finset.filter_insert, ite_eq_right member]

/-- The group of a row is its component together with the orientation that
selects it. Orientation false leaves the reference flags unchanged. -/
def selectingGroup {V I : Type} (index : V → I) (base : V → Bool) (v : V) : I × Bool :=
  (index v, !base v)

/-- A cover's score is a sum of exactly one precomputed group total per component. -/
theorem weightedScore_eq_grouped {V I : Type} [Fintype V] [Fintype I] (index : V → I)
    (base flags : V → Bool) (mode : I → Bool) (w : V → ℝ)
    (restore : ∀ v, flags v = (if mode (index v) then !base v else base v)) :
    weightedScore w (point flags) =
      ∑ i : I, groupedWeight Finset.univ (selectingGroup index base) w (i,mode i) := by
  classical
  let selected (v : V) : ℝ := if flags v = true then w v else 0
  have hit (v : V) : flags v = true ↔ (!base v) = mode (index v) := by
    rw [restore v]
    cases base v <;> cases mode (index v) <;> decide
  have filter (i : I) : ((Finset.univ.filter (fun v => index v = i)).filter (fun v => flags v = true)) =
      Finset.univ.filter (fun v => selectingGroup index base v = (i,mode i)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hit, selectingGroup, Prod.mk.injEq]
    constructor
    · rintro ⟨uv,selected⟩
      exact ⟨uv,by simpa only [uv] using selected⟩
    · rintro ⟨uv,selected⟩
      exact ⟨uv,by simpa only [uv] using selected⟩
  calc
    weightedScore w (point flags) = ∑ v, selected v := by
      apply Finset.sum_congr rfl
      intro v _
      cases h : flags v <;> simp [point,selected,h]
    _ = ∑ i : I, ∑ v ∈ Finset.univ.filter (fun v => index v = i), selected v :=
      (Finset.sum_fiberwise Finset.univ index selected).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change (∑ v ∈ Finset.univ.filter (fun v => index v = i),
        if flags v = true then w v else 0) = _
      rw [← Finset.sum_filter, filter, groupedWeight]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext v
      simp only [Finset.mem_filter]

end PEqualNP.ResolutionCover.SharedMaxAdd
