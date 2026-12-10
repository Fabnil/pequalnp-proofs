import Mathlib

namespace PEqualNP.Research.QuantifiedIntervalFlags

theorem intervalUpdate_monotone {A : Type*} [LinearOrder A] {lo hi : A}
    (f : A → A) (ordered : MonotoneOn f (Set.Icc lo hi))
    (closed : Set.MapsTo f (Set.Icc lo hi) (Set.Icc lo hi)) :
    Monotone (fun x => if lo ≤ x ∧ x ≤ hi then f x else x) := by
  intro x y le
  by_cases xin : lo ≤ x ∧ x ≤ hi
  · by_cases yin : lo ≤ y ∧ y ≤ hi
    · simpa only [ite_eq_left xin, ite_eq_left yin] using ordered xin yin le
    · have above : hi < y := lt_of_not_ge fun h => yin ⟨xin.1.trans le, h⟩
      simp only [ite_eq_left xin, ite_eq_right yin]
      exact (closed xin).2.trans above.le
  · by_cases yin : lo ≤ y ∧ y ≤ hi
    · have below : x < lo := lt_of_not_ge fun h => xin ⟨h, le.trans yin.2⟩
      simp only [ite_eq_right xin, ite_eq_left yin]
      exact below.le.trans (closed yin).1
    · simpa only [ite_eq_right xin, ite_eq_right yin] using le

theorem fold_children_sticky {State : Type*}
    (flag default ready zero one : State) (absorbing : Bool)
    (reset promote : State → State) (children : List (State → State))
    (verdict : (State → State) → Bool)
    (resetFlag : reset flag = flag) (resetDefault : reset default = ready)
    (promoteFlag : promote flag = flag)
    (promoteVerdict : ∀ b : Bool,
      promote (if b then one else zero) = if b = absorbing then flag else default)
    (childFlag : ∀ child ∈ children, child flag = flag)
    (childReady : ∀ child ∈ children, child ready = if verdict child then one else zero) :
    children.foldl (fun state child => promote (child (reset state))) default =
      if children.any (fun child => verdict child == absorbing) then flag else default := by
  have flagged (xs : List (State → State)) (preserves : ∀ child ∈ xs, child flag = flag) :
      xs.foldl (fun state child => promote (child (reset state))) flag = flag := by
    induction xs with
    | nil => rfl
    | cons child rest ih =>
      have atFlag := preserves child (by simp)
      rw [List.foldl_cons, resetFlag, atFlag, promoteFlag]
      exact ih fun next present => preserves next (List.mem_cons_of_mem child present)
  induction children with
  | nil => rfl
  | cons child rest ih =>
    have restFlag : ∀ next ∈ rest, next flag = flag :=
      fun next present => childFlag next (List.mem_cons_of_mem child present)
    have restReady : ∀ next ∈ rest, next ready = if verdict next then one else zero :=
      fun next present => childReady next (List.mem_cons_of_mem child present)
    have next :=
      childReady child (by simp)
    simp only [List.foldl_cons, List.any_cons, resetDefault, next, promoteVerdict]
    by_cases same : verdict child = absorbing
    · simpa [same] using flagged rest restFlag
    · simpa [same] using ih restFlag restReady

end PEqualNP.Research.QuantifiedIntervalFlags

#print axioms PEqualNP.Research.QuantifiedIntervalFlags.intervalUpdate_monotone
#print axioms PEqualNP.Research.QuantifiedIntervalFlags.fold_children_sticky
