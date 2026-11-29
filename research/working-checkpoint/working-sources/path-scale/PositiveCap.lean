import RelativeDeficitAssignment

namespace PEqualNP.ResolutionCover.PathScale

open scoped BigOperators

noncomputable def cap (T x : ℝ) : ℝ := min T x

theorem cap_of_le {T x : ℝ} (h : x ≤ T) : cap T x = x := min_eq_right h

theorem cap_of_ge {T x : ℝ} (h : T ≤ x) : cap T x = T := min_eq_left h

theorem cap_le (T x : ℝ) : cap T x ≤ T := min_le_left T x

theorem cap_nonneg {T x : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) : 0 ≤ cap T x :=
  le_min hT hx

theorem cap_idem (T x : ℝ) : cap T (cap T x) = cap T x := cap_of_le (cap_le T x)

theorem cap_mul_of_one_le {T x c : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) (hc : 1 ≤ c) :
    cap T (c * cap T x) = cap T (c * x) := by
  by_cases h : x ≤ T
  · rw [cap_of_le h]
  · have hTx : T ≤ x := le_of_not_ge h
    have hTc : T ≤ c * T := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hT
    have hxc : x ≤ c * x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hx
    rw [cap_of_ge hTx, cap_of_ge hTc, cap_of_ge (hTx.trans hxc)]

theorem cap_mul_congr {T x y c : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 1 ≤ c) (agree : cap T x = cap T y) : cap T (c * x) = cap T (c * y) := by
  rw [← cap_mul_of_one_le hT hx hc, ← cap_mul_of_one_le hT hy hc, agree]

theorem cap_add_caps {T x y : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cap T (cap T x + cap T y) = cap T (x + y) := by
  by_cases hxt : x ≤ T
  · by_cases hyt : y ≤ T
    · rw [cap_of_le hxt, cap_of_le hyt]
    · have hty : T ≤ y := le_of_not_ge hyt
      have hcap : T ≤ x + T := by linarith
      have hsum : T ≤ x + y := by linarith
      rw [cap_of_le hxt, cap_of_ge hty, cap_of_ge hcap, cap_of_ge hsum]
  · have htx : T ≤ x := le_of_not_ge hxt
    have hcap : T ≤ T + cap T y := le_add_of_nonneg_right (cap_nonneg hT hy)
    have hsum : T ≤ x + y := by linarith
    rw [cap_of_ge htx, cap_of_ge hcap, cap_of_ge hsum]

theorem cap_add_congr {T x y x' y' : ℝ} (hT : 0 ≤ T)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
    (agreeX : cap T x = cap T x') (agreeY : cap T y = cap T y') :
    cap T (x + y) = cap T (x' + y') := by
  calc
    cap T (x + y) = cap T (cap T x + cap T y) := (cap_add_caps hT hx hy).symm
    _ = cap T (cap T x' + cap T y') := by rw [agreeX, agreeY]
    _ = cap T (x' + y') := cap_add_caps hT hx' hy'

theorem cap_sum {ι : Type*} (I : Finset ι) {T : ℝ} {x y : ι → ℝ} (hT : 0 ≤ T)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hy : ∀ i ∈ I, 0 ≤ y i)
    (agree : ∀ i ∈ I, cap T (x i) = cap T (y i)) :
    cap T (∑ i ∈ I, x i) = cap T (∑ i ∈ I, y i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    have hxI : ∀ j ∈ I, 0 ≤ x j := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hyI : ∀ j ∈ I, 0 ≤ y j := fun j hj => hy j (Finset.mem_insert_of_mem hj)
    exact cap_add_congr hT (hx i (Finset.mem_insert_self ..)) (Finset.sum_nonneg hxI)
      (hy i (Finset.mem_insert_self ..)) (Finset.sum_nonneg hyI) (agree i (Finset.mem_insert_self ..))
      (ih hxI hyI (fun j hj => agree j (Finset.mem_insert_of_mem hj)))

theorem cap_min (T x y : ℝ) : cap T (min x y) = min (cap T x) (cap T y) := by
  rcases le_total x y with h | h
  · have hcap : cap T x ≤ cap T y := min_le_min le_rfl h
    rw [min_eq_left h, min_eq_left hcap]
  · have hcap : cap T y ≤ cap T x := min_le_min le_rfl h
    rw [min_eq_right h, min_eq_right hcap]

theorem cap_min_congr {T x x' y y' : ℝ}
    (agreeX : cap T x = cap T x') (agreeY : cap T y = cap T y') :
    cap T (min x y) = cap T (min x' y') := by
  rw [cap_min T x y, cap_min T x' y', agreeX, agreeY]

theorem cap_weightedBit (T c : ℝ) (x : Bool) :
    cap T (c * MonotoneReal.bitValue x) = cap T (cap T c * MonotoneReal.bitValue x) := by
  cases x <;> simp [MonotoneReal.bitValue, cap_idem]

end PEqualNP.ResolutionCover.PathScale
