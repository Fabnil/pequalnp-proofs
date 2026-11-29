import PEqualNP.Defs

namespace AffineLeafCube

def difference {α : Type*} [DecidableEq α] (score : Finset α → Int) (T : Finset α) : Int :=
  T.powerset.sum (fun U => (-1 : Int) ^ (T.card - U.card) * score U)

private theorem difference_insert {α : Type*} [DecidableEq α] (score : Finset α → Int)
    {a : α} {T : Finset α} (ha : a ∉ T) :
    difference score (insert a T) = difference (fun U => score (insert a U) - score U) T := by
  unfold difference
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro U hU
  have sub := Finset.mem_powerset.mp hU
  have absent : a ∉ U := fun h => ha (sub h)
  have size := Finset.card_le_card sub
  have exp : T.card + 1 - U.card = (T.card - U.card) + 1 := by omega
  simp only [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem absent,
    Nat.add_sub_add_right, exp, pow_succ]
  ring

private theorem difference_constant {α : Type*} [DecidableEq α] {T : Finset α}
    (nonempty : T.Nonempty) (b : Int) : difference (fun _ => b) T = 0 := by
  obtain ⟨a, ha⟩ := nonempty
  rw [← Finset.insert_erase ha, difference_insert _ (Finset.notMem_erase _ _)]
  simp [difference]

theorem difference_affine {α : Type*} [DecidableEq α] {T : Finset α} (large : 2 ≤ T.card)
    (b : Int) (w : α → Int) : difference (fun U => b + U.sum w) T = 0 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have nonempty : (T.erase a).Nonempty := Finset.card_pos.mp (by
    have count := Finset.card_erase_add_one ha
    omega)
  rw [← Finset.insert_erase ha, difference_insert _ (Finset.notMem_erase _ _)]
  calc
    _ = difference (fun _ => w a) (T.erase a) := by
      unfold difference
      apply Finset.sum_congr rfl
      intro U hU
      have absent : a ∉ U := fun h => Finset.notMem_erase a T (Finset.mem_powerset.mp hU h)
      dsimp only
      rw [Finset.sum_insert absent]
      ring
    _ = 0 := difference_constant nonempty (w a)

theorem nonaffine_downset_cube {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} (down : ∀ {U T : Finset α}, U ⊆ T → T ∈ D → U ∈ D)
    (score : Finset α → Int)
    (bad : ¬ ∃ (b : Int) (w : α → Int), ∀ T ∈ D, score T = b + T.sum w) :
    ∃ T ∈ D, 2 ≤ T.card ∧ difference score T ≠ 0 := by
  classical
  let w : α → Int := fun e => score {e} - score ∅
  let affine : Finset α → Int := fun T => score ∅ + T.sum w
  have fail : ∃ T ∈ D, score T ≠ affine T := by
    by_contra! same
    exact bad ⟨score ∅, w, same⟩
  let atSize (k : Nat) : Prop := ∃ T ∈ D, T.card = k ∧ score T ≠ affine T
  have ex : ∃ k, atSize k := by
    obtain ⟨T, hT, hne⟩ := fail
    exact ⟨T.card, T, hT, rfl, hne⟩
  obtain ⟨T, hT, hmin, different⟩ := Nat.find_spec ex
  have large : 2 ≤ T.card := by
    by_contra! hsmall
    have small : T.card = 0 ∨ T.card = 1 := by omega
    rcases small with empty | one
    · have he := Finset.card_eq_zero.mp empty
      rw [he] at different
      exact different (by simp [affine])
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp one
      apply different
      simp only [affine, w, Finset.sum_singleton]
      omega
  have smaller (U : Finset α) (sub : U ⊆ T) (ne : U ≠ T) : score U = affine U := by
    by_contra wrong
    have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
    have least := Nat.find_min' ex (show atSize U.card from ⟨U, down sub hT, rfl, wrong⟩)
    omega
  have point : difference (fun U => score U - affine U) T = score T - affine T := by
    unfold difference
    calc
      _ = (-1 : Int) ^ (T.card - T.card) * (score T - affine T) :=
        Finset.sum_eq_single_of_mem T (Finset.mem_powerset.mpr Finset.Subset.rfl) (by
          intro U hm ne
          dsimp only
          rw [smaller U (Finset.mem_powerset.mp hm) ne, sub_self, mul_zero])
      _ = _ := by simp
  have split : difference (fun U => score U - affine U) T = difference score T - difference affine T := by
    simp only [difference, mul_sub, Finset.sum_sub_distrib]
  have vanish : difference affine T = 0 := difference_affine large (score ∅) w
  rw [split, vanish, sub_zero] at point
  exact ⟨T, hT, large, fun h => different (sub_eq_zero.mp (point.symm.trans h))⟩

end AffineLeafCube
