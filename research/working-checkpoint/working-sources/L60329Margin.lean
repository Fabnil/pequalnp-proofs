import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset

namespace PEqualNP.Outside.L_meta_60329_aux

theorem overlap_le_margin {n : Nat} (w : Finset (Fin n) → Nat) (i : Fin n)
    (P : Finset (Fin n) → Prop) [DecidablePred P]
    (hit : ∀ x, i ∉ x → P x ∨ P (insert i x)) :
    ((Finset.univ.filter fun x : Finset (Fin n) => i ∉ x).sum fun x =>
      min (w x) (w (insert i x))) ≤ (((Finset.univ.filter fun x => 0 < w x).filter P).sum w) := by
  let lows := Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x)
  let choose (x : Finset (Fin n)) := if P x then x else insert i x
  let all := Finset.univ.filter P
  let positive := (Finset.univ.filter fun x => 0 < w x).filter P
  change (lows.sum fun x => min (w x) (w (insert i x))) ≤ positive.sum w
  have chooseErase (x : Finset (Fin n)) (hx : x ∈ lows) : (choose x).erase i = x := by
    have absent := (Finset.mem_filter.mp hx).2
    by_cases hp : P x
    · simpa [choose, hp] using Finset.erase_eq_of_notMem absent
    · simpa [choose, hp] using Finset.erase_insert absent
  have injective : Set.InjOn choose ↑lows := by
    intro x hx y hy equal
    simpa only [chooseErase x hx, chooseErase y hy] using congrArg (fun z => z.erase i) equal
  have included : lows.image choose ⊆ all := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hp : P x
    · simp [choose, hp]
    · simpa [choose, hp] using (hit x (Finset.mem_filter.mp hx).2).resolve_left hp
  have smaller : positive ⊆ all := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have zero (x : Finset (Fin n)) (hx : x ∈ all) (outside : x ∉ positive) : w x = 0 := by
    by_contra h
    exact outside (Finset.mem_filter.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero h⟩, (Finset.mem_filter.mp hx).2⟩)
  calc
    _ ≤ lows.sum (fun x => w (choose x)) := Finset.sum_le_sum fun x _ => by
      by_cases hp : P x
      · simp [choose, hp]
      · simp [choose, hp]
    _ = (lows.image choose).sum w := (Finset.sum_image injective).symm
    _ ≤ all.sum w := Finset.sum_le_sum_of_subset_of_nonneg included (fun _ _ _ => Nat.zero_le _)
    _ = positive.sum w := (Finset.sum_subset smaller zero).symm

end PEqualNP.Outside.L_meta_60329_aux
