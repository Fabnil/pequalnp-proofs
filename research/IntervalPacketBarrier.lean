import Mathlib

open Finset

namespace IntervalPacketBarrier

def mixed {X : Type*} [Add X] (vs : List X) (f : X → ZMod 2) (x : X) :
    ZMod 2 :=
  match vs with
  | [] => f x
  | v :: rest => mixed rest f (x + v) + mixed rest f x

theorem mixed_congr_on_block {X B : Type*} [Add X]
    (loc : X → B) (vs : List X) (f g : X → ZMod 2) (b : B)
    (stable : ∀ v ∈ vs, ∀ x, loc (x + v) = loc x)
    (agree : ∀ x, loc x = b → f x = g x)
    (x : X) (hx : loc x = b) : mixed vs f x = mixed vs g x := by
  induction vs generalizing x with
  | nil => exact agree x hx
  | cons v rest ih =>
      have htail : ∀ u ∈ rest, ∀ y, loc (y + u) = loc y :=
        fun u hu => stable u (List.mem_cons_of_mem v hu)
      have hy : loc (x + v) = b := (stable v (by simp) x).trans hx
      simp only [mixed, ih htail (x + v) hy, ih htail x hx]

theorem mixed_support_card_le {X B : Type*} [Add X] [Fintype X]
    [DecidableEq X] [DecidableEq B]
    (loc : X → B) (vs : List X) (f : X → ZMod 2)
    (bad : Finset B) (blockSize : ℕ)
    (stable : ∀ v ∈ vs, ∀ x, loc (x + v) = loc x)
    (size : ∀ b, (univ.filter fun x => loc x = b).card ≤ blockSize)
    (template : ∀ b ∉ bad, ∃ g : X → ZMod 2,
      (∀ x, loc x = b → f x = g x) ∧ (∀ x, mixed vs g x = 0)) :
    (univ.filter fun x => mixed vs f x ≠ 0).card ≤ bad.card * blockSize := by
  have hsub : (univ.filter fun x => mixed vs f x ≠ 0) ⊆
      bad.biUnion (fun b => univ.filter fun x => loc x = b) := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    have hbad : loc x ∈ bad := by
      by_contra hn
      obtain ⟨g, hagree, hvanish⟩ := template (loc x) hn
      exact hx' ((mixed_congr_on_block loc vs f g (loc x) stable hagree x rfl).trans
        (hvanish x))
    exact mem_biUnion.mpr ⟨loc x, hbad, by simp⟩
  calc
    (univ.filter fun x => mixed vs f x ≠ 0).card ≤
        (bad.biUnion (fun b => univ.filter fun x => loc x = b)).card :=
      card_le_card hsub
    _ ≤ ∑ b ∈ bad, (univ.filter fun x => loc x = b).card := card_biUnion_le
    _ ≤ ∑ _ ∈ bad, blockSize := sum_le_sum fun b _ => size b
    _ = bad.card * blockSize := by simp

/-- Each cut internal to an aligned block is charged to just that block. -/
theorem broken_blocks_le_cuts (W : ℕ) (hW : 0 < W)
    (broken cuts : Finset ℕ)
    (charge : ∀ b ∈ broken, ∃ c ∈ cuts, b * W < c ∧ c < (b + 1) * W) :
    broken.card ≤ cuts.card := by
  have h : broken ⊆ cuts.image (fun c => c / W) := by
    intro b hb
    obtain ⟨c, hc, hlo, hhi⟩ := charge b hb
    refine mem_image.mpr ⟨c, hc, le_antisymm ?_ ?_⟩
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hW).2 hhi)
    · exact (Nat.le_div_iff_mul_le hW).2 hlo.le
  exact (card_le_card h).trans card_image_le

theorem boundary_and_exceptions (W : ℕ) (hW : 0 < W)
    (broken cuts exceptions : Finset ℕ)
    (charge : ∀ b ∈ broken, (∃ c ∈ cuts, b * W < c ∧ c < (b + 1) * W) ∨
      ∃ e ∈ exceptions, e / W = b) :
    broken.card ≤ cuts.card + exceptions.card := by
  have h : broken ⊆ (cuts.image (fun c => c / W)) ∪
      (exceptions.image (fun e => e / W)) := by
    intro b hb
    rcases charge b hb with ⟨c, hc, hlo, hhi⟩ | ⟨e, he, hb'⟩
    · apply mem_union_left
      refine mem_image.mpr ⟨c, hc, le_antisymm ?_ ?_⟩
      · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hW).2 hhi)
      · exact (Nat.le_div_iff_mul_le hW).2 hlo.le
    · exact mem_union_right _ (mem_image.mpr ⟨e, he, hb'⟩)
  calc
    broken.card ≤ ((cuts.image (fun c => c / W)) ∪
        (exceptions.image (fun e => e / W))).card := card_le_card h
    _ ≤ (cuts.image (fun c => c / W)).card +
        (exceptions.image (fun e => e / W)).card := card_union_le _ _
    _ ≤ cuts.card + exceptions.card := Nat.add_le_add card_image_le card_image_le

def unitWeightForm {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) : ZMod 2 :=
  (∑ i, x i) * (∑ i, y i) + ∑ i, x i * y i

theorem unitWeightForm_alternating {ι : Type*} [Fintype ι]
    (x : ι → ZMod 2) : unitWeightForm x x = 0 := by
  have hsq : ∀ z : ZMod 2, z * z = z := by decide
  have hself : ∀ z : ZMod 2, z + z = 0 := by decide
  simp only [unitWeightForm, hsq, hself]

theorem unitWeightForm_radical {ι : Type*} [Fintype ι]
    (x : ι → ZMod 2) (hodd : (Fintype.card ι : ZMod 2) = 1) :
    (∀ y, unitWeightForm x y = 0) ↔ ∃ c, ∀ i, x i = c := by
  classical
  have hcancel : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  constructor
  · intro h
    refine ⟨∑ i, x i, ?_⟩
    intro i
    let e : ι → ZMod 2 := fun j => if j = i then 1 else 0
    have hi := h e
    have hunit : (∑ j, e j) = 1 := by simp [e]
    have hx : (∑ j, x j * e j) = x i := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hne
        simp [e, hne]
      · simp
    rw [unitWeightForm, hunit, mul_one, hx, hcancel] at hi
    exact hi.symm
  · rintro ⟨c, hc⟩ y
    rw [show x = fun _ => c by funext i; exact hc i]
    rw [unitWeightForm]
    simp only [sum_const, card_univ, nsmul_eq_mul, hodd, one_mul]
    rw [← Finset.mul_sum]
    exact (hcancel _ _).mpr rfl

end IntervalPacketBarrier
