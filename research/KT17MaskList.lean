import Mathlib
import PEqualNP.Defs.Base
import PEqualNP.Defs.CircuitLowerBounds

open PEqualNP.CircuitLowerBounds

namespace KT17MaskList

def mask {n k : ℕ} (c : Fin n → Fin k) (j : Fin k) : List Bool :=
  List.ofFn (fun i => decide (c i = j))

def masks {n k : ℕ} (c : Fin n → Fin k) : List (List Bool) :=
  List.ofFn (mask c)

def chosen {n : ℕ} (u : Finset (Fin n)) (b : List Bool) : Finset (Fin n) :=
  u.filter (fun i => b.getD i.val false = true)

theorem chosen_mask {n k : ℕ} (u : Finset (Fin n)) (c : Fin n → Fin k) (j : Fin k) :
    chosen u (mask c j) = u.filter (fun i => c i = j) := by
  ext i
  simp [chosen, mask, List.getD_eq_getElem?_getD]

theorem mask_mem_masks {n k : ℕ} (c : Fin n → Fin k) (j : Fin k) :
    mask c j ∈ masks c := by
  simp [masks]

theorem select_largest {n k : ℕ} (u : Finset (Fin n)) (c : Fin n → Fin k)
    (hu : u.Nonempty) :
    ∃ j : Fin k, (chosen u (mask c j)).Nonempty ∧
      u.card ≤ k * (chosen u (mask c j)).card := by
  let size (j : Fin k) := (chosen u (mask c j)).card
  obtain ⟨i, hi⟩ := hu
  have inhabited : (Finset.univ : Finset (Fin k)).Nonempty := ⟨c i, Finset.mem_univ _⟩
  obtain ⟨j, _, maxJ⟩ := Finset.exists_max_image Finset.univ size inhabited
  have positive : 0 < size (c i) := by
    dsimp [size]
    rw [chosen_mask]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  refine ⟨j, Finset.card_pos.mp (positive.trans_le (maxJ _ (Finset.mem_univ _))), ?_⟩
  calc
    u.card = ∑ col : Fin k, size col := by
      simp only [size, chosen_mask]
      exact Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _col : Fin k, size j := Finset.sum_le_sum (fun col h => maxJ col h)
    _ = k * size j := by simp

set_option exponentiation.threshold 1000 in
theorem mask_list_guarantee {n k D : ℕ} (a : Fin (n*n) → Bool)
    (c : Fin n → Fin k) (u : Finset (Fin n))
    (proper : ∀ i j : Fin n, (List.ofFn a).getD (i.val * n + j.val) false = true → c i ≠ c j)
    (growth : n^198 < u.card^500) (bound : k^1000 ≤ D*n^198) :
    ∃ b : List Bool, b ∈ masks c ∧
      (∀ i j : Fin n, i ∈ chosen u b → j ∈ chosen u b →
        (List.ofFn a).getD (i.val * n + j.val) false = false) ∧
      (chosen u b).Nonempty ∧ (u.card / (chosen u b).card)^1000 ≤ D*n^198 := by
  have hu : u.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have zero : u.card = 0 := by omega
    simp [zero] at growth
  obtain ⟨j, positive, size⟩ := select_largest u c hu
  refine ⟨mask c j, mask_mem_masks c j, ?_, positive, ?_⟩
  · intro i l hi hl
    rw [chosen_mask] at hi hl
    cases h : (List.ofFn a).getD (i.val * n + l.val) false
    · rfl
    · exact False.elim (proper i l h
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hl).2.symm))
  · have div_le : u.card / (chosen u (mask c j)).card ≤ k := by
      have hpos := Finset.card_pos.mpr positive
      apply (Nat.div_le_iff_le_mul hpos).mpr
      omega
    exact (Nat.pow_le_pow_left div_le _).trans bound

set_option exponentiation.threshold 1000 in
/-- The compiler takes the adjacency prefix only. The mask must be present in
the input but need not be inspected by the compiler. A full color-class list
already has the exact independent-set output guarantee. -/
theorem ratio_parent_of_mask_compiler
    (h : ∃ (f : List Bool → List Bool) (D : ℕ),
      PEqualNP.Library.ComputableInPolyTime id id f ∧
      ∀ (n : ℕ) (a : Fin (n*n) → Bool) (tail : List Bool),
        (∀ i : ℕ, i < n → (List.ofFn a).getD (i * n + i) false = false) →
        (∀ i j : ℕ, i < n → j < n →
          (List.ofFn a).getD (i * n + j) false = (List.ofFn a).getD (j * n + i) false) →
        (∃ c : ℕ → Fin 3, ∀ i j : ℕ, i < n → j < n →
          (List.ofFn a).getD (i * n + j) false = true → c i ≠ c j) →
        ∃ (k : ℕ) (c : Fin n → Fin k), k^1000 ≤ D*n^198 ∧
          (∀ i j : Fin n, (List.ofFn a).getD (i.val * n + j.val) false = true → c i ≠ c j) ∧
          f ((encodeNat n ++ List.ofFn a) ++ tail) =
            encodeList (encodeList (fun b : Bool => [b])) (masks c)) :
    ∃ (f : List Bool → List Bool) (D : ℕ),
      PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f ∧
      let E := encodeList (encodeList (fun b : Bool => [b]))
      ∀ (n : ℕ) (a : Fin (n*n) → Bool) (u : Finset (Fin n)),
        let x := (encodeNat n ++ List.ofFn a) ++ List.ofFn (fun j : Fin n => decide (j ∈ u))
        let V := fun b : List Bool => u.filter (fun i => b.getD i.val false = true)
        let I := fun b : List Bool => ∀ i j : Fin n, i ∈ V b → j ∈ V b →
          (List.ofFn a).getD (i.val * n + j.val) false = false
        (∀ i : ℕ, i < n → (List.ofFn a).getD (i * n + i) false = false) →
        (∀ i j : ℕ, i < n → j < n →
          (List.ofFn a).getD (i * n + j) false = (List.ofFn a).getD (j * n + i) false) →
        (∃ c : ℕ → Fin 3, ∀ i j : ℕ, i < n → j < n →
          (List.ofFn a).getD (i * n + j) false = true → c i ≠ c j) →
        (∀ i : Fin n, n ^ 599 ≤ (Finset.univ.filter fun j : Fin n =>
          (List.ofFn a).getD (i.val * n + j.val) false = true).card ^ 1000) →
        n^198 < u.card^500 →
        ∃ (L : List (List Bool)) (b : List Bool), f x = E L ∧ b ∈ L ∧ I b ∧ (V b).Nonempty ∧
          (u.card / (V b).card)^1000 ≤ D*n^198 := by
  obtain ⟨f, D, time, color⟩ := h
  refine ⟨f, D, time, ?_⟩
  dsimp only
  intro n a u diagonal symmetric legal _degree growth
  obtain ⟨k, c, bound, proper, output⟩ :=
    color n a (List.ofFn (fun j : Fin n => decide (j ∈ u))) diagonal symmetric legal
  obtain ⟨b, member, independent, positive, inequality⟩ :=
    mask_list_guarantee a c u proper growth bound
  exact ⟨masks c, b, output, member, independent, positive, inequality⟩

end KT17MaskList
