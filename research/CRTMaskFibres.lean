import Mathlib

open scoped BigOperators

namespace CRTMaskFibres

theorem attained_checkerboard {Point Row Col : Type*} [Fintype Point] [Nonempty Point]
    [DecidableEq Row] [DecidableEq Col]
    (row : Point → Row) (col : Point → Col) (mask : Row → Col → Bool)
    (row_has_false : ∀ x, ∃ y, row y = row x ∧ mask (row y) (col y) = false)
    (col_has_true : ∀ x, ∃ y, col y = col x ∧ mask (row y) (col y) = true) :
    ∃ r₀ r₁ c₀ c₁, r₀ ≠ r₁ ∧ c₀ ≠ c₁ ∧
      mask r₀ c₀ = true ∧ mask r₀ c₁ = false ∧
      mask r₁ c₀ = false ∧ mask r₁ c₁ = true := by
  classical
  let columns := Finset.univ.image col
  let accepted (r : Row) := columns.filter (fun c => mask r c = true)
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset Point)
    (fun x => (accepted (row x)).card) Finset.univ_nonempty
  obtain ⟨u, hu, hfalse⟩ := row_has_false x
  obtain ⟨v, hv, htrue⟩ := col_has_true u
  have hx : mask (row x) (col u) = false := by simpa only [hu] using hfalse
  have hy : mask (row v) (col u) = true := by simpa only [hv] using htrue
  have hpositive : col u ∈ accepted (row v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩, hy⟩
  have hnegative : col u ∉ accepted (row x) := by simp [accepted, hx]
  have hextra : ∃ c ∈ accepted (row x), c ∉ accepted (row v) := by
    by_contra! hnone
    have hlt : accepted (row x) ⊂ accepted (row v) :=
      (Finset.ssubset_iff_of_subset hnone).mpr ⟨col u, hpositive, hnegative⟩
    exact (Nat.not_lt_of_ge (hmax v (Finset.mem_univ _))) (Finset.card_lt_card hlt)
  obtain ⟨c, hc, hn⟩ := hextra
  have hleft := (Finset.mem_filter.mp hc).2
  have hright : mask (row v) c = false := by
    cases h : mask (row v) c with
    | false => rfl
    | true => exact (hn (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, h⟩)).elim
  refine ⟨row x, row v, c, col u, ?_, ?_, hleft, hx, hright, hy⟩
  · intro h
    rw [h] at hx
    exact Bool.false_ne_true (hx.symm.trans hy)
  · intro h
    rw [h] at hleft
    exact Bool.false_ne_true (hx.symm.trans hleft)

theorem card_le_mul_of_shared_fibres {Point Key : Type*} [DecidableEq Point] [DecidableEq Key]
    (anchor disagreement : Finset Point) (key : Point → Key) (bound : ℕ)
    (find_disagreement : ∀ x ∈ anchor, ∃ e ∈ disagreement, key x = key e)
    (fibre_bound : ∀ k, (anchor.filter (fun x => key x = k)).card ≤ bound) :
    anchor.card ≤ bound * disagreement.card := by
  let fibre (e : Point) := anchor.filter (fun x => key x = key e)
  have hsub : anchor ⊆ disagreement.biUnion fibre := by
    intro x hx
    obtain ⟨e, he, hkey⟩ := find_disagreement x hx
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hx, hkey⟩⟩
  calc
    anchor.card ≤ (disagreement.biUnion fibre).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ disagreement, (fibre e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ disagreement, bound := Finset.sum_le_sum (fun e _ => fibre_bound (key e))
    _ = bound * disagreement.card := by simp [Nat.mul_comm]

end CRTMaskFibres

#print axioms CRTMaskFibres.attained_checkerboard
#print axioms CRTMaskFibres.card_le_mul_of_shared_fibres
