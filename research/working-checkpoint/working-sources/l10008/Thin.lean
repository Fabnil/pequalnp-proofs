namespace RectangleJoint

open RectangleReadPairs
open scoped BigOperators

variable {P L : Type*}

def rowThin (inc : P → L → Prop) (r : Finset P × Finset L) : Prop :=
  ∃ l, ∀ p ∈ r.1, inc p l

def colThin (inc : P → L → Prop) (r : Finset P × Finset L) : Prop :=
  ∃ p, ∀ l ∈ r.2, inc p l

/-- A common line and the individual lines through the chosen points
exclude exactly five additional lines per point. -/
theorem thin_shore_bound [Fintype L] [DecidableEq L] (inc : P → L → Prop)
    [DecidableRel inc] (total : Fintype.card L = 31)
    (degree : ∀ p, (Finset.univ.filter fun l => inc p l).card = 6)
    (unique : ∀ p q l m, p ≠ q → inc p l → inc q l → inc p m → inc q m → l = m)
    {r : Finset P × Finset L} (zero : ZeroRectangle inc r)
    (nonempty : r.1.Nonempty) (thin : rowThin inc r) :
    r.2.card + 5*r.1.card ≤ 30 := by
  obtain ⟨c, hc⟩ := thin
  obtain ⟨p₀, hp₀⟩ := nonempty
  let others (p : P) := (Finset.univ.filter fun l => inc p l).erase c
  have othersCard (p : P) (hp : p ∈ r.1) : (others p).card = 5 := by
    have hpc : c ∈ (Finset.univ.filter fun l => inc p l) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc p hp⟩
    change ((Finset.univ.filter fun l => inc p l).erase c).card = 5
    rw [Finset.card_erase_of_mem hpc, degree]
  have separated : (r.1 : Set P).PairwiseDisjoint others := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro l hlp hlq
    have hpc := hc p hp
    have hqc := hc q hq
    have hpl : inc p l := (Finset.mem_filter.mp (Finset.mem_erase.mp hlp).2).2
    have hql : inc q l := (Finset.mem_filter.mp (Finset.mem_erase.mp hlq).2).2
    exact (Finset.mem_erase.mp hlp).1 (unique p q l c hpq hpl hql hpc hqc)
  let excluded := r.1.biUnion others
  have count : excluded.card = 5*r.1.card := by
    change (r.1.biUnion others).card = 5*r.1.card
    rw [Finset.card_biUnion separated]
    calc
      ∑ p ∈ r.1, (others p).card = ∑ _p ∈ r.1, 5 := Finset.sum_congr rfl othersCard
      _ = _ := by simp [Nat.mul_comm]
  have avoiding : Disjoint r.2 excluded := by
    apply Finset.disjoint_left.mpr
    intro l hl he
    obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.mp he
    exact zero p hp l hl (Finset.mem_filter.mp (Finset.mem_erase.mp hp').2).2
  have sub : r.2 ∪ excluded ⊆ (Finset.univ : Finset L).erase c := by
    intro l hl
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rcases Finset.mem_union.mp hl with hl | hl
    · intro heq
      exact zero p₀ hp₀ l hl (heq.symm ▸ hc p₀ hp₀)
    · obtain ⟨p, _, hp'⟩ := Finset.mem_biUnion.mp hl
      exact (Finset.mem_erase.mp hp').1
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint avoiding, count,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, total] at bound
  exact bound

private theorem area_of_shore {s t : Nat} (bound : t+5*s ≤ 30) : s*t ≤ 45 := by
  have cap : s < 7 := by omega
  interval_cases s <;> omega

variable {r : Finset (Fin 31) × Finset (Fin 31)}

theorem row_thin_shore (zero : ZeroRectangle incident r)
    (nonempty : r.1.Nonempty) (thin : rowThin incident r) :
    r.2.card + 5*r.1.card ≤ 30 :=
  thin_shore_bound incident (Fintype.card_fin 31) rowCount
    (orderFiveRowGeometry incident rowCount commonLineCount).2.1 zero nonempty thin

theorem col_thin_shore (zero : ZeroRectangle incident r)
    (nonempty : r.2.Nonempty) (thin : colThin incident r) :
    r.1.card + 5*r.2.card ≤ 30 := by
  let inc := fun l p => incident p l
  have zeroSwap : ZeroRectangle inc r.swap := fun l hl p hp => zero p hp l hl
  exact thin_shore_bound inc (Fintype.card_fin 31) columnCount
    (orderFiveRowGeometry inc columnCount commonPointCount).2.1 zeroSwap nonempty thin

theorem row_thin_area (zero : ZeroRectangle incident r) (thin : rowThin incident r) :
    r.1.card*r.2.card ≤ 45 := by
  by_cases hn : r.1.Nonempty
  · exact area_of_shore (row_thin_shore zero hn thin)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem col_thin_area (zero : ZeroRectangle incident r) (thin : colThin incident r) :
    r.1.card*r.2.card ≤ 45 := by
  by_cases hn : r.2.Nonempty
  · exact Nat.mul_comm _ _ ▸ area_of_shore (col_thin_shore zero hn thin)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem both_thin_area (zero : ZeroRectangle incident r) (row : rowThin incident r)
    (col : colThin incident r) : r.1.card*r.2.card ≤ 25 := by
  by_cases hs : r.1.Nonempty
  · by_cases ht : r.2.Nonempty
    · have hs' := Finset.card_pos.mpr hs
      have ht' := Finset.card_pos.mpr ht
      have left := row_thin_shore zero hs row
      have right := col_thin_shore zero ht col
      have h1 : r.1.card ≤ 5 := by omega
      have h2 : r.2.card ≤ 5 := by omega
      exact Nat.mul_le_mul h1 h2
    · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end RectangleJoint
