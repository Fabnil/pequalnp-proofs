import Mathlib

open scoped BigOperators

namespace SignedCliqueRectangle

variable {V : Type*} [DecidableEq V]

/-- The ideal signed adjacency score for a simple graph. -/
def weight (adj : V → V → Bool) (i j : V) : ℤ :=
  if i = j then 1 else if adj i j then 0 else -1

def score (adj : V → V → Bool) (s t : Finset V) : ℤ :=
  ∑ i ∈ s, ∑ j ∈ t, weight adj i j

def Clique (adj : V → V → Bool) (s : Finset V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → adj i j = true

/-- From any rectangle, retain the intersection rows having no nonneighbor in the intersection. -/
theorem exists_clique_score_le (adj : V → V → Bool) (s t : Finset V) :
    ∃ c : Finset V, Clique adj c ∧ score adj s t ≤ (c.card : ℤ) := by
  classical
  let c := (s ∩ t).filter fun i => ∀ j ∈ s ∩ t, j ≠ i → adj i j = true
  have hc : Clique adj c := by
    intro i hi j hj hij
    exact (Finset.mem_filter.mp hi).2 j (Finset.mem_filter.mp hj).1 (Ne.symm hij)
  have hcs : c ⊆ s := fun _ hi => (Finset.mem_inter.mp (Finset.mem_filter.mp hi).1).1
  have hentry (i j : V) : weight adj i j ≤ if j = i then 1 else 0 := by
    by_cases hij : j = i
    · simp [weight, hij]
    · by_cases hAdj : adj i j = true <;> simp [weight, hij, Ne.symm hij, hAdj]
  have hrow (i : V) (hi : i ∈ s) :
      (∑ j ∈ t, weight adj i j) ≤ if i ∈ c then 1 else 0 := by
    by_cases hic : i ∈ c
    · have hit : i ∈ t := (Finset.mem_inter.mp (Finset.mem_filter.mp hic).1).2
      calc
        _ ≤ ∑ j ∈ t, if j = i then (1 : ℤ) else 0 :=
          Finset.sum_le_sum (fun j _ => hentry i j)
        _ = _ := by simp [hic, hit]
    · by_cases hit : i ∈ t
      · have hBad : ¬ ∀ j ∈ s ∩ t, j ≠ i → adj i j = true := by
          intro hg
          exact hic (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hi, hit⟩, hg⟩)
        push Not at hBad
        obtain ⟨k, hk, hki, hAdj⟩ := hBad
        have hkt : k ∈ t := (Finset.mem_inter.mp hk).2
        have hbound (j : V) : weight adj i j ≤
            (if j = i then 1 else 0) - (if j = k then 1 else 0) := by
          by_cases hjk : j = k
          · subst j
            simp [weight, hki, Ne.symm hki, hAdj]
          · simpa [hjk] using hentry i j
        calc
          _ ≤ ∑ j ∈ t, ((if j = i then (1 : ℤ) else 0) - (if j = k then 1 else 0)) :=
            Finset.sum_le_sum (fun j _ => hbound j)
          _ = _ := by simp [Finset.sum_sub_distrib, hic, hit, hkt]
      · calc
          _ ≤ ∑ j ∈ t, if j = i then (1 : ℤ) else 0 :=
            Finset.sum_le_sum (fun j _ => hentry i j)
          _ = _ := by simp [hic, hit]
  refine ⟨c, hc, ?_⟩
  calc
    score adj s t ≤ ∑ i ∈ s, if i ∈ c then (1 : ℤ) else 0 := Finset.sum_le_sum hrow
    _ = (c.card : ℤ) := by
      rw [← Finset.sum_filter]
      have hf : s.filter (· ∈ c) = c := by ext i; simp [hcs]
      simp [hf]

/-- Taking the same clique on both sides realizes its full size. -/
theorem score_clique_eq_card (adj : V → V → Bool) (c : Finset V) (hc : Clique adj c) :
    score adj c c = (c.card : ℤ) := by
  classical
  have hrow (i : V) (hi : i ∈ c) : (∑ j ∈ c, weight adj i j) = 1 := by
    calc
      _ = ∑ j ∈ c, if j = i then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hij : j = i
        · simp [weight, hij]
        · simp [weight, hij, Ne.symm hij, hc i hi j hj (Ne.symm hij)]
      _ = _ := by simp [hi]
  unfold score
  rw [Finset.sum_congr rfl hrow]
  simp

/-- The exact threshold for ideal rectangle scores is the clique threshold. -/
theorem rectangle_ge_iff_clique_ge (adj : V → V → Bool) (k : ℕ) :
    (∃ s t : Finset V, (k : ℤ) ≤ score adj s t) ↔
      ∃ c : Finset V, Clique adj c ∧ k ≤ c.card := by
  constructor
  · rintro ⟨s, t, hst⟩
    obtain ⟨c, hc, hsc⟩ := exists_clique_score_le adj s t
    exact ⟨c, hc, by exact_mod_cast hst.trans hsc⟩
  · rintro ⟨c, hc, hkc⟩
    exact ⟨c, c, by rw [score_clique_eq_card adj c hc]; exact_mod_cast hkc⟩

end SignedCliqueRectangle

#print axioms SignedCliqueRectangle.rectangle_ge_iff_clique_ge
