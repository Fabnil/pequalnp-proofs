import TropicalValue

namespace PEqualNP.ResolutionCover.NewtonFlow

open scoped BigOperators

variable {V : Type} [Fintype V]

/-- The coordinates on which a binary weighting is one. -/
def selected (mask : V → Bool) : Finset V :=
  Finset.univ.filter (fun i => mask i = true)

@[simp] theorem mem_selected (mask : V → Bool) (i : V) :
    i ∈ selected mask ↔ mask i = true := by
  simp [selected]

theorem selected_injective : Function.Injective (selected : (V → Bool) → Finset V) := by
  intro b c h
  funext i
  have same : b i = true ↔ c i = true := by
    rw [← mem_selected b, ← mem_selected c, h]
  cases hb : b i <;> cases hc : c i <;> simp_all

/-- The total degree is the score at the all-one weighting. -/
noncomputable def totalDegree (p : V →₀ ℕ) : ℕ := ∑ i : V, p i

theorem bitExponent_of_le_one (p : V →₀ ℕ) (bound : ∀ i, p i ≤ 1) :
    ∃ b : V → Bool, bitExponent b = p := by
  refine ⟨fun i => decide (p i = 1), ?_⟩
  ext i
  have hi := bound i
  rcases (show p i = 0 ∨ p i = 1 by omega) with h | h <;> simp [h]

theorem score_single [DecidableEq V] (p : V →₀ ℕ) (i : V) :
    score p (fun j => decide (j = i)) = p i := by
  simp [score]

theorem score_bitExponent [DecidableEq V] (b mask : V → Bool) :
    score (bitExponent b) mask = (selected b ∩ selected mask).card := by
  have filterEq : selected b ∩ selected mask =
      Finset.univ.filter (fun i => b i = true ∧ mask i = true) := by
    ext i
    simp
  rw [filterEq, Finset.card_eq_sum_ones, Finset.sum_filter, score]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hb : b i <;> cases mask i <;> simp [hb]

theorem score_bitExponent_self (b : V → Bool) :
    score (bitExponent b) b = (selected b).card := by
  classical
  rw [score_bitExponent, Finset.inter_self]

theorem score_bitExponent_le_card (b mask : V → Bool) :
    score (bitExponent b) mask ≤ (selected b).card := by
  classical
  rw [score_bitExponent]
  exact Finset.card_le_card Finset.inter_subset_left

theorem totalDegree_bitExponent (b : V → Bool) :
    totalDegree (bitExponent b) = (selected b).card := by
  classical
  calc
    _ = score (bitExponent b) (fun _ => true) := by simp [totalDegree, score]
    _ = _ := by rw [score_bitExponent]; simp [selected]

theorem subset_of_score_eq (b mask : V → Bool)
    (full : score (bitExponent b) mask = (selected b).card) : selected b ⊆ selected mask := by
  classical
  rw [score_bitExponent] at full
  have same := Finset.eq_of_subset_of_card_le
    (Finset.inter_subset_left : selected b ∩ selected mask ⊆ selected b) full.ge
  rw [← same]
  exact Finset.inter_subset_right

theorem eq_of_card_le_score (b mask : V → Bool) (small : (selected b).card ≤ (selected mask).card)
    (attains : (selected mask).card ≤ score (bitExponent b) mask) : b = mask := by
  have full := le_antisymm (score_bitExponent_le_card b mask) (small.trans attains)
  apply selected_injective
  exact Finset.eq_of_subset_of_card_le (subset_of_score_eq b mask full) (full ▸ attains)

/-- Binary optima identify the top-degree support of a circuit for a uniform family.
Every generated exponent has degree at most the common cardinality, and the
generators of that degree are precisely the prescribed indicator exponents. -/
theorem topDegree_of_binary_optima {A : Set (V →₀ ℕ)} {Valid : (V → Bool) → Prop}
    {k : ℕ} (uniform : ∀ b, Valid b → (selected b).card = k)
    (exactOnBinary : ∀ mask, ∃ m, MaxFor A mask m ∧
      MaxFor {p | ∃ b, Valid b ∧ bitExponent b = p} mask m) :
    (∀ p ∈ A, totalDegree p ≤ k) ∧
      A ∩ {p | totalDegree p = k} = {p | ∃ b, Valid b ∧ bitExponent b = p} := by
  classical
  have binary (p : V →₀ ℕ) (hp : p ∈ A) : ∃ b, bitExponent b = p := by
    apply bitExponent_of_le_one
    intro i
    obtain ⟨m,actual,ideal⟩ := exactOnBinary (fun j => decide (j = i))
    obtain ⟨_,⟨b,_,rfl⟩,attained⟩ := ideal.2
    rw [score_single, bitExponent_apply] at attained
    have le := actual.1 p hp
    rw [score_single] at le
    exact le.trans (by rw [← attained]; split <;> omega)
  have completion (b : V → Bool) (hb : bitExponent b ∈ A) :
      ∃ c, Valid c ∧ selected b ⊆ selected c := by
    obtain ⟨m,actual,ideal⟩ := exactOnBinary b
    have lower := actual.1 (bitExponent b) hb
    rw [score_bitExponent_self] at lower
    obtain ⟨_,⟨c,hc,rfl⟩,attained⟩ := ideal.2
    have full : score (bitExponent c) b = (selected b).card := by
      apply le_antisymm _ (attained.symm ▸ lower)
      rw [score_bitExponent, Finset.inter_comm]
      exact Finset.card_le_card Finset.inter_subset_left
    have symmetric : score (bitExponent b) c = score (bitExponent c) b := by
      rw [score_bitExponent, score_bitExponent, Finset.inter_comm]
    exact ⟨c,hc,subset_of_score_eq b c (symmetric.trans full)⟩
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨b,rfl⟩ := binary p hp
    obtain ⟨c,hc,subset⟩ := completion b hp
    rw [totalDegree_bitExponent, ← uniform c hc]
    exact Finset.card_le_card subset
  · ext p
    constructor
    · rintro ⟨hp,degree⟩
      obtain ⟨b,rfl⟩ := binary p hp
      obtain ⟨c,hc,subset⟩ := completion b hp
      have equal : selected b = selected c := Finset.eq_of_subset_of_card_le subset (by
        change totalDegree (bitExponent b) = k at degree
        rw [← totalDegree_bitExponent b, uniform c hc, degree])
      exact ⟨c,hc,congrArg bitExponent (selected_injective equal).symm⟩
    · rintro ⟨b,hb,rfl⟩
      refine ⟨?_, (totalDegree_bitExponent b).trans (uniform b hb)⟩
      obtain ⟨m,actual,ideal⟩ := exactOnBinary b
      have lower := ideal.1 (bitExponent b) ⟨b,hb,rfl⟩
      rw [score_bitExponent_self, uniform b hb] at lower
      obtain ⟨p,hp,attained⟩ := actual.2
      obtain ⟨c,rfl⟩ := binary p hp
      obtain ⟨d,hd,subset⟩ := completion c hp
      have upper : (selected c).card ≤ k := (Finset.card_le_card subset).trans_eq (uniform d hd)
      have equal := eq_of_card_le_score c b (upper.trans_eq (uniform b hb).symm)
        ((uniform b hb).trans_le (lower.trans_eq attained.symm))
      simpa only [equal] using hp

end PEqualNP.ResolutionCover.NewtonFlow
