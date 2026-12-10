import Mathlib

namespace PEqualNP.Research.QuadraticTraceChallenges

open scoped BigOperators

abbrev Bit := ZMod 2

section Coefficients

variable {ι : Type*} [LinearOrder ι]

def eval (constant : Bit) (linear : ι → Bit) (quadratic : ι → ι → Bit)
    (challenge : Finset ι) : Bit :=
  constant + (∑ i ∈ challenge, linear i) +
    ∑ i ∈ challenge, ∑ j ∈ challenge, if i < j then quadratic i j else 0

/-- A quadratic polynomial on the challenge cube vanishes exactly when its
constant, linear and squarefree quadratic coefficients vanish. -/
theorem universal_zero_iff (constant : Bit) (linear : ι → Bit) (quadratic : ι → ι → Bit) :
    (∀ challenge, eval constant linear quadratic challenge = 0) ↔
      constant = 0 ∧ (∀ i, linear i = 0) ∧ (∀ i j, i < j → quadratic i j = 0) := by
  constructor
  · intro h
    have hc : constant = 0 := by simpa [eval] using h ∅
    have hl (i) : linear i = 0 := by simpa [eval, hc] using h {i}
    refine ⟨hc, hl, ?_⟩
    intro i j hij
    simpa [eval, hc, hl, Finset.sum_insert, ne_of_lt hij, hij, not_lt_of_ge hij.le] using h {i, j}
  · rintro ⟨hc, hl, hq⟩ challenge
    have hz (i j) : (if i < j then quadratic i j else 0) = 0 := by
      by_cases hij : i < j
      · simp [hij, hq i j hij]
      · simp [hij]
    simp [eval, hc, hl, hz]

end Coefficients

section Parity

variable {ι : Type*} [DecidableEq ι]

def maskParity (support : Finset ι) (mask : ι → Bit) : Bit :=
  ∑ i ∈ support, mask i

def toggle (i : ι) (mask : ι → Bit) : ι → Bit :=
  Function.update mask i (mask i + 1)

theorem toggle_involutive (i : ι) : Function.Involutive (toggle i) := by
  intro mask
  funext j
  by_cases hji : j = i
  · subst j
    simp [toggle, add_assoc, show (1 : Bit) + 1 = 0 by decide]
  · simp [toggle, hji]

theorem maskParity_toggle (support : Finset ι) (i : ι) (hi : i ∈ support) (mask : ι → Bit) :
    maskParity support (toggle i mask) = maskParity support mask + 1 := by
  have hrem : (∑ j ∈ support.erase i, toggle i mask j) = ∑ j ∈ support.erase i, mask j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [toggle, (Finset.mem_erase.mp hj).1]
  unfold maskParity
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hi, hrem]
  simp [toggle, add_assoc]

/-- Toggling one selected coordinate pairs every even mask with an odd mask. -/
def maskParityEquiv (support : Finset ι) (i : ι) (hi : i ∈ support) :
    {mask : ι → Bit // maskParity support mask = 0} ≃
      {mask : ι → Bit // maskParity support mask = 1} where
  toFun m := ⟨toggle i m.val, by rw [maskParity_toggle support i hi, m.property, zero_add]⟩
  invFun m := ⟨toggle i m.val, by rw [maskParity_toggle support i hi, m.property]; decide⟩
  left_inv m := Subtype.ext (toggle_involutive i m.val)
  right_inv m := Subtype.ext (toggle_involutive i m.val)

theorem maskParity_balanced [Fintype ι] (support : Finset ι) (h : support.Nonempty) :
    Fintype.card {mask : ι → Bit // maskParity support mask = 0} =
      Fintype.card {mask : ι → Bit // maskParity support mask = 1} := by
  obtain ⟨i, hi⟩ := h
  exact Fintype.card_congr (maskParityEquiv support i hi)

end Parity

#print axioms universal_zero_iff
#print axioms maskParity_balanced

end PEqualNP.Research.QuadraticTraceChallenges
