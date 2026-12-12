import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.OddRowCylinder

abbrev Table (ι κ : Type*) := ι → κ → ZMod 2

section Completion

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

def Odd (X : Table ι κ) : Prop :=
  ∀ i, (∑ k, X i k) = 1

def sameView (j : κ) (X Y : Table ι κ) : Prop :=
  ∀ i k, k ≠ j → X i k = Y i k

def complete (Y : Table ι κ) (j : κ) : Table ι κ :=
  fun i => Function.update (Y i) j (1 - ∑ k ∈ Finset.univ.erase j, Y i k)

def evenMask (Y : Table ι κ) (i : ι) : ZMod 2 :=
  1 - ∑ k, Y i k

theorem complete_sameView (Y : Table ι κ) (j : κ) : sameView j (complete Y j) Y := by
  intro i k hk
  exact Function.update_of_ne hk ..

theorem complete_odd (Y : Table ι κ) (j : κ) : Odd (complete Y j) := by
  intro i
  simp only [complete, Finset.sum_update_of_mem (Finset.mem_univ j),
    Finset.sdiff_singleton_eq_erase, sub_add_cancel]

theorem unique_odd_completion {Y X : Table ι κ} {j : κ}
    (hOdd : Odd X) (hView : sameView j X Y) : X = complete Y j := by
  funext i k
  by_cases hk : k = j
  · subst k
    have hsum := Finset.sum_erase_add Finset.univ (X i) (Finset.mem_univ j)
    rw [hOdd i] at hsum
    have heq : (∑ k ∈ Finset.univ.erase j, X i k) = ∑ k ∈ Finset.univ.erase j, Y i k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hView i k (Finset.mem_erase.mp hk).1
    rw [heq] at hsum
    simp only [complete, Function.update_self]
    exact eq_sub_of_add_eq (by simpa [add_comm] using hsum)
  · exact (hView i k hk).trans (complete_sameView Y j i k hk).symm

/-- Membership in the smallest cylinder intersection containing a set of tables. -/
def cylinderClosure (A : Set (Table ι κ)) (Y : Table ι κ) : Prop :=
  ∀ j, ∃ X ∈ A, sameView j X Y

/-- On a set of odd tables, the cylinder test reduces to the unique repair in each view. -/
theorem closure_iff_all_odd_completions (A : Set (Table ι κ)) (Y : Table ι κ)
    (hA : ∀ X ∈ A, Odd X) :
    cylinderClosure A Y ↔ ∀ j, complete Y j ∈ A := by
  constructor
  · intro h j
    obtain ⟨X, hX, hview⟩ := h j
    exact unique_odd_completion (hA X hX) hview ▸ hX
  · intro h j
    exact ⟨complete Y j, h j, complete_sameView Y j⟩

theorem complete_missing_bit (Y : Table ι κ) (j : κ) (i : ι) :
    complete Y j i j = Y i j + evenMask Y i := by
  have hsum := Finset.sum_erase_add Finset.univ (Y i) (Finset.mem_univ j)
  simp only [complete, Function.update_self, evenMask]
  rw [← hsum]
  abel

/-- The two odd completions differ exactly by the even mask in the two missing columns. -/
theorem complete_pair_diff (Y : Table ι κ) {j k : κ} (hjk : j ≠ k) (i : ι) (l : κ) :
    complete Y k i l = complete Y j i l + if l = j ∨ l = k then evenMask Y i else 0 := by
  by_cases hlj : l = j
  · subst l
    rw [complete_sameView Y k i j hjk, complete_missing_bit, ite_eq_left (Or.inl rfl)]
    have htwo : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [add_assoc, htwo, add_zero]
  · by_cases hlk : l = k
    · subst l
      rw [complete_missing_bit, complete_sameView Y j i k hlj, ite_eq_left (Or.inr rfl)]
    · rw [complete_sameView Y k i l hlk, complete_sameView Y j i l hlj,
        ite_eq_right (not_or.mpr ⟨hlj, hlk⟩), add_zero]

theorem zero_row_iff_marked_corner (Y : Table ι κ) (j : κ) (i : ι) :
    (∀ k, Y i k = 0) ↔ evenMask Y i = 1 ∧ ∀ k, k ≠ j → complete Y j i k = 0 := by
  constructor
  · intro h
    exact ⟨by simp [evenMask, h], fun k hk => (complete_sameView Y j i k hk).trans (h k)⟩
  · rintro ⟨hmask, hcomplete⟩
    have hother : ∀ k, k ≠ j → Y i k = 0 :=
      fun k hk => (complete_sameView Y j i k hk).symm.trans (hcomplete k hk)
    have hsum : (∑ k ∈ Finset.univ.erase j, Y i k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      exact hother k (Finset.mem_erase.mp hk).1
    have hfull := Finset.sum_erase_add Finset.univ (Y i) (Finset.mem_univ j)
    rw [hsum, zero_add] at hfull
    have hjzero : Y i j = 0 := by
      simp only [evenMask, ← hfull, sub_eq_self] at hmask
      exact hmask
    intro k
    by_cases hk : k = j
    · simpa [hk] using hjzero
    · exact hother k hk

end Completion

/-- A degree-small system over the Boolean field with a zero solution has a second solution. -/
theorem exists_nonzero_of_degree_sum_lt {σ η : Type*} [Fintype σ] [Fintype η]
    (f : η → MvPolynomial σ (ZMod 2))
    (hdeg : (∑ i, (f i).totalDegree) < Fintype.card σ)
    (hzero : ∀ i, MvPolynomial.eval (0 : σ → ZMod 2) (f i) = 0) :
    ∃ h : σ → ZMod 2, h ≠ 0 ∧ ∀ i, MvPolynomial.eval h (f i) = 0 := by
  classical
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt 2 hdeg
  by_contra h
  let z : {x : σ → ZMod 2 // ∀ i, MvPolynomial.eval x (f i) = 0} := ⟨0, hzero⟩
  have hone : Fintype.card {x : σ → ZMod 2 // ∀ i, MvPolynomial.eval x (f i) = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨z, fun x => Subtype.ext (by
      by_contra hx
      exact h ⟨x.1, hx, x.2⟩)⟩
  rw [hone] at hdvd
  omega

end PEqualNP.Research.OddRowCylinder

#print axioms PEqualNP.Research.OddRowCylinder.closure_iff_all_odd_completions
#print axioms PEqualNP.Research.OddRowCylinder.complete_pair_diff
#print axioms PEqualNP.Research.OddRowCylinder.zero_row_iff_marked_corner
#print axioms PEqualNP.Research.OddRowCylinder.exists_nonzero_of_degree_sum_lt
