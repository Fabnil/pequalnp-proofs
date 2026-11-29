import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

namespace PEqualNP.ResolutionCover.Saturation

variable {G I : Type*}

private noncomputable def badTuples [Fintype G] (e : Equiv.Perm G) (A : Finset G) (k : ℕ) :
    Finset (Fin k → G) := by
  classical
  exact Finset.univ.filter fun x => ∀ i, e (x i) ∉ A

private theorem mem_badTuples [Fintype G] (e : Equiv.Perm G) (A : Finset G) (k : ℕ)
    (x : Fin k → G) : x ∈ badTuples e A k ↔ ∀ i, e (x i) ∉ A := by
  classical
  simp [badTuples]

private noncomputable def badTuplesEquiv [Fintype G] [DecidableEq G]
    (e : Equiv.Perm G) (A : Finset G) (k : ℕ) :
    ↥(badTuples e A k) ≃ (Fin k → ↥(Aᶜ)) where
  toFun x i := ⟨e (x.val i), Finset.mem_compl.mpr ((mem_badTuples e A k x.val).mp x.property i)⟩
  invFun y := ⟨fun i => e.symm (y i).val, (mem_badTuples e A k _).mpr fun i => by
    simpa only [e.apply_symm_apply] using Finset.mem_compl.mp (y i).property⟩
  left_inv x := Subtype.ext (funext fun i => e.symm_apply_apply (x.val i))
  right_inv y := funext fun i => Subtype.ext (e.apply_symm_apply (y i).val)

private theorem badTuples_card [Fintype G] [DecidableEq G] (e : Equiv.Perm G) (A : Finset G)
    (k : ℕ) : (badTuples e A k).card = (Fintype.card G - A.card)^k := by
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Finset.card_compl] using
    Fintype.card_congr (badTuplesEquiv e A k)

/-- Each label forbids precisely the tuples whose images lie in the complement.
When the union of these families cannot exhaust all tuples, one tuple works for every label. -/
theorem exists_equiv_cover [Fintype I] [Fintype G] (e : I → Equiv.Perm G) (A : Finset G) (k : ℕ)
    (enough : Fintype.card I * (Fintype.card G - A.card)^k < (Fintype.card G)^k) :
    ∃ shifts : Fin k → G, ∀ p : I, ∃ i, e p (shifts i) ∈ A := by
  classical
  let bad : Finset (Fin k → G) := Finset.univ.biUnion fun p : I => badTuples (e p) A k
  have size : bad.card ≤ Fintype.card I * (Fintype.card G - A.card)^k := by
    simpa only [bad, Finset.card_univ] using Finset.card_biUnion_le_card_mul (Finset.univ : Finset I)
      (fun p => badTuples (e p) A k) ((Fintype.card G - A.card)^k)
      (fun p _ => (badTuples_card (e p) A k).le)
  have proper : bad.card < (Finset.univ : Finset (Fin k → G)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact size.trans_lt enough
  obtain ⟨x, hx⟩ := Finset.sdiff_nonempty_of_card_lt_card proper
  have avoided := (Finset.mem_sdiff.mp hx).2
  refine ⟨x, fun p => ?_⟩
  by_contra missing
  exact avoided (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
    (mem_badTuples (e p) A k x).mpr (fun i hit => missing ⟨i, hit⟩)⟩)

theorem exists_mul_cover [Group G] [Fintype G] (A : Finset G) (k : ℕ)
    (enough : Fintype.card G * (Fintype.card G - A.card)^k < (Fintype.card G)^k) :
    ∃ shifts : Fin k → G, ∀ p : G, ∃ i, p * shifts i ∈ A :=
  exists_equiv_cover Equiv.mulLeft A k enough

private def transFrom (p : Equiv.Perm I) : Equiv.Perm (Equiv.Perm I) where
  toFun q := p.trans q
  invFun q := p.symm.trans q
  left_inv q := Equiv.ext fun i => by simp only [Equiv.trans_apply, p.apply_symm_apply]
  right_inv q := Equiv.ext fun i => by simp only [Equiv.trans_apply, p.symm_apply_apply]

theorem exists_perm_trans_cover [Fintype I] [DecidableEq I] (A : Finset (Equiv.Perm I)) (k : ℕ)
    (enough : Fintype.card (Equiv.Perm I) * (Fintype.card (Equiv.Perm I) - A.card)^k <
      (Fintype.card (Equiv.Perm I))^k) :
    ∃ shifts : Fin k → Equiv.Perm I, ∀ p : Equiv.Perm I, ∃ i, p.trans (shifts i) ∈ A :=
  exists_equiv_cover transFrom A k enough

theorem half_cover_budget [Fintype I] [Fintype G] [Nonempty G] (A : Finset G) (k : ℕ)
    (dense : Fintype.card G ≤ 2*A.card) (small : Fintype.card I < 2^k) :
    Fintype.card I * (Fintype.card G - A.card)^k < (Fintype.card G)^k := by
  have complement : 2*(Fintype.card G - A.card) ≤ Fintype.card G := by omega
  have powers := Nat.pow_le_pow_left complement k
  rw [mul_pow] at powers
  by_cases empty : (Fintype.card G - A.card)^k = 0
  · rw [empty, Nat.mul_zero]
    exact Nat.pow_pos Fintype.card_pos
  · exact (Nat.mul_lt_mul_of_pos_right small (Nat.pos_of_ne_zero empty)).trans_le powers

theorem exists_mul_cover_of_half [Group G] [Fintype G] (A : Finset G) (k : ℕ)
    (dense : Fintype.card G ≤ 2*A.card) (small : Fintype.card G < 2^k) :
    ∃ shifts : Fin k → G, ∀ p : G, ∃ i, p * shifts i ∈ A := by
  exact exists_mul_cover A k (@half_cover_budget G G _ _ ⟨1⟩ A k dense small)

end PEqualNP.ResolutionCover.Saturation
