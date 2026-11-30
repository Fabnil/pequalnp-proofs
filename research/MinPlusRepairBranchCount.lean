import MinPlusAffineBranches
import BalancedMinPlusRepairLowerBound
import RepairSubsetCounting
import RepairCountRatio

namespace PEqualNP.ResolutionCover.MinPlus

open RationalSimulation (unitCostRows)
open scoped BigOperators

/-- The coordinates with positive coefficient. -/
def AffineForm.support {V : Type} [Fintype V] (f : AffineForm V) : Finset V :=
  Finset.univ.filter fun t => 0 < f.coeff t

@[simp] theorem AffineForm.mem_support {V : Type} [Fintype V] (f : AffineForm V) (t : V) :
    t ∈ f.support ↔ 0 < f.coeff t := by simp [AffineForm.support]

theorem AffineForm.eval_zeroCosts {V : Type} [Fintype V] (f : AffineForm V) (allow : V → Bool) :
    f.eval (zeroCosts allow) = ((f.bias+∑ t ∈ unitCostRows allow, f.coeff t : ℕ) : ℝ) := by
  classical
  rw [AffineForm.eval, Nat.cast_add, Nat.cast_sum]
  congr 1
  rw [unitCostRows, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun t _ => by cases bit : allow t <;> simp [zeroCosts, bit])

end PEqualNP.ResolutionCover.MinPlus

namespace PEqualNP.ResolutionCover.RationalSimulation

open MinPlus (AffineForm Branch zeroCosts)
open scoped BigOperators

/-- Every repair attaining value one must contain enough coordinates from
one affine branch and can omit at most one coordinate of that branch's
support within the reserve. Count all cardinality-`e` repairs. -/
theorem min_plus_minimum_count_of_repairs {V : Type} [Fintype V] [DecidableEq V]
    {s d e q K : ℕ} (C : MinPlus.Circuit V s) (allow : V → Bool) (U : Finset V)
    (qPos : 0 < q) (need : K*(q-1) < d) (room : e ≤ U.card)
    (charged : ∀ t ∈ U, allow t = false)
    (overshoot : (d : ℝ) < C.eval (zeroCosts allow) C.output)
    (repaired : ∀ R : Finset V, R ⊆ U → R.card = e → C.eval (zeroCosts (allowOnRows R allow)) C.output = 1)
    (cap : ∀ b : Branch C, ∀ t ∈ U, (C.branchForm b C.output).coeff t ≤ K) :
    q ≤ e ∧ U.card.choose e ≤ 2^C.minimumCount*(q+1)*(U.card-q).choose (e-q) := by
  classical
  let H (b : Branch C) := U ∩ (C.branchForm b C.output).support
  have witness (R : Finset V) (sub : R ⊆ U) (size : R.card = e) :
      ∃ b : Branch C, q ≤ (H b ∩ R).card ∧ (H b \ R).card ≤ 1 := by
    obtain ⟨b, follows⟩ := C.exists_attaining_branch (zeroCosts (allowOnRows R allow))
    let f := C.branchForm b C.output
    let W := unitCostRows allow
    have full : d < f.bias+∑ t ∈ W, f.coeff t := by
      have low := overshoot.trans_le (C.eval_le_branchForm b (zeroCosts allow) C.output)
      change (d : ℝ) < f.eval (zeroCosts allow) at low
      rw [AffineForm.eval_zeroCosts] at low
      exact_mod_cast low
    have score : f.bias+∑ t ∈ W\R, f.coeff t = 1 := by
      have rows : unitCostRows (allowOnRows R allow) = W\R := by
        ext t
        by_cases hit : t ∈ R <;> simp [W, unitCostRows, allowOnRows, hit]
      have atFix : f.eval (zeroCosts (allowOnRows R allow)) = 1 :=
        (follows C.output).trans (repaired R sub size)
      rw [AffineForm.eval_zeroCosts, rows] at atFix
      exact_mod_cast atFix
    have toW : U ⊆ W := fun t hit => Finset.mem_filter.mpr ⟨Finset.mem_univ _, charged t hit⟩
    have split := Finset.sum_sdiff (sub.trans toW) (f := f.coeff)
    have needSum : d ≤ ∑ t ∈ R, f.coeff t := by omega
    have same : (∑ t ∈ H b ∩ R, f.coeff t) = ∑ t ∈ R, f.coeff t := by
      apply Finset.sum_subset Finset.inter_subset_right
      intro t picked absent
      have outside : t ∉ f.support := fun h => absent (Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨sub picked, h⟩, picked⟩)
      have off : ¬0 < f.coeff t := fun pos => outside ((f.mem_support t).mpr pos)
      omega
    have upper : (∑ t ∈ H b ∩ R, f.coeff t) ≤ K*(H b ∩ R).card := by
      calc
        _ ≤ ∑ _t ∈ H b ∩ R, K := Finset.sum_le_sum fun t hit =>
          cap b t (Finset.mem_inter.mp (Finset.mem_inter.mp hit).1).1
        _ = _ := by simp [Nat.mul_comm]
    have cardHit : q ≤ (H b ∩ R).card := by
      by_contra! low
      have bound : (H b ∩ R).card ≤ q-1 := by omega
      rw [same] at upper
      exact (not_le_of_gt need) (needSum.trans (upper.trans (Nat.mul_le_mul_left K bound)))
    have missingCard : (H b \ R).card ≤ ∑ t ∈ W \ R, f.coeff t := calc
      _ = ∑ _t ∈ H b \ R, (1:ℕ) := by simp
      _ ≤ ∑ t ∈ H b \ R, f.coeff t := Finset.sum_le_sum fun t mem =>
        Nat.succ_le_of_lt ((f.mem_support t).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp mem).1).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset fun t hit =>
        Finset.mem_sdiff.mpr ⟨toW (Finset.mem_inter.mp (Finset.mem_sdiff.mp hit).1).1, (Finset.mem_sdiff.mp hit).2⟩
    exact ⟨b, cardHit, missingCard.trans (by omega)⟩
  obtain ⟨R, sub, size⟩ := Finset.exists_subset_card_eq room
  obtain ⟨b, hit, _⟩ := witness R sub size
  refine ⟨(hit.trans (Finset.card_le_card Finset.inter_subset_right)).trans_eq size, ?_⟩
  simpa only [MinPlus.card_branch] using repair_subset_count U q e H (fun _ => Finset.inter_subset_left) witness

end PEqualNP.ResolutionCover.RationalSimulation
