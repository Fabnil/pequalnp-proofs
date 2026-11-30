import RankGuardCircuit
import NearFischerSaturatedOrdinary

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp cmp_counter cnt)

variable {n : ℕ}

/-- The rank branch needed at weight `k` is fixed by the parity of `k`. -/
private def criticalWeightBranch (R : (Fin n → Bool) → ℕ) (f : (Fin n → Bool) → Bool)
    (k : Fin (n+1)) (X : Fin n → Bool) : Bool :=
  if k.val % 2 = 0 then rankGuard R f (k.val / 2) X else rankThreshold R (k.val / 2) X

private theorem criticalWeightBranch_true (R : (Fin n → Bool) → ℕ)
    (f : (Fin n → Bool) → Bool) (k : Fin (n+1)) (X : Fin n → Bool) :
    criticalWeightBranch R f k X = true ↔ k.val+1 ≤ 2*R X+(f X).toNat := by
  have split := Nat.mod_add_div k.val 2
  have remainder : k.val % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases even : k.val % 2 = 0
  · simp only [criticalWeightBranch, ite_eq_left even, rankGuard, rankThreshold,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    cases f X <;> simp [Bool.toNat] <;> omega
  · simp only [criticalWeightBranch, ite_eq_right even, rankThreshold, decide_eq_true_eq]
    cases f X <;> simp [Bool.toNat] <;> omega

/-- Share the weight counter across all branches and connect one branch per possible weight. -/
def criticalCutCircuitBudget (n a : ℕ) : ℕ :=
  (n+1)*((n+1)*6) + (n+1)*a + ((n+1)*2+1)

theorem cb_criticalCutOfRank (R : (Fin n → Bool) → ℕ) (f : (Fin n → Bool) → Bool) {a : ℕ}
    (thresholds : ∀ i : ℕ, Cb (Fin n) a (rankThreshold R i))
    (guards : ∀ i : ℕ, Cb (Fin n) a (rankGuard R f i)) :
    Cb (Fin n) (criticalCutCircuitBudget n a)
      (fun X => decide (hammingWeight X+1 ≤ 2*R X+(f X).toNat)) := by
  have branch (k : Fin (n+1)) : Cb (Fin n) a (criticalWeightBranch R f k) := by
    by_cases even : k.val % 2 = 0
    · exact (guards (k.val / 2)).congr (fun X => by simp [criticalWeightBranch, even])
    · exact (thresholds (k.val / 2)).congr (fun X => by simp [criticalWeightBranch, even])
  have branches : Cmp (Fin n) (Fin (n+1)) ((n+1)*a)
      (fun X k => criticalWeightBranch R f k X) := by
    simpa only [Fintype.card_fin] using Cmp.ofBits branch
  let Wire := (Fin (n+1) × Fin (n+1)) ⊕ Fin (n+1)
  have term (k : Fin (n+1)) : Cb Wire 1
      (fun w => w (.inl (Fin.last n,k)) && w (.inr k)) :=
    (Cb.var (ι := Wire) (.inl (Fin.last n,k))).and (Cb.var (.inr k))
  have select : Cb Wire ((n+1)*2+1) (fun w => decide
      (∃ k : Fin (n+1), (w (.inl (Fin.last n,k)) && w (.inr k)) = true)) := by
    have joined := Cb.bigOr term
    rw [Fintype.card_fin] at joined
    exact joined.congr (fun _ => Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]))
  apply Cb.congr (Cb.comp ((cmp_counter n n).pair branches) select)
  intro X
  change decide (∃ k : Fin (n+1),
      (decide (cnt X n = k.val) && criticalWeightBranch R f k X) = true) = _
  have count : cnt X n = hammingWeight X := by
    unfold cnt hammingWeight
    congr 1
    ext i
    simp
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, count, criticalWeightBranch_true]
  constructor
  · rintro ⟨k, eq, accept⟩
    simpa only [← eq] using accept
  · intro accept
    have cap : hammingWeight X ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
    exact ⟨⟨hammingWeight X, by omega⟩, rfl, accept⟩

end PEqualNP.ResolutionCover.SliceComparator
