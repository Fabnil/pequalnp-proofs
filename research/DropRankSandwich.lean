import DropRankSemantics
import NearFischerRank

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n M t : ℕ}
variable {f : (Fin n → Bool) → Bool} {R : (Fin n → Bool) → ℕ} {X : Fin n → Bool}

def dualDropFunction (f : (Fin n → Bool) → Bool) (Y : Fin n → Bool) : Bool :=
  !f (fun i => !Y i)

@[simp] theorem dualDropFunction_complement (f : (Fin n → Bool) → Bool) (X : Fin n → Bool) :
    dualDropFunction f (fun i => !X i) = !f X := by
  simp [dualDropFunction]

theorem hammingWeight_pointwise_complement (X : Fin n → Bool) :
    hammingWeight (fun i => !X i) = n-hammingWeight X := by
  have partition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => X i = true)
  have opposite : (Finset.univ.filter fun i => (!X i) = true) =
      (Finset.univ.filter fun i => ¬ X i = true) := by
    ext i
    cases h : X i <;> simp [h]
  rw [hammingWeight, hammingWeight, opposite]
  simp only [Finset.card_univ, Fintype.card_fin] at partition
  omega

private theorem complement_antitone {A B : Fin n → Bool} (order : A ≤ B) :
    (fun i => !B i) ≤ (fun i => !A i) := by
  intro i
  have bitOrder := order i
  change (!B i) ≤ (!A i)
  cases left : A i <;> cases right : B i <;> simp_all [Bool.le_iff_imp]

theorem dropCount_forces_rank (mono : Monotone R)
    (rises : ∀ ⦃A B⦄, A ≤ B → f A = true → f B = false → R A < R B)
    (positive : t ≤ dropCount f X) : t ≤ R X :=
  positive.trans (dropCount_le_rank f mono rises X)

/-- Many descents above the input impose an upper bound on every feasible rank. -/
theorem dualDropCount_forces_rank_lt (mono : Monotone R)
    (rises : ∀ ⦃A B⦄, A ≤ B → f A = true → f B = false → R A < R B)
    (cap : ∀ Y, R Y < M) (room : t ≤ M)
    (negative : M-t ≤ dropCount (dualDropFunction f) (fun i => !X i)) : R X < t := by
  let reverseRank (Y : Fin n → Bool) := M-1-R (fun i => !Y i)
  have monoReverse : Monotone reverseRank := by
    intro A B order
    exact Nat.sub_le_sub_left (mono (complement_antitone order)) _
  have riseReverse : ∀ ⦃A B⦄, A ≤ B → dualDropFunction f A = true → dualDropFunction f B = false →
      reverseRank A < reverseRank B := by
    intro A B order first next
    have one : f (fun i => !B i) = true := by simpa [dualDropFunction] using next
    have zero : f (fun i => !A i) = false := by simpa [dualDropFunction] using first
    have step := rises (complement_antitone order) one zero
    have upper := cap (fun i => !A i)
    change M-1-R (fun i => !A i) < M-1-R (fun i => !B i)
    omega
  have bound := negative.trans
    (dropCount_le_rank (dualDropFunction f) monoReverse riseReverse (fun i => !X i))
  have undo : (fun i => !(!X i)) = X := by funext i; simp
  unfold reverseRank at bound
  rw [undo] at bound
  have within := cap X
  omega

theorem critical_drop_positive_weight (bottom : f (fun _ => false) = true)
    (positive : t ≤ dropCount f X) :
    2*t ≤ hammingWeight X + 1 - (f X).toNat := by
  have bound := positive.trans (dropCount_le_nearFischerRank f X)
  have on : nearFischerThreshold f t X = true := decide_eq_true bound
  have weight := (nearFischerThreshold_true_iff f t X).mp on
  have offset : nearFischerOffset f = 1 := congrArg Bool.toNat bottom
  rw [offset] at weight
  omega

theorem critical_drop_negative_weight (length : n+1 = 2*M) (top : f (fun _ => true) = false)
    (posT : 0 < t) (room : t ≤ M)
    (negative : M-t ≤ dropCount (dualDropFunction f) (fun i => !X i)) :
    hammingWeight X ≤ 2*t-1+(f X).toNat := by
  have bottom : dualDropFunction f (fun _ => false) = true := by simp [dualDropFunction, top]
  have bound := critical_drop_positive_weight bottom negative
  rw [hammingWeight_pointwise_complement, dualDropFunction_complement] at bound
  have within : hammingWeight X ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
  cases atX : f X <;> simp [atX, Bool.toNat] at bound ⊢ <;> omega

theorem critical_drop_negative_sub (length : n+1 = 2*M) (top : f (fun _ => true) = false)
    (posT : 0 < t) (room : t ≤ M)
    (negative : M-t ≤ dropCount (dualDropFunction f) (fun i => !X i)) :
    hammingWeight X-(f X).toNat ≤ 2*t-1 := by
  have bound := critical_drop_negative_weight length top posT room negative
  omega

/-- The weight conditions for the two descent witnesses can meet only
on adjacent layers with opposite outputs. -/
theorem critical_drop_shape_overlap (length : n+1 = 2*M)
    (bottom : f (fun _ => false) = true) (top : f (fun _ => true) = false)
    (posT : 0 < t) (room : t ≤ M)
    (positive : t ≤ dropCount f X) (negative : M-t ≤ dropCount (dualDropFunction f) (fun i => !X i)) :
    (hammingWeight X = 2*t-1 ∧ f X = false) ∨ (hammingWeight X = 2*t ∧ f X = true) := by
  have lower := critical_drop_positive_weight bottom positive
  have upper := critical_drop_negative_weight length top posT room negative
  cases atX : f X <;> simp [atX, Bool.toNat] at lower upper ⊢ <;> omega

end PEqualNP.ResolutionCover.SliceComparator
