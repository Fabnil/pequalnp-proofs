import PromisedScorePath
import Mathlib.Data.Nat.Find

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n d M k len v : ℕ} {X Y : Fin n → Bool}
variable {P : (Fin n → Bool) → Prop} {f : (Fin n → Bool) → Bool}

def PromisedScoreAvailable (P : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool)
    (d : ℕ) (X : Fin n → Bool) (v : ℕ) : Prop :=
  v=0 ∨ ∃ Y ≤ X, ∃ len, PromisedScorePath P f d len Y v

noncomputable def bestPromisedScore (P : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool)
    (d M : ℕ) (X : Fin n → Bool) : ℕ := by
  classical
  exact Nat.findGreatest (PromisedScoreAvailable P f d X) (2*M-1)

/-- Extend the score off the promise using the weight floor. -/
noncomputable def promisedWindowScore (P : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool)
    (d M : ℕ) (X : Fin n → Bool) : ℕ :=
  max (hammingWeight X-d-1) (bestPromisedScore P f d M X)

private theorem best_available :
    PromisedScoreAvailable P f d X (bestPromisedScore P f d M X) := by
  classical
  unfold bestPromisedScore
  exact Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl)

private theorem best_le_capacity : bestPromisedScore P f d M X ≤ 2*M-1 := by
  classical
  unfold bestPromisedScore
  exact Nat.findGreatest_le _

private theorem le_best (room : v ≤ 2*M-1) (available : PromisedScoreAvailable P f d X v) :
    v ≤ bestPromisedScore P f d M X := by
  classical
  unfold bestPromisedScore
  exact Nat.le_findGreatest room available

theorem promisedWindowScore_mono (P : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool) (d M : ℕ) :
    Monotone (promisedWindowScore P f d M) := by
  classical
  intro X Y ordered
  have weight := hammingWeight_mono ordered
  have grow : ∀ v, PromisedScoreAvailable P f d X v → PromisedScoreAvailable P f d Y v := by
    intro v cert
    rcases cert with zero | ⟨Z,before,len,path⟩
    · exact Or.inl zero
    · exact Or.inr ⟨Z,before.trans ordered,len,path⟩
  exact max_le_max (Nat.sub_le_sub_right (Nat.sub_le_sub_right weight d) 1)
    (Nat.findGreatest_mono_left grow _)

theorem promisedWindowScore_weight_lower (P : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool)
    (d M : ℕ) (X : Fin n → Bool) :
    hammingWeight X-d-1 ≤ promisedWindowScore P f d M X := le_max_left _ _

theorem promisedWindowScore_weight_upper (P : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool)
    (d M : ℕ) (X : Fin n → Bool) :
    promisedWindowScore P f d M X ≤ hammingWeight X+1 := by
  unfold promisedWindowScore
  refine max_le (by omega) ?_
  rcases best_available (P:=P) (f:=f) (d:=d) (M:=M) (X:=X) with zero | ⟨Y,order,_,path⟩
  · rw [zero]
    omega
  · exact path.weight_upper.trans (Nat.add_le_add_right (hammingWeight_mono order) 1)

theorem promisedWindowScore_capacity (shape : n ≤ 2*M-1+d) :
    promisedWindowScore P f d M X ≤ 2*M-1 := by
  have room : hammingWeight X ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
  exact max_le (by omega) best_le_capacity

private theorem path_above_floor (legal : P X) :
    ∃ v, hammingWeight X-d-1 ≤ v ∧ PromisedScorePath P f d 0 X v := by
  let a := hammingWeight X-d
  by_cases pos : 0 < a
  · by_cases same : a%2 = (f X).toNat
    · exact ⟨a,by dsimp [a]; omega,.atWeight legal (by dsimp [a] at pos ⊢; omega) same⟩
    · have bitBound : (f X).toNat ≤ 1 := by cases f X <;> decide
      have parity : (a-1)%2 = (f X).toNat := by omega
      exact ⟨a-1,le_rfl,.atWeight legal (by dsimp [a] at pos ⊢; omega) parity⟩
  · exact ⟨(f X).toNat,by dsimp [a] at pos; omega,.atBit legal⟩

/-- At a prescribed input the window score is attained by a valid path
ending at that input. -/
theorem promisedWindowScore_attained (shape : n ≤ 2*M-1+d)
    (drops : ∀ q, Nonempty (PromisedDrops P f q (fun _ => true)) → q<M) (legal : P X) :
    ∃ len, PromisedScorePath P f d len X (promisedWindowScore P f d M X) := by
  obtain ⟨v,floor,path⟩ := path_above_floor (f:=f) (d:=d) legal
  have maximum := le_best (M:=M) (path.capacity shape drops) (Or.inr ⟨X,le_rfl,0,path⟩)
  have floor_small := floor.trans maximum
  unfold promisedWindowScore
  rw [max_eq_right floor_small]
  rcases best_available (P:=P) (f:=f) (d:=d) (M:=M) (X:=X) with zero | ⟨Y,ordered,len,path⟩
  · have seed : PromisedScorePath P f d 0 X (f X).toNat := .atBit legal
    have bit_le := le_best (M:=M) (seed.capacity shape drops) (Or.inr ⟨X,le_rfl,0,seed⟩)
    have same : (f X).toNat = bestPromisedScore P f d M X := by omega
    exact ⟨0,by rwa [← same]⟩
  · obtain ⟨fresh,extended⟩ := path.extend ordered legal
    have after := le_best (M:=M) (extended.capacity shape drops) (Or.inr ⟨X,le_rfl,fresh,extended⟩)
    have before : bestPromisedScore P f d M X ≤ promisedScoreStep f Y X (bestPromisedScore P f d M X) := by
      unfold promisedScoreStep
      split <;> omega
    exact ⟨fresh,by rwa [before.antisymm after]⟩

theorem promisedWindowScore_parity (shape : n ≤ 2*M-1+d)
    (drops : ∀ q, Nonempty (PromisedDrops P f q (fun _ => true)) → q<M) (legal : P X) :
    promisedWindowScore P f d M X%2 = (f X).toNat := by
  obtain ⟨_,path⟩ := promisedWindowScore_attained shape drops legal
  exact path.parity

theorem promisedWindowScore_bottom (shape : n ≤ 2*M-1+d)
    (drops : ∀ q, Nonempty (PromisedDrops P f q (fun _ => true)) → q<M)
    (legal : P (fun _ => false)) (one : f (fun _ => false) = true) :
    promisedWindowScore P f d M (fun _ => false) = 1 := by
  have cap := promisedWindowScore_weight_upper P f d M (fun _ => false)
  have parity := promisedWindowScore_parity shape drops legal
  simp [hammingWeight] at cap
  simp [one] at parity
  omega

/-- A positive threshold has a finite promised-path certificate
unless the raw weight floor already suffices. -/
theorem promisedWindowScore_threshold_iff :
    k ≤ promisedWindowScore P f d M X ↔ k ≤ hammingWeight X-d-1 ∨
      ∃ v, k ≤ v ∧ v ≤ 2*M-1 ∧ PromisedScoreAvailable P f d X v := by
  unfold promisedWindowScore
  constructor
  · intro yes
    rcases le_max_iff.mp yes with low | best
    · exact Or.inl low
    · exact Or.inr ⟨_,best,best_le_capacity,best_available⟩
  · rintro (low | ⟨v,good,room,hit⟩)
    · exact low.trans (le_max_left _ _)
    · exact (good.trans (le_best room hit)).trans (le_max_right _ _)

end PEqualNP.ResolutionCover.SliceComparator
