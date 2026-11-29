import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace PEqualNP.ResolutionCover

variable {d : Nat}

def tailSupport (a : Fin (d+1)) : Finset (Fin d) :=
  Finset.univ.filter (fun j => a.val ≤ j.val)

theorem mem_tailSupport (a : Fin (d+1)) (j : Fin d) : j ∈ tailSupport a ↔ a.val ≤ j.val := by
  simp [tailSupport,Finset.mem_filter]

theorem card_tailSupport_le (a : Fin (d+1)) : (tailSupport a).card ≤ d := by
  simpa using Finset.card_le_card (Finset.subset_univ (tailSupport a))

def suffix (p : Fin d → Bool) (a : Fin (d+1)) : Bool :=
  decide (∃ j : Fin d, a.val ≤ j.val ∧ p j = true)

theorem suffix_true (p : Fin d → Bool) (a : Fin (d+1)) :
    suffix p a = true ↔ ∃ j : Fin d, a.val ≤ j.val ∧ p j = true :=
  decide_eq_true_iff

theorem suffix_congr (a : Fin (d+1)) {p q : Fin d → Bool}
    (same : ∀ j ∈ tailSupport a, p j = q j) : suffix p a = suffix q a := by
  apply Bool.eq_iff_iff.mpr
  rw [suffix_true,suffix_true]
  constructor
  · rintro ⟨j,range,hj⟩
    exact ⟨j,range,(same j ((mem_tailSupport a j).mpr range)) ▸ hj⟩
  · rintro ⟨j,range,hj⟩
    exact ⟨j,range,(same j ((mem_tailSupport a j).mpr range)).symm ▸ hj⟩

theorem suffix_zero_true (p : Fin d → Bool) :
    suffix p 0 = true ↔ ∃ j, p j = true := by
  rw [suffix_true]
  simp

@[simp] theorem suffix_last (p : Fin d → Bool) : suffix p (Fin.last d) = false := by
  have empty : ¬ ∃ j : Fin d, (Fin.last d).val ≤ j.val ∧ p j = true := by
    rintro ⟨j,range,_⟩
    exact (Nat.not_le_of_gt j.isLt) range
  exact decide_eq_false_iff_not.mpr empty

theorem suffix_step (p : Fin d → Bool) (a : Fin d) :
    suffix p a.castSucc = (p a || suffix p a.succ) := by
  apply Bool.eq_iff_iff.mpr
  rw [suffix_true,Bool.or_eq_true_iff,suffix_true]
  constructor
  · rintro ⟨j,range,hj⟩
    have le : a ≤ j := range
    rcases lt_or_eq_of_le le with before | rfl
    · exact Or.inr ⟨j,before,hj⟩
    · exact Or.inl hj
  · rintro (here | ⟨j,after,hj⟩)
    · exact ⟨a,le_rfl,here⟩
    · exact ⟨j,Nat.le_of_lt after,hj⟩

/-- The required old label sees the first suffix, or no selected row if its fiber is empty. -/
theorem low_exact_iff (p : Fin d → Bool) (wanted : Bool) :
    (suffix p 0).toNat = wanted.toNat ↔ ((∃ j, p j = true) ↔ wanted = true) := by
  rw [← suffix_zero_true]
  cases wanted <;> cases suffix p 0 <;> simp

/-- A middle label sees its raw row, the negated current suffix, and the next suffix. -/
def middleCount (p : Fin d → Bool) (a : Fin d) : Nat :=
  (p a).toNat + (!(suffix p a.castSucc)).toNat + (suffix p a.succ).toNat

theorem middle_count_eq (p : Fin d → Bool) (a : Fin d) :
    middleCount p a = 1 + (p a && suffix p a.succ).toNat := by
  unfold middleCount
  rw [suffix_step]
  cases p a <;> cases suffix p a.succ <;> rfl

theorem middle_trivial_clauses (p : Fin d → Bool) (a : Fin d) :
    (p a || !(suffix p a.castSucc) || suffix p a.succ) = true ∧
      !(p a && !(suffix p a.castSucc)) = true ∧
      !(!(suffix p a.castSucc) && suffix p a.succ) = true := by
  rw [suffix_step]
  cases p a <;> cases suffix p a.succ <;> simp

theorem middle_exact_iff (p : Fin d → Bool) (a : Fin d) :
    middleCount p a = 1 ↔ ¬ (p a = true ∧ ∃ j : Fin d, a < j ∧ p j = true) := by
  have arithmetic (b c : Bool) : 1+(b && c).toNat = 1 ↔ ¬ (b = true ∧ c = true) := by
    cases b <;> cases c <;> simp
  rw [middle_count_eq,arithmetic,suffix_true]
  rfl

theorem all_middle_exact_iff (p : Fin d → Bool) :
    (∀ a, middleCount p a = 1) ↔ (Finset.univ.filter (fun j => p j = true)).card ≤ 1 := by
  rw [Finset.card_le_one]
  constructor
  · intro all a ha b hb
    have sa := (Finset.mem_filter.mp ha).2
    have sb := (Finset.mem_filter.mp hb).2
    by_contra distinct
    rcases lt_or_gt_of_ne distinct with h | h
    · exact ((middle_exact_iff p a).mp (all a)) ⟨sa,b,h,sb⟩
    · exact ((middle_exact_iff p b).mp (all b)) ⟨sb,a,h,sa⟩
  · intro unique a
    apply (middle_exact_iff p a).mpr
    rintro ⟨sa,b,after,sb⟩
    exact (ne_of_lt after) (unique a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sa⟩)
      b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sb⟩))

/-- Exactness of the entire chain equals original single-fiber exactness on every assignment. -/
theorem fiber_exact_iff (p : Fin d → Bool) (wanted : Bool) :
    (suffix p 0).toNat = wanted.toNat ∧ (∀ a, middleCount p a = 1) ↔
      (Finset.univ.filter (fun j => p j = true)).card = wanted.toNat := by
  rw [low_exact_iff,all_middle_exact_iff]
  have positive : 0 < (Finset.univ.filter (fun j => p j = true)).card ↔ ∃ j, p j = true := by
    rw [Finset.card_pos]
    simp [Finset.Nonempty,Finset.mem_filter]
  rw [← positive]
  cases wanted
  · simp only [Bool.toNat_false,Bool.false_eq_true,iff_false]
    omega
  · simp only [Bool.toNat_true,eq_self,iff_true]
    omega

theorem private_count (b : Bool) : b.toNat + (!b).toNat = 1 := by
  cases b <;> rfl

end PEqualNP.ResolutionCover
