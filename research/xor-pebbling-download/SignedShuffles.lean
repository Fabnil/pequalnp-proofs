import Mathlib

namespace SignedShuffles

open scoped BigOperators

/-- A merged level consumes the next level on the left, the right, or both. -/
inductive Step where
  | left
  | right
  | both
  deriving DecidableEq

def prepend (s : Step) : List Step ↪ List Step := ⟨List.cons s, List.cons_injective⟩

def shuffles (a b : ℕ) : Finset (List Step) :=
  match a, b with
  | 0, 0 => {[]}
  | a + 1, 0 => (shuffles a 0).map (prepend .left)
  | 0, b + 1 => (shuffles 0 b).map (prepend .right)
  | a + 1, b + 1 =>
    (shuffles a (b + 1)).map (prepend .left) ∪
      (shuffles (a + 1) b).map (prepend .right) ∪
      (shuffles a b).map (prepend .both)
  termination_by a + b

def consumption : List Step → ℕ × ℕ
  | [] => (0, 0)
  | .left :: tail => ((consumption tail).1 + 1, (consumption tail).2)
  | .right :: tail => ((consumption tail).1, (consumption tail).2 + 1)
  | .both :: tail => ((consumption tail).1 + 1, (consumption tail).2 + 1)

private theorem mem_prepend {c : Step} {T : Finset (List Step)} {w : List Step} :
    w ∈ T.map (prepend c) ↔ ∃ t ∈ T, c :: t = w := Finset.mem_map

/-- The finite set enumerates exactly the possible order-preserving merges with ties. -/
theorem mem_shuffles_iff (a b : ℕ) (w : List Step) :
    w ∈ shuffles a b ↔ consumption w = (a, b) := by
  match a, b with
  | 0, 0 =>
    cases w with
    | nil => simp [shuffles, consumption]
    | cons c t => cases c <;> simp [shuffles, consumption, Prod.ext_iff]
  | a + 1, 0 =>
    cases w with
    | nil => simp [shuffles, consumption, prepend, Prod.ext_iff]
    | cons c t =>
      cases c <;> simp [shuffles, consumption, prepend, mem_shuffles_iff a 0, Prod.ext_iff]
  | 0, b + 1 =>
    cases w with
    | nil => simp [shuffles, consumption, prepend, Prod.ext_iff]
    | cons c t =>
      cases c <;> simp [shuffles, consumption, prepend, mem_shuffles_iff 0 b, Prod.ext_iff]
  | a + 1, b + 1 =>
    cases w with
    | nil => simp [shuffles, consumption, prepend, Prod.ext_iff]
    | cons c t =>
      cases c <;> simp [shuffles, consumption, prepend, mem_shuffles_iff a (b + 1),
        mem_shuffles_iff (a + 1) b, mem_shuffles_iff a b, Prod.ext_iff]
  termination_by a + b

def signed (T : Finset (List Step)) : ℤ := ∑ w ∈ T, (-1 : ℤ) ^ w.length

private theorem signed_prepend (c : Step) (T : Finset (List Step)) :
    signed (T.map (prepend c)) = -signed T := by
  unfold signed
  rw [Finset.sum_map, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro w _
  change (-1 : ℤ) ^ (w.length + 1) = -(-1 : ℤ) ^ w.length
  rw [pow_succ, mul_neg_one]

private theorem prepend_disjoint {c d : Step} (h : c ≠ d)
    (T U : Finset (List Step)) : Disjoint (T.map (prepend c)) (U.map (prepend d)) := by
  apply Finset.disjoint_left.mpr
  rintro w hw hw'
  obtain ⟨t, _, rfl⟩ := mem_prepend.mp hw
  obtain ⟨u, _, he⟩ := mem_prepend.mp hw'
  exact h (List.cons.inj he).1.symm

private theorem signed_union {T U : Finset (List Step)} (h : Disjoint T U) :
    signed (T ∪ U) = signed T + signed U := Finset.sum_union h

/-- The alternating weight of a shuffle gap is unaffected by combining two tables. -/
theorem signed_shuffles (a b : ℕ) : signed (shuffles a b) = (-1 : ℤ) ^ (a + b) := by
  match a, b with
  | 0, 0 => simp [signed, shuffles]
  | a + 1, 0 =>
    rw [shuffles, signed_prepend, signed_shuffles a 0]
    simp [pow_succ]
  | 0, b + 1 =>
    rw [shuffles, signed_prepend, signed_shuffles 0 b]
    simp [pow_succ]
  | a + 1, b + 1 =>
    rw [shuffles, signed_union (Finset.disjoint_union_left.mpr
      ⟨prepend_disjoint (by decide : Step.left ≠ .both) _ _,
       prepend_disjoint (by decide : Step.right ≠ .both) _ _⟩),
      signed_union (prepend_disjoint (by decide : Step.left ≠ .right) _ _)]
    rw [signed_prepend, signed_prepend, signed_prepend,
      signed_shuffles a (b + 1), signed_shuffles (a + 1) b, signed_shuffles a b]
    have h : a + 1 + b = a + b + 1 := by omega
    have h' : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
    rw [Nat.add_assoc a b 1 |>.symm, h, h']
    simp only [pow_succ]
    ring
  termination_by a + b

/-- A new visible level either occupies one of the gaps or ties an old hidden level. -/
theorem signed_introduce (r : ℕ) :
    ((r : ℤ) + 1) * (-1 : ℤ) ^ r + (r : ℤ) * (-1 : ℤ) ^ (r - 1) = (-1 : ℤ) ^ r := by
  cases r with
  | zero => norm_num
  | succ r => simp [pow_succ]; ring

private theorem parity_sub {n k : ℕ} (h : k ≤ n) :
    (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ n * (-1 : ℤ) ^ k := by
  symm
  calc
    (-1 : ℤ) ^ n * (-1 : ℤ) ^ k = ((-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by
      apply congrArg (fun s : ℤ => s * (-1 : ℤ) ^ k)
      rw [← pow_add, Nat.sub_add_cancel h]
    _ = (-1 : ℤ) ^ (n - k) := by
      rw [mul_assoc, ← pow_add, show k + k = 2 * k by omega, pow_mul]
      norm_num

/-- Summing over all nonempty choices for the next rank level preserves the sign
prescribed by the number of remaining vertices. -/
theorem signed_frontier {α : Type*} [DecidableEq α] {todo avail : Finset α}
    (hSub : avail ⊆ todo) (hne : avail.Nonempty) :
    (∑ L ∈ avail.powerset.erase ∅, -((-1 : ℤ) ^ (todo.card - L.card))) =
      (-1 : ℤ) ^ todo.card := by
  have hsum := Finset.sum_powerset_neg_one_pow_card_of_nonempty hne
  have hErase : (∑ L ∈ avail.powerset.erase ∅, (-1 : ℤ) ^ L.card) + 1 = 0 := by
    have h := Finset.sum_erase_add avail.powerset
      (fun L : Finset α => (-1 : ℤ) ^ L.card) (Finset.empty_mem_powerset avail)
    rw [hsum] at h
    simpa only [Finset.card_empty, pow_zero] using h
  have hMinus : (∑ L ∈ avail.powerset.erase ∅, (-1 : ℤ) ^ L.card) = -1 := by omega
  calc
    _ = ∑ L ∈ avail.powerset.erase ∅, -((-1 : ℤ) ^ todo.card * (-1 : ℤ) ^ L.card) := by
      apply Finset.sum_congr rfl
      intro L hL
      rw [parity_sub (Finset.card_le_card ((Finset.mem_powerset.mp
        (Finset.mem_of_mem_erase hL)).trans hSub))]
    _ = _ := by rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hMinus, mul_neg_one, neg_neg]

section RankLevels

variable {α : Type*} [DecidableEq α]

private theorem frontierSubset {todo avail L : Finset α} (hSub : avail ⊆ todo)
    (hL : L ∈ avail.powerset.erase ∅) : L ⊆ todo :=
  (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hL)).trans hSub

private theorem frontierShrinks {todo avail L : Finset α} (hSub : avail ⊆ todo)
    (hL : L ∈ avail.powerset.erase ∅) : (todo \ L).card < todo.card := by
  have hp : 0 < L.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hL).1)
  have hle := Finset.card_le_card (frontierSubset hSub hL)
  rw [Finset.card_sdiff_of_subset (frontierSubset hSub hL)]
  omega

/-- Every nonempty subset of the available vertices can be the next rank level. -/
def rankWeight (available : Finset α → Finset α) (hSub : ∀ todo, available todo ⊆ todo)
    (todo : Finset α) : ℤ :=
  if todo = ∅ then 1 else
    ∑ L ∈ ((available todo).powerset.erase ∅).attach,
      -rankWeight available hSub (todo \ L.val)
  termination_by todo.card
  decreasing_by exact frontierShrinks (hSub todo) L.property

theorem rankWeight_eq (available : Finset α → Finset α) (hSub : ∀ todo, available todo ⊆ todo)
    (whole todo : Finset α) (hTodo : todo ⊆ whole)
    (hNonempty : ∀ U ⊆ whole, U.Nonempty → (available U).Nonempty) :
    rankWeight available hSub todo = (-1 : ℤ) ^ todo.card := by
  rw [rankWeight]
  split
  · rename_i hEmpty
    simp [hEmpty]
  · rename_i hNotEmpty
    calc
      _ = ∑ L ∈ ((available todo).powerset.erase ∅).attach,
          -((-1 : ℤ) ^ (todo.card - L.val.card)) := by
        apply Finset.sum_congr rfl
        intro L _
        rw [rankWeight_eq available hSub whole (todo \ L.val)
          ((Finset.sdiff_subset).trans hTodo) hNonempty,
          Finset.card_sdiff_of_subset (frontierSubset (hSub todo) L.property)]
      _ = _ := by
        exact (Finset.sum_attach _ (fun L : Finset α => -((-1 : ℤ) ^ (todo.card - L.card)))).trans
          (signed_frontier (hSub todo) (hNonempty todo hTodo
            (Finset.nonempty_iff_ne_empty.mpr hNotEmpty)))
  termination_by todo.card
  decreasing_by exact frontierShrinks (hSub todo) L.property

end RankLevels

/-- The alternating sum over nonempty subsets that hit `A` isolates equality with
the entire ground set, provided the latter is nonempty. -/
theorem signed_hits {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : A ⊆ B) :
    (∑ S ∈ B.powerset.erase ∅, if Disjoint S A then 0 else -((-1 : ℤ) ^ S.card)) =
      if A = B ∧ B.Nonempty then 1 else 0 := by
  have hErase : (∑ S ∈ B.powerset.erase ∅,
      if Disjoint S A then 0 else -((-1 : ℤ) ^ S.card)) =
      ∑ S ∈ B.powerset, if Disjoint S A then 0 else -((-1 : ℤ) ^ S.card) := by
    have hEmpty : Disjoint (∅ : Finset α) A := by simp
    simpa only [hEmpty, ite_true, add_zero] using Finset.sum_erase_add B.powerset
      (fun S : Finset α => if Disjoint S A then 0 else -((-1 : ℤ) ^ S.card))
      (Finset.empty_mem_powerset B)
  have hFilter : B.powerset.filter (fun S => Disjoint S A) = (B \ A).powerset := by
    ext S
    simp [Finset.mem_powerset, Finset.subset_sdiff]
  have hSplit : ∀ S : Finset α,
      (if Disjoint S A then 0 else -((-1 : ℤ) ^ S.card)) =
      (if Disjoint S A then (-1 : ℤ) ^ S.card else 0) - (-1 : ℤ) ^ S.card := by
    intro S
    split <;> simp_all
  rw [hErase, Finset.sum_congr rfl (fun S _ => hSplit S), Finset.sum_sub_distrib,
    ← Finset.sum_filter, hFilter, Finset.sum_powerset_neg_one_pow_card,
    Finset.sum_powerset_neg_one_pow_card]
  by_cases hEq : A = B
  · subst A
    by_cases hEmpty : B = ∅ <;> simp [hEmpty, Finset.nonempty_iff_ne_empty]
  · have hDiff : B \ A ≠ ∅ := fun he =>
      hEq (Finset.Subset.antisymm hAB (Finset.sdiff_eq_empty_iff_subset.mp he))
    have hB : B ≠ ∅ := by
      intro he
      have hA : A = ∅ := Finset.subset_empty.mp (he ▸ hAB)
      exact hEq (hA.trans he.symm)
    simp [hEq, hDiff, hB]

#print axioms mem_shuffles_iff
#print axioms signed_shuffles
#print axioms signed_introduce
#print axioms signed_frontier
#print axioms rankWeight_eq
#print axioms signed_hits

end SignedShuffles
