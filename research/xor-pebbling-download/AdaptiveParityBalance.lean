import Mathlib

namespace AdaptiveParityBalance

inductive QueryTree (I : Type*) where
  | leaf (value : Bool)
  | query (i : I) (zero one : QueryTree I)

namespace QueryTree

def depth {I : Type*} : QueryTree I → Nat
  | .leaf _ => 0
  | .query _ zero one => max zero.depth one.depth + 1

def evaluate {I : Type*} (p : I → Bool) : QueryTree I → Bool
  | .leaf value => value
  | .query i zero one => if p i then one.evaluate p else zero.evaluate p

def reads {I : Type*} [DecidableEq I] (p : I → Bool) : QueryTree I → Finset I
  | .leaf _ => ∅
  | .query i zero one => insert i (if p i then one.reads p else zero.reads p)

theorem card_reads_le_depth {I : Type*} [DecidableEq I] (p : I → Bool) (t : QueryTree I) :
    (t.reads p).card ≤ t.depth := by
  induction t with
  | leaf value => simp [reads, depth]
  | query i zero one hz ho =>
    simp only [reads, depth]
    split
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ho.trans (Nat.le_max_right _ _)))
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hz.trans (Nat.le_max_left _ _)))

theorem reads_evaluate_eq {I : Type*} [DecidableEq I] (p q : I → Bool) (t : QueryTree I)
    (h : ∀ i ∈ t.reads p, q i = p i) : t.reads q = t.reads p ∧ t.evaluate q = t.evaluate p := by
  induction t with
  | leaf value => simp [reads, evaluate]
  | query i zero one hz ho =>
    have atRoot := h i (by simp [reads])
    cases answer : p i
    · have stable := hz fun j hj => h j (by simpa [reads, answer] using Finset.mem_insert_of_mem hj)
      simpa [reads, evaluate, atRoot, answer] using
        And.intro (congrArg (insert i) stable.1) stable.2
    · have stable := ho fun j hj => h j (by simpa [reads, answer] using Finset.mem_insert_of_mem hj)
      simpa [reads, evaluate, atRoot, answer] using
        And.intro (congrArg (insert i) stable.1) stable.2

end QueryTree

def sign (value : Bool) : ℤ := if value then -1 else 1

@[simp] theorem sign_not (value : Bool) : sign (!value) = -sign value := by
  cases value <;> decide

private noncomputable def choosePort {I : Type*} (s : Finset I) : Option I := by
  classical
  exact if h : s.Nonempty then some h.choose else none

/-- A product of adaptive predictions has zero correlation with the XOR of
disjoint blocks that are longer than the query budget per prediction. -/
theorem balanced_characters {m l d : Nat} (hlt : d < l)
    (t : Fin m → QueryTree (Fin m × Fin l)) (hd : ∀ j, (t j).depth ≤ d)
    (S : Finset (Fin m)) (hS : S.Nonempty) :
    ∑ p : (Fin m × Fin l → Bool),
      (∏ j ∈ S, sign ((t j).evaluate p)) *
        (∏ i ∈ S ×ˢ (Finset.univ : Finset (Fin l)), sign (p i)) = 0 := by
  classical
  let target := S ×ˢ (Finset.univ : Finset (Fin l))
  let observed (p : Fin m × Fin l → Bool) := S.biUnion fun j => (t j).reads p
  have unread (p : Fin m × Fin l → Bool) : (target \ observed p).Nonempty := by
    have small : (observed p).card ≤ S.card * d := calc
      _ ≤ ∑ j ∈ S, ((t j).reads p).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ S, d := Finset.sum_le_sum fun j _ =>
        (QueryTree.card_reads_le_depth p (t j)).trans (hd j)
      _ = _ := by simp
    have large : S.card * d < target.card := by
      simpa [target] using Nat.mul_lt_mul_of_pos_left hlt (Finset.card_pos.mpr hS)
    by_contra none
    have subset : target ⊆ observed p := by
      intro i hi
      by_contra missing
      exact none ⟨i, Finset.mem_sdiff.mpr ⟨hi, missing⟩⟩
    exact (not_lt_of_ge ((Finset.card_le_card subset).trans small)) large
  let pivot (p : Fin m × Fin l → Bool) := (unread p).choose
  have pivot_mem (p : Fin m × Fin l → Bool) : pivot p ∈ target \ observed p := (unread p).choose_spec
  let flip (p : Fin m × Fin l → Bool) := Function.update p (pivot p) (!(p (pivot p)))
  have stable (p) (j) (hj : j ∈ S) :
      (t j).reads (flip p) = (t j).reads p ∧ (t j).evaluate (flip p) = (t j).evaluate p := by
    apply QueryTree.reads_evaluate_eq
    intro i hi
    have hne : i ≠ pivot p := by
      intro he
      exact (Finset.mem_sdiff.mp (pivot_mem p)).2 (Finset.mem_biUnion.mpr ⟨j, hj, he ▸ hi⟩)
    exact Function.update_of_ne hne _ _
  have reads_stable (p) : observed (flip p) = observed p := by
    exact Finset.biUnion_congr rfl fun j hj => (stable p j hj).1
  have pivot_stable (p) : pivot (flip p) = pivot p := by
    have h : choosePort (target \ observed (flip p)) = choosePort (target \ observed p) := by
      rw [reads_stable]
    simpa [choosePort, unread, pivot] using h
  have flip_twice : Function.Involutive flip := by
    intro p
    funext i
    by_cases hi : i = pivot p
    · subst i
      simp [flip, pivot_stable]
    · simp [flip, pivot_stable, hi, Function.update_of_ne]
  let f (p : Fin m × Fin l → Bool) :=
    (∏ j ∈ S, sign ((t j).evaluate p)) * (∏ i ∈ target, sign (p i))
  have opposite (p) : f (flip p) = -f p := by
    have hs : (∏ j ∈ S, sign ((t j).evaluate (flip p))) = (∏ j ∈ S, sign ((t j).evaluate p)) :=
      Finset.prod_congr rfl fun j hj => congrArg sign (stable p j hj).2
    have hm : pivot p ∈ target := (Finset.mem_sdiff.mp (pivot_mem p)).1
    have hp : (∏ i ∈ target, sign (flip p i)) = -(∏ i ∈ target, sign (p i)) := by
      rw [← Finset.insert_erase hm, Finset.prod_insert (Finset.notMem_erase _ _),
        Finset.prod_insert (Finset.notMem_erase _ _)]
      have tail : (∏ i ∈ target.erase (pivot p), sign (flip p i)) =
          (∏ i ∈ target.erase (pivot p), sign (p i)) :=
        Finset.prod_congr rfl fun i hi => congrArg sign (Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _)
      simp [flip, tail]
    dsimp [f]
    rw [hs, hp, mul_neg]
  have reindex := Fintype.sum_equiv (flip_twice.toPerm flip)
    (fun p => f (flip p)) f (fun p => rfl)
  simp_rw [opposite, Finset.sum_neg_distrib] at reindex
  change (∑ p, f p) = 0
  omega

def errorSign {m l : Nat} (t : Fin m → QueryTree (Fin m × Fin l))
    (p : Fin m × Fin l → Bool) (j : Fin m) : ℤ :=
  sign ((t j).evaluate p) * ∏ i : Fin l, sign (p (j, i))

private theorem sign_sq (b : Bool) : (sign b)^2 = 1 := by
  cases b <;> decide

private theorem errorSign_sq {m l : Nat} (t : Fin m → QueryTree (Fin m × Fin l))
    (p : Fin m × Fin l → Bool) (j : Fin m) : (errorSign t p j)^2 = 1 := by
  simp only [errorSign, mul_pow, ← Finset.prod_pow, sign_sq, Finset.prod_const_one, one_mul]

private theorem error_character_sum {m l d : Nat} (hlt : d < l)
    (t : Fin m → QueryTree (Fin m × Fin l)) (hd : ∀ j, (t j).depth ≤ d)
    (S : Finset (Fin m)) (hS : S.Nonempty) :
    ∑ p, ∏ j ∈ S, errorSign t p j = 0 := by
  simpa only [errorSign, Finset.prod_mul_distrib, Finset.prod_product] using
    balanced_characters hlt t hd S hS

private theorem unit_factor (a b : ℤ) (ha : a^2 = 1) (hb : b^2 = 1) :
    1 + a * b = if b = a then 2 else 0 := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hb with rfl | rfl <;> decide

/-- Every error sign vector occurs on exactly the same number of input words. -/
theorem error_count_uniform {m l d : Nat} (hlt : d < l)
    (t : Fin m → QueryTree (Fin m × Fin l)) (hd : ∀ j, (t j).depth ≤ d)
    (wanted : Fin m → Bool) :
    (2 : ℤ)^m * ((Finset.univ.filter fun p => ∀ j, errorSign t p j = sign (wanted j)).card : ℤ) =
      Fintype.card (Fin m × Fin l → Bool) := by
  classical
  have moment : ∑ p : (Fin m × Fin l → Bool),
      ∏ j : Fin m, (1 + sign (wanted j) * errorSign t p j) =
      (Fintype.card (Fin m × Fin l → Bool) : ℤ) := by
    simp_rw [Finset.prod_one_add]
    rw [Finset.sum_comm, Finset.sum_eq_single (∅ : Finset (Fin m))]
    · simp
    · intro S _ hne
      simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
      rw [error_character_sum hlt t hd S (Finset.nonempty_iff_ne_empty.mpr hne), mul_zero]
    · simp
  have indicator (p : Fin m × Fin l → Bool) :
      (∏ j : Fin m, (1 + sign (wanted j) * errorSign t p j)) =
      if ∀ j, errorSign t p j = sign (wanted j) then (2 : ℤ)^m else 0 := by
    simp_rw [unit_factor _ _ (sign_sq _) (errorSign_sq _ _ _)]
    by_cases h : ∀ j, errorSign t p j = sign (wanted j)
    · simp [h]
    · rw [ite_eq_right h]
      obtain ⟨j, hj⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  simp_rw [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at moment
  simpa only [mul_comm] using moment

end AdaptiveParityBalance

#print axioms AdaptiveParityBalance.balanced_characters
#print axioms AdaptiveParityBalance.error_count_uniform
