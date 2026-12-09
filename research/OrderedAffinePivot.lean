import Mathlib

namespace PEqualNP.Research.OrderedAffinePivot

open Finset
open scoped BigOperators

abbrev Bits (n : ℕ) := Fin n → ZMod 2

abbrev Coefficients (n : ℕ) := Fin n → Fin n → ZMod 2

/-- Bit indices increase with significance. -/
def LexLE {n : ℕ} (x y : Bits n) : Prop :=
  x = y ∨ ∃ i, x i = 0 ∧ y i = 1 ∧ ∀ j, i < j → x j = y j

def eval {n : ℕ} (A : Coefficients n) (c x : Bits n) : Bits n :=
  fun j => c j + ∑ i, A j i * x i

def unit {n : ℕ} (i : Fin n) : Bits n :=
  fun j => if j = i then 1 else 0

def Pivot {n : ℕ} (A : Coefficients n) (i p : Fin n) : Prop :=
  A p i = 1 ∧ ∀ j, p < j → A j i = 0

def IdentityRow {n : ℕ} (A : Coefficients n) (c : Bits n) (j : Fin n) : Prop :=
  c j = 0 ∧ ∀ i, A j i = if i = j then 1 else 0

private theorem bit_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt := ZMod.val_lt a
  have he : a.val = 0 ∨ a.val = 1 := by omega
  rcases he with h | h
  · exact Or.inl (ZMod.val_injective 2 (by simpa only [ZMod.val_zero] using h))
  · exact Or.inr (ZMod.val_injective 2 (by rw [ZMod.val_one_eq_one_mod]; exact h))

private theorem lex_at_highest_difference {n : ℕ} {x y : Bits n} {p : Fin n}
    (horder : LexLE x y) (hne : x p ≠ y p) (hupper : ∀ j, p < j → x j = y j) :
    x p = 0 ∧ y p = 1 := by
  rcases horder with rfl | ⟨j, hj₀, hj₁, hj⟩
  · exact (hne rfl).elim
  · rcases lt_trichotomy j p with h | rfl | h
    · exact (hne (hj p h)).elim
    · exact ⟨hj₀, hj₁⟩
    · have he := hupper j h
      rw [hj₀, hj₁] at he
      exact (zero_ne_one he).elim

private theorem add_unit_ordered {n : ℕ} (x : Bits n) (i : Fin n) (hi : x i = 0) :
    LexLE x (x + unit i) := by
  right
  refine ⟨i, hi, ?_, ?_⟩
  · simp [unit, hi]
  · intro j hj
    simp [unit, ne_of_gt hj]

private theorem units_ordered {n : ℕ} {i j : Fin n} (hij : i < j) :
    LexLE (unit i) (unit j) := by
  right
  refine ⟨j, ?_, ?_, ?_⟩
  · simp [unit, ne_of_gt hij]
  · simp [unit]
  · intro k hk
    simp [unit, ne_of_gt hk, ne_of_gt (hij.trans hk)]

private theorem eval_add_unit {n : ℕ} (A : Coefficients n) (c x : Bits n) (i j : Fin n) :
    eval A c (x + unit i) j = eval A c x j + A j i := by
  simp only [eval, Pi.add_apply, mul_add, sum_add_distrib, add_assoc]
  congr 1
  simp [unit, mul_ite]

private theorem eval_unit {n : ℕ} (A : Coefficients n) (c : Bits n) (i j : Fin n) :
    eval A c (unit i) j = c j + A j i := by
  simp [eval, unit, mul_ite]

private theorem eval_zero {n : ℕ} (A : Coefficients n) (c : Bits n) (j : Fin n) :
    eval A c 0 j = c j := by
  simp [eval]

private theorem add_one_ne (a : ZMod 2) : a ≠ a + 1 := by
  rcases bit_zero_or_one a with rfl | rfl <;> decide

private theorem pivot_exists {n : ℕ} {A : Coefficients n} {i : Fin n}
    (hcol : ∃ j, A j i ≠ 0) : ∃ p, Pivot A i p := by
  let active := (univ : Finset (Fin n)).filter fun j => A j i ≠ 0
  have hne : active.Nonempty := by
    obtain ⟨j, hj⟩ := hcol
    exact ⟨j, by simp [active, hj]⟩
  let p := active.max' hne
  have hpm : p ∈ active := max'_mem _ _
  have hp : A p i ≠ 0 := (mem_filter.mp hpm).2
  refine ⟨p, (bit_zero_or_one _).resolve_left hp, ?_⟩
  intro j hj
  by_contra h
  have hmem : j ∈ active := by simp [active, h]
  exact (not_le_of_gt hj) (le_max' _ _ hmem)

/-- A nonzero column's highest pivot is an unmodified copy of its input bit. -/
theorem pivot_row {n : ℕ} {A : Coefficients n} {c : Bits n}
    (mono : ∀ x y, LexLE x y → LexLE (eval A c x) (eval A c y))
    {i p : Fin n} (hp : Pivot A i p) :
    c p = 0 ∧ ∀ j ≠ i, A p j = 0 := by
  have hpivot (x : Bits n) (hi : x i = 0) : eval A c x p = 0 := by
    have horder := mono x (x + unit i) (add_unit_ordered x i hi)
    have hd : eval A c x p ≠ eval A c (x + unit i) p := by
      rw [eval_add_unit, hp.1]
      exact add_one_ne _
    have hu (j : Fin n) (hj : p < j) : eval A c x j = eval A c (x + unit i) j := by
      simp [eval_add_unit, hp.2 j hj]
    exact (lex_at_highest_difference horder hd hu).1
  have hc : c p = 0 := by simpa [eval_zero] using hpivot 0 rfl
  refine ⟨hc, ?_⟩
  intro j hj
  have h : unit j i = 0 := by simp [unit, Ne.symm hj]
  simpa [eval_unit, hc] using hpivot (unit j) h

private theorem pivots_above {n : ℕ} {A : Coefficients n} {c : Bits n}
    (mono : ∀ x y, LexLE x y → LexLE (eval A c x) (eval A c y))
    {i j p : Fin n} (hp : Pivot A i p) (hij : i < j) :
    ∃ q, Pivot A j q := by
  apply pivot_exists
  by_contra! hzero
  have horder := mono (unit i) (unit j) (units_ordered hij)
  have hleft : eval A c (unit i) p = c p + 1 := by simp [eval_unit, hp.1]
  have hright : eval A c (unit j) p = c p := by simp [eval_unit, hzero]
  have hd : eval A c (unit i) p ≠ eval A c (unit j) p := by
    rw [hleft, hright]
    exact Ne.symm (add_one_ne _)
  have hu (k : Fin n) (hk : p < k) : eval A c (unit i) k = eval A c (unit j) k := by
    simp [eval_unit, hzero, hp.2 k hk]
  have hh := lex_at_highest_difference horder hd hu
  have hc := (pivot_row mono hp).1
  rw [hleft, hc, zero_add] at hh
  exact one_ne_zero hh.1

private theorem pivots_increasing {n : ℕ} {A : Coefficients n} {c : Bits n}
    (mono : ∀ x y, LexLE x y → LexLE (eval A c x) (eval A c y))
    {i j p q : Fin n} (hp : Pivot A i p) (hq : Pivot A j q) (hij : i < j) : p < q := by
  have hrow := pivot_row mono hp
  have hne : p ≠ q := by
    rintro rfl
    exact zero_ne_one ((hrow.2 j (ne_of_gt hij)).symm.trans hq.1)
  by_contra! hqp
  have hqp' : q < p := lt_of_le_of_ne hqp (Ne.symm hne)
  have hleft : eval A c (unit i) p = 1 := by simp [eval_unit, hrow.1, hp.1]
  have hright : eval A c (unit j) p = 0 := by simp [eval_unit, hrow.1, hq.2 p hqp']
  have hd : eval A c (unit i) p ≠ eval A c (unit j) p := by simp [hleft, hright]
  have hu (k : Fin n) (hk : p < k) : eval A c (unit i) k = eval A c (unit j) k := by
    simp [eval_unit, hp.2 k hk, hq.2 k (hqp'.trans hk)]
  have hh := lex_at_highest_difference (mono _ _ (units_ordered hij)) hd hu
  exact one_ne_zero (hleft.symm.trans hh.1)

private theorem pivots_distance {n : ℕ} {A : Coefficients n} {c : Bits n}
    (mono : ∀ x y, LexLE x y → LexLE (eval A c x) (eval A c y))
    {i p : Fin n} (hp : Pivot A i p) :
    ∀ (k : ℕ) (hk : i.val + k < n) (q : Fin n),
      Pivot A ⟨i.val + k, hk⟩ q → p.val + k ≤ q.val := by
  intro k
  induction k with
  | zero =>
    intro hk q hq
    have hqi : Pivot A i q := by simpa only [Nat.add_zero, Fin.eta] using hq
    have he : p = q := by
      rcases lt_trichotomy p q with h | h | h
      · exact (zero_ne_one ((hp.2 q h).symm.trans hqi.1)).elim
      · exact h
      · exact (zero_ne_one ((hqi.2 p h).symm.trans hp.1)).elim
    omega
  | succ k ih =>
    intro hk q hq
    let j : Fin n := ⟨i.val + k, by omega⟩
    have hj : ∃ p', Pivot A j p' := by
      by_cases hs : i = j
      · exact ⟨p, hs ▸ hp⟩
      · have hij : i < j := by
          have hv : i.val ≠ j.val := fun he => hs (Fin.ext he)
          change i.val < i.val + k
          change i.val ≠ i.val + k at hv
          omega
        exact pivots_above mono hp hij
    obtain ⟨p', hp'⟩ := hj
    have hd := ih (by omega) p' hp'
    have hs := pivots_increasing mono hp' hq (show j < ⟨i.val + (k+1), hk⟩ from by
      change i.val + k < i.val + (k + 1)
      omega)
    omega

/-- Monotonicity allows pivots to move only toward less significant bits. -/
theorem pivot_le_input {n : ℕ} {A : Coefficients n} {c : Bits n}
    (mono : ∀ x y, LexLE x y → LexLE (eval A c x) (eval A c y))
    {i p : Fin n} (hp : Pivot A i p) : p ≤ i := by
  let top : Fin n := ⟨n - 1, by have := i.isLt; omega⟩
  have hex : ∃ q, Pivot A top q := by
    by_cases h : i = top
    · exact ⟨p, h ▸ hp⟩
    · apply pivots_above mono hp
      have he : i.val ≠ top.val := fun hval => h (Fin.ext hval)
      have hbound := i.isLt
      change i.val < n - 1
      change i.val ≠ n - 1 at he
      omega
  obtain ⟨q, hq⟩ := hex
  have hit := i.isLt
  have hqt := q.isLt
  have hk : i.val + (n - 1 - i.val) < n := by omega
  have he : (⟨i.val + (n - 1 - i.val), hk⟩ : Fin n) = top :=
    Fin.ext (by change i.val + (n - 1 - i.val) = n - 1; omega)
  have hd := pivots_distance mono hp (n - 1 - i.val) hk q (he.symm ▸ hq)
  omega

/-- Every affine ordered output bit is either unchanged or an overwrite by
strictly more significant bits. -/
theorem identity_or_overwrite {n : ℕ} {A : Coefficients n} {c : Bits n}
    (mono : ∀ x y, LexLE x y → LexLE (eval A c x) (eval A c y)) (j : Fin n) :
    IdentityRow A c j ∨ ∀ i ≤ j, A j i = 0 := by
  by_cases h : ∃ i ≤ j, A j i ≠ 0
  · obtain ⟨i, hij, hji⟩ := h
    obtain ⟨p, hp⟩ := pivot_exists ⟨j, hji⟩
    have hpi := pivot_le_input mono hp
    have hjp : j ≤ p := by
      by_contra! hlt
      exact hji (hp.2 j hlt)
    have hji' : j = i := le_antisymm (hjp.trans hpi) hij
    have hpj : p = j := le_antisymm (hpi.trans hij) hjp
    subst i
    subst p
    have hrow := pivot_row mono hp
    left
    refine ⟨hrow.1, ?_⟩
    intro i
    by_cases he : i = j
    · simpa [he] using hp.1
    · simp [he, hrow.2 i he]
  · right
    intro i hi
    by_contra hn
    exact h ⟨i, hi, hn⟩

/-- The unchanged rows form a most-significant prefix. -/
theorem identity_rows_above {n : ℕ} {A : Coefficients n} {c : Bits n}
    (mono : ∀ x y, LexLE x y → LexLE (eval A c x) (eval A c y))
    {j k : Fin n} (hrow : IdentityRow A c j) (hjk : j ≤ k) :
    IdentityRow A c k := by
  have hj : A j j = 1 := by simpa using hrow.2 j
  obtain ⟨p, hp⟩ := pivot_exists (A := A) (i := j) ⟨j, by simp [hj]⟩
  have hpj : p ≤ j := pivot_le_input mono hp
  have hjp : j ≤ p := by
    by_contra! hlt
    exact one_ne_zero (hj.symm.trans (hp.2 j hlt))
  have hep : p = j := le_antisymm hpj hjp
  subst p
  by_cases he : j = k
  · exact he ▸ hrow
  · obtain ⟨q, hq⟩ := pivots_above mono hp (lt_of_le_of_ne hjk he)
    have hqk := pivot_le_input mono hq
    have hk : j.val + (k.val - j.val) < n := by have := k.isLt; omega
    have heq : (⟨j.val + (k.val - j.val), hk⟩ : Fin n) = k :=
      Fin.ext (by change j.val + (k.val - j.val) = k.val; omega)
    have hd := pivots_distance mono hp (k.val-j.val) hk q (heq.symm ▸ hq)
    have hqeq : q = k := by apply Fin.ext; omega
    subst q
    rcases identity_or_overwrite mono k with h | h
    · exact h
    · exact (one_ne_zero (hq.1.symm.trans (h k le_rfl))).elim

private theorem eval_of_identity_row {n : ℕ} {A : Coefficients n} {c : Bits n}
    {j : Fin n} (h : IdentityRow A c j) (x : Bits n) :
    eval A c x j = x j := by
  simp [eval, h.1, h.2, ite_mul]

def DependsOnTail {n : ℕ} {α : Type*} (g : Bits n → α) (j : ℕ) : Prop :=
  ∀ x y, (∀ i, j ≤ i.val → x i = y i) → g x = g y

/-- If the least supported row is preserved, the whole suffix readout is preserved. -/
theorem compose_of_identity_row {n : ℕ} {α : Type*}
    {A : Coefficients n} {c : Bits n}
    (mono : ∀ x y, LexLE x y → LexLE (eval A c x) (eval A c y))
    {g : Bits n → α} {j : Fin n} (dep : DependsOnTail g j.val)
    (h : IdentityRow A c j) :
    g ∘ eval A c = g := by
  funext x
  apply dep
  intro k hk
  exact eval_of_identity_row (identity_rows_above mono h hk) x

/-- At a changing letter the least possible input dependency is removed. -/
theorem compose_depends_higher {n : ℕ} {α : Type*}
    {A : Coefficients n} {c : Bits n}
    (mono : ∀ x y, LexLE x y → LexLE (eval A c x) (eval A c y))
    {g : Bits n → α} {j : Fin n} (dep : DependsOnTail g j.val)
    (hchange : ¬IdentityRow A c j) :
    DependsOnTail (g ∘ eval A c) (j.val + 1) := by
  intro x y hxy
  apply dep
  intro k hk
  rcases identity_or_overwrite mono k with h | h
  · have hjk : j < k := by
      apply lt_of_le_of_ne (show j ≤ k from hk)
      intro he
      subst k
      exact hchange h
    rw [eval_of_identity_row h x, eval_of_identity_row h y]
    exact hxy k (by omega)
  · unfold eval
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases hi : i ≤ k
    · simp [h i hi]
    · rw [hxy i (by
        have hki : k < i := lt_of_not_ge hi
        omega)]

end PEqualNP.Research.OrderedAffinePivot

#print axioms PEqualNP.Research.OrderedAffinePivot.pivot_row
#print axioms PEqualNP.Research.OrderedAffinePivot.pivot_le_input
#print axioms PEqualNP.Research.OrderedAffinePivot.identity_or_overwrite
#print axioms PEqualNP.Research.OrderedAffinePivot.identity_rows_above
#print axioms PEqualNP.Research.OrderedAffinePivot.compose_of_identity_row
#print axioms PEqualNP.Research.OrderedAffinePivot.compose_depends_higher
