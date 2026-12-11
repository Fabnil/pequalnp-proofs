import Mathlib

namespace ExplicitShiftCore

def bit (a : Bool) : ℤ := if a then 1 else 0

def allEqual (a b c : Bool) : ℤ := if a = b ∧ b = c then 1 else 0

def majority (a b c : Bool) : Bool := if a = b then a else c

def mismatch (a b : Bool) : ℤ := if a = b then 0 else 1

/-- The three-port consistency guard has degree two, despite all three
coordinates being essential. -/
theorem equal_guard_quadratic (a b c : Bool) :
    allEqual a b c = 1 - bit a - bit b - bit c +
      bit a * bit b + bit b * bit c + bit c * bit a := by
  cases a <;> cases b <;> cases c <;> decide

/-- The majority rounds an inconsistent triple at the price of exactly
one changed incidence. -/
theorem charge_majority (a b c : Bool) :
    let m := majority a b c
    mismatch a m + mismatch b m + mismatch c m = 1 - allEqual a b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem edge_charge (a b u v : Bool) :
    mismatch a b ≤ mismatch u v + mismatch a u + mismatch b v := by
  cases a <;> cases b <;> cases u <;> cases v <;> decide

def height {I : Type} [Fintype I] (constant : ℤ) (coeff : I → ℤ) (x : I → Bool) : ℤ :=
  constant + ∑ i, if x i then coeff i else 0

/-- Independent affine coordinates realize a range width equal to the sum
of the absolute coefficients. -/
theorem coefficients_fit_in_span {I : Type} [Fintype I] (constant D : ℤ) (coeff : I → ℤ)
    (bounded : ∀ x, -D ≤ height constant coeff x ∧ height constant coeff x ≤ D) :
    (∑ i, |coeff i|) ≤ 2 * D := by
  let high (i : I) := decide (0 ≤ coeff i)
  let low (i : I) := decide (coeff i < 0)
  have eq : height constant coeff high - height constant coeff low = ∑ i, |coeff i| := by
    simp only [height, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ coeff i
    · simp [high, low, h, not_lt_of_ge h, abs_of_nonneg h]
    · have hn : coeff i < 0 := lt_of_not_ge h
      simp [high, low, h, hn, abs_of_neg hn]
  have hmax := (bounded high).2
  have hmin := (bounded low).1
  omega

theorem every_coefficient_costs {I : Type} [Fintype I] (constant D k : ℤ) (coeff : I → ℤ)
    (bounded : ∀ x, -D ≤ height constant coeff x ∧ height constant coeff x ≤ D)
    (cost : ∀ i, k ≤ |coeff i|) : (Fintype.card I : ℤ) * k ≤ 2 * D := by
  calc
    (Fintype.card I : ℤ) * k = ∑ _i : I, k := by simp
    _ ≤ ∑ i, |coeff i| := Finset.sum_le_sum fun i _ => cost i
    _ ≤ 2 * D := coefficients_fit_in_span constant D coeff bounded

def clip (N x : ℤ) : ℤ := min N (max 0 x)

def run (N : ℤ) : List ℤ → ℤ → ℤ
  | [], x => x
  | d :: w, x => run N w (clip N (x + d))

def staysInside (N x : ℤ) (w : List ℤ) : Prop :=
  ∀ j ≤ w.length, 0 ≤ x + (w.take j).sum ∧ x + (w.take j).sum ≤ N

/-- A trajectory which fits throughout the chain is translated by its
signed net displacement. -/
theorem run_eq_translate (N : ℤ) (w : List ℤ) (x : ℤ) (inside : staysInside N x w) :
    run N w x = x + w.sum := by
  induction w generalizing x with
  | nil => simp [run]
  | cons d w ih =>
    have initial := inside 1 (by simp)
    have hd : clip N (x+d) = x+d := by
      simp at initial
      simp [clip, max_eq_right initial.1, min_eq_right initial.2]
    have remain : staysInside N (x+d) w := by
      intro j hj
      have h := inside (j+1) (by simpa using hj)
      simpa [List.take_succ_cons, add_assoc] using h
    simp only [run, hd, ih _ remain, List.sum_cons, add_assoc]

def closedAlong (N : ℤ) (w : List ℤ) (label : ℕ → ℤ → Bool) (time : ℕ) : Prop :=
  ∀ (i : ℕ) (valid : i < w.length) (x : ℤ),
    label (time+i) x = true → label (time+i+1) (clip N (x + w[i])) = true

theorem follows_run (N : ℤ) (w : List ℤ) (label : ℕ → ℤ → Bool) (time : ℕ) (x : ℤ)
    (closed : closedAlong N w label time) (admitted : label time x = true) :
    label (time+w.length) (run N w x) = true := by
  induction w generalizing time x with
  | nil => simpa [run] using admitted
  | cons d w ih =>
    have first : label (time+1) (clip N (x+d)) = true := by
      have h := closed 0 (by simp) x (by simpa using admitted)
      change label (time+0+1) (clip N (x+d)) = true at h
      simpa using h
    have later : closedAlong N w label (time+1) := by
      intro i hi z hz
      have ht : time+1+i = time+(i+1) := by omega
      have h := closed (i+1) (by simpa using hi) z (ht ▸ hz)
      simp only [List.getElem_cons_succ] at h
      rw [ht]
      exact h
    simpa [run, Nat.add_comm w.length 1, Nat.add_assoc] using
      ih (time+1) (clip N (x+d)) later first

/-- Two translated paths give both forced labels at the same fixed probe.
The designated state is reached on one side of the count predicate and
reaches a forbidden terminal on the other side. -/
theorem count_probe_forced (N b : ℤ) (before after : List ℤ) (label : ℕ → ℤ → Bool)
    (wanted : ℤ → Bool) (returnSum : after.sum = -before.sum)
    (prefixFits : staysInside N (b-before.sum) before) (suffixFits : staysInside N b after)
    (prefixClosed : closedAlong N before label 0) (suffixClosed : closedAlong N after label before.length)
    (start : wanted before.sum = true → label 0 (b-before.sum) = true)
    (forbid : wanted before.sum = false → label (before.length+after.length) (b-before.sum) = false) :
    label before.length b = wanted before.sum := by
  cases h : wanted before.sum with
  | true =>
    have actual := follows_run N before label 0 (b-before.sum) prefixClosed (start h)
    rw [run_eq_translate N before _ prefixFits] at actual
    simpa using actual
  | false =>
    cases atProbe : label before.length b with
    | false => rfl
    | true =>
      have actual := follows_run N after label before.length b suffixClosed atProbe
      rw [run_eq_translate N after _ suffixFits, returnSum, ← sub_eq_add_neg] at actual
      have banned := forbid h
      rw [actual] at banned
      contradiction

end ExplicitShiftCore

#print axioms ExplicitShiftCore.equal_guard_quadratic
#print axioms ExplicitShiftCore.charge_majority
#print axioms ExplicitShiftCore.edge_charge
#print axioms ExplicitShiftCore.every_coefficient_costs
#print axioms ExplicitShiftCore.count_probe_forced
