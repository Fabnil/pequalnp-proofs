import Mathlib

open Finset

namespace StructuredBooleanMeasurements

def stat {R X : Type*} [AddCommMonoid R] [Fintype X]
    (f : X → R) (z : X → Bool) (b : Bool) : R :=
  ∑ x, if z x = b then f x else 0

lemma stat_complement {R X : Type*} [AddCommGroup R] [Fintype X]
    (f : X → R) (z : X → Bool) :
    stat f z false = (∑ x, f x) - stat f z true := by
  apply eq_sub_iff_add_eq.mpr
  rw [stat, stat, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases z x <;> simp

theorem stat_all_labels {R X : Type*} [AddCommGroup R] [Fintype X]
    (f : X → R) (z w : X → Bool) (h : stat f z true = stat f w true)
    (b : Bool) : stat f z b = stat f w b := by
  cases b
  · rw [stat_complement, stat_complement, h]
  · exact h

def pairStat {R X Y : Type*} [AddCommMonoid R] [Fintype X] [Fintype Y]
    (E : X → Y → R) (z : X → Bool) (w : Y → Bool) (b c : Bool) : R :=
  ∑ x, ∑ y, if z x = b ∧ w y = c then E x y else 0

theorem pairStat_factored {R X Y I J : Type*} [CommSemiring R] [Fintype X] [Fintype Y]
    [Fintype I] [Fintype J] (a : I → X → R) (h : I → J → R) (v : J → Y → R)
    (z : X → Bool) (w : Y → Bool) (b c : Bool) :
    pairStat (fun x y => ∑ i, ∑ j, a i x * h i j * v j y) z w b c =
      ∑ i, ∑ j, stat (a i) z b * h i j * stat (v j) w c := by
  classical
  unfold pairStat stat
  have hp (x : X) (y : Y) :
      (if z x = b ∧ w y = c then ∑ i, ∑ j, a i x * h i j * v j y else 0)
        = ∑ i, ∑ j, (if z x = b then a i x else 0) * h i j *
            (if w y = c then v j y else 0) := by
    by_cases hz : z x = b <;> by_cases hw : w y = c <;> simp [hz, hw]
  simp_rw [hp]
  calc
    _ = ∑ y, ∑ x, ∑ i, ∑ j,
        (if z x = b then a i x else 0) * h i j * (if w y = c then v j y else 0) :=
      sum_comm
    _ = ∑ y, ∑ i, ∑ j, ∑ x,
        (if z x = b then a i x else 0) * h i j * (if w y = c then v j y else 0) := by
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = ∑ i, ∑ j, ∑ y, ∑ x,
        (if z x = b then a i x else 0) * h i j * (if w y = c then v j y else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = _ := by simp_rw [← sum_mul, ← mul_sum]

theorem preservePairStats {R X Y I J : Type*} [CommRing R] [Fintype X] [Fintype Y]
    [Fintype I] [Fintype J] (a : I → X → R) (h : I → J → R) (v : J → Y → R)
    (z₀ z₁ : X → Bool) (w₀ w₁ : Y → Bool)
    (ha : ∀ i, stat (a i) z₀ true = stat (a i) z₁ true)
    (hv : ∀ j, stat (v j) w₀ true = stat (v j) w₁ true)
    (b c : Bool) :
    pairStat (fun x y => ∑ i, ∑ j, a i x * h i j * v j y) z₀ w₀ b c =
    pairStat (fun x y => ∑ i, ∑ j, a i x * h i j * v j y) z₁ w₁ b c := by
  simp_rw [pairStat_factored, fun i => stat_all_labels (a i) z₀ z₁ (ha i) b,
    fun j => stat_all_labels (v j) w₀ w₁ (hv j) c]

theorem zeroViolations {X Y : Type*} [Fintype X] [Fintype Y]
    (edge : X → Y → Bool) (z : X → Bool) (w : Y → Bool)
    (h : pairStat (fun x y => if edge x y then (1 : ℕ) else 0) z w true false = 0)
    (x : X) (y : Y) (he : edge x y = true) (hz : z x = true) : w y = true := by
  classical
  cases hw : w y
  · have h0 : (1 : ℕ) ≤
        ∑ y', if z x = true ∧ w y' = false then (if edge x y' then 1 else 0) else 0 := by
      simpa only [hz, hw, true_and, he, ite_true] using
        (single_le_sum (f := fun y' => if z x = true ∧ w y' = false
          then (if edge x y' then (1 : ℕ) else 0) else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ y))
    have h1 : (1 : ℕ) ≤ pairStat (fun x y => if edge x y then (1 : ℕ) else 0) z w true false :=
      h0.trans (single_le_sum (f := fun x' =>
        ∑ y', if z x' = true ∧ w y' = false
          then (if edge x' y' then (1 : ℕ) else 0) else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ x))
    omega
  · rfl

def run {S Q A : Type*} (pick : S → Q) (advance : S → A → S)
    (answer : Q → A) : ℕ → S → S
  | 0, s => s
  | j+1, s => advance (run pick advance answer j s)
      (answer (pick (run pick advance answer j s)))

theorem adaptive_run_eq {S Q A : Type*} (pick : S → Q) (advance : S → A → S)
    (answer answer' : Q → A) (s : S) (r : ℕ)
    (h : ∀ j < r, answer' (pick (run pick advance answer j s)) =
        answer (pick (run pick advance answer j s))) :
    run pick advance answer' r s = run pick advance answer r s := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hp := ih (fun j hj => h j (by omega))
    simp only [run, hp, h r (Nat.lt_succ_self r)]

def trace {X : Type*} (step : X → X) (x : X) : ℕ → X
  | 0 => x
  | t+1 => step (trace step x t)

theorem forcedProbe {X Y : Type*} (T : ℕ) (step : X → X)
    (accept : X → Bool) (init : Y → X)
    (rev fwd : ℕ → X → Bool) (probe : Y → Bool)
    (starts : ∀ x, accept x = true → rev T x = true)
    (forbidden : ∀ x, accept x = false → fwd T x = false)
    (revEdges : ∀ t < T, ∀ x, rev (t+1) (step x) = true → rev t x = true)
    (fwdEdges : ∀ t < T, ∀ x, fwd t x = true → fwd (t+1) (step x) = true)
    (inProbe : ∀ y, rev 0 (init y) = true → probe y = true)
    (outProbe : ∀ y, probe y = true → fwd 0 (init y) = true) (y : Y) :
    probe y = accept (trace step (init y) T) := by
  have hr : ∀ j ≤ T, rev j (trace step (init y) j) = true → rev 0 (init y) = true := by
    intro j
    induction j with
    | zero => simp [trace]
    | succ j ih =>
      intro hj h
      apply ih (by omega)
      exact revEdges j (by omega) _ (by simpa only [trace] using h)
  have hf : ∀ j ≤ T, fwd 0 (init y) = true → fwd j (trace step (init y) j) = true := by
    intro j
    induction j with
    | zero => simp [trace]
    | succ j ih =>
      intro hj h
      exact fwdEdges j (by omega) _ (ih (by omega) h)
  cases h : accept (trace step (init y) T)
  · cases hp : probe y
    · rfl
    · have hh := hf T le_rfl (outProbe y hp)
      rw [forbidden _ h] at hh
      contradiction
  · exact inProbe y (hr T le_rfl (starts _ h))

theorem completion_moves {X : Type*} (T t : ℕ) (ht : t < T)
    (step : X → X) (accept : X → Bool) (x : X) :
    accept ((step^[T-t]) x) = accept ((step^[T-(t+1)]) (step x)) := by
  have h : T - t = (T - (t+1)) + 1 := by omega
  rw [h, Function.iterate_succ_apply]

end StructuredBooleanMeasurements
