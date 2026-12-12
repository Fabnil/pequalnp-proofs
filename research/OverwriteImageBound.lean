import Mathlib

namespace PEqualNP.Research.OverwriteImageBound

abbrev QueueState (n : ℕ) := Bool × (Fin n → Bool)

def uniform {n : ℕ} (control bit : Bool) : QueueState n := (control, fun _ => bit)

structure Clock (n : ℕ) where
  positive : 0 < n
  sign : ℕ → Bool
  appendBit : ℕ → QueueState n → Bool

namespace Clock

variable {n : ℕ} (clock : Clock n)

def Active (t : ℕ) (x : QueueState n) : Prop :=
  x.2 ⟨0, clock.positive⟩ = clock.sign t

instance (t : ℕ) (x : QueueState n) : Decidable (clock.Active t x) :=
  inferInstanceAs (Decidable (_ = _ : Prop))

def step (t : ℕ) (x : QueueState n) : QueueState n :=
  if clock.Active t x then
    (x.1, fun i => if h : i.val + 1 < n then x.2 ⟨i.val + 1, h⟩ else clock.appendBit t x)
  else uniform (!clock.sign t) x.1

def run (s : ℕ) (x : QueueState n) : ℕ → QueueState n
  | 0 => x
  | k + 1 => clock.step (s + k) (run s x k)

theorem run_add (s a b : ℕ) (x : QueueState n) :
    clock.run s x (a + b) = clock.run (s + a) (clock.run s x a) b := by
  induction b with
  | zero => simp [run]
  | succ b ih =>
    change clock.step (s + (a + b)) (clock.run s x (a + b)) =
      clock.step (s + a + b) (clock.run (s + a) (clock.run s x a) b)
    rw [ih, Nat.add_assoc]

theorem run_from (s L a : ℕ) (x : QueueState n) (ha : a ≤ L) :
    clock.run s x L = clock.run (s + a) (clock.run s x a) (L - a) := by
  rw [← clock.run_add, Nat.add_sub_of_le ha]

private theorem active_shift (s k : ℕ) (x : QueueState n) (i : Fin n)
    (bound : i.val + k < n)
    (active : ∀ j < k, clock.Active (s + j) (clock.run s x j)) :
    (clock.run s x k).2 i = x.2 ⟨i.val + k, bound⟩ := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have nextBound : i.val + 1 < n := by omega
    rw [run, step, ite_eq_left (active k (by omega))]
    simp only [dite_eq_left nextBound]
    exact (ih ⟨i.val + 1, nextBound⟩ (by simp only; omega)
      (fun j hj => active j (by omega))).trans
      (congrArg x.2 (Fin.ext (by simp only; omega)))

theorem active_queue (s : ℕ) (x : QueueState n)
    (active : ∀ k < n, clock.Active (s + k) (clock.run s x k)) :
    ∀ i : Fin n, x.2 i = clock.sign (s + i.val) := by
  intro i
  have head := clock.active_shift s i.val x ⟨0, clock.positive⟩
    (by simpa only [Nat.zero_add] using i.isLt) (fun j hj => active j (hj.trans i.isLt))
  have index : (⟨0 + i.val, by simpa only [Nat.zero_add] using i.isLt⟩ : Fin n) = i :=
    Fin.ext (Nat.zero_add i.val)
  exact (congrArg x.2 index.symm).trans (head.symm.trans (active i.val i.isLt))

private theorem active_control (s k : ℕ) (x : QueueState n)
    (active : ∀ j < k, clock.Active (s + j) (clock.run s x j)) :
    (clock.run s x k).1 = x.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, step, ite_eq_left (active k (by omega))]
    exact ih (fun j hj => active j (by omega))

theorem uniform_prefix (s k : ℕ) (c e : Bool) (i : Fin n)
    (bound : i.val + k < n) (signs : ∀ j < k, clock.sign (s + j) = e) :
    (clock.run s (uniform c e) k).1 = c ∧ (clock.run s (uniform c e) k).2 i = e := by
  induction k generalizing i with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have head := (ih ⟨0, clock.positive⟩ (by simp only; omega)
      (fun j hj => signs j (by omega))).2
    have active : clock.Active (s + k) (clock.run s (uniform c e) k) :=
      head.trans (signs k (by omega)).symm
    have bound' : i.val + 1 < n := by omega
    rw [run, step, ite_eq_left active]
    simp only [dite_eq_left bound']
    exact ih ⟨i.val + 1, bound'⟩ (by simp only; omega) (fun j hj => signs j (by omega))

theorem locked (s k : ℕ) (e : Bool) (signs : ∀ j < k, clock.sign (s + j) = e) :
    clock.run s (uniform (!e) (!e)) k = uniform (!e) (!e) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have before := ih (fun j hj => signs j (by omega))
    have inactive : ¬ clock.Active (s + k) (uniform (!e) (!e)) := by
      simp [Active, uniform, signs k (by omega)]
    rw [run, before, step, ite_eq_right inactive, signs k (by omega)]
    rfl

private theorem fixed_opposite_control (s k : ℕ) (e : Bool) (x : QueueState n)
    (hc : x.1 = !e) (signs : ∀ j < k, clock.sign (s + j) = e) :
    (clock.run s x k).1 = !e := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [run, step]
    split
    · exact ih (fun j hj => signs j (by omega))
    · simp [uniform, signs k (by omega)]

/-- With opposite control, any failure locks the trajectory. Otherwise the
last full queue of active shifts determines the state at its beginning. -/
theorem opposite_end (s L : ℕ) (e : Bool) (x : QueueState n)
    (enough : n ≤ L) (hc : x.1 = !e) (signs : ∀ j < L, clock.sign (s + j) = e) :
    clock.run s x L = uniform (!e) (!e) ∨
      clock.run s x L = clock.run (s + (L - n)) (uniform (!e) e) n := by
  by_cases bad : ∃ j < L, ¬ clock.Active (s + j) (clock.run s x j)
  · obtain ⟨j, hj, inactive⟩ := bad
    have control := clock.fixed_opposite_control s j e x hc (fun k hk => signs k (hk.trans hj))
    have reset : clock.run s x (j + 1) = uniform (!e) (!e) := by
      rw [run, step, ite_eq_right inactive, signs j hj, control]
    left
    rw [clock.run_from s L (j + 1) x (by omega), reset]
    exact clock.locked _ _ e (fun k hk => by
      rw [Nat.add_assoc]
      exact signs _ (by omega))
  · have active (j : ℕ) (hj : j < L) : clock.Active (s + j) (clock.run s x j) := by
      by_contra no
      exact bad ⟨j, hj, no⟩
    let a := L - n
    let y := clock.run s x a
    have later (j : ℕ) (hj : j < n) : clock.Active (s + a + j) (clock.run (s + a) y j) := by
      rw [← clock.run_add s a j x, Nat.add_assoc]
      exact active _ (by dsimp [a]; omega)
    have atA : y = uniform (!e) e := by
      apply Prod.ext
      · exact clock.fixed_opposite_control s a e x hc (fun j hj => signs j (by dsimp [a] at hj; omega))
      · funext i
        change y.2 i = e
        rw [clock.active_queue (s + a) y later, Nat.add_assoc]
        exact signs _ (by dsimp [a]; have := i.isLt; omega)
    have exactLength : a + n = L := by dsimp [a]; omega
    right
    calc
      clock.run s x L = clock.run (s + a) y n := by rw [← clock.run_add, exactLength]
      _ = clock.run (s + a) (uniform (!e) e) n := by rw [atA]

/-- Injections with opposite control at different early layers end in the
same two-element set when a final full queue of constant-sign slots remains. -/
theorem early_injection (s L a : ℕ) (e : Bool) (x : QueueState n)
    (early : a + n ≤ L) (hc : x.1 = !e)
    (signs : ∀ j < L - a, clock.sign (s + a + j) = e) :
    clock.run (s + a) x (L - a) = uniform (!e) (!e) ∨
      clock.run (s + a) x (L - a) = clock.run (s + (L - n)) (uniform (!e) e) n := by
  have offset : s + a + (L - a - n) = s + (L - n) := by omega
  simpa only [offset] using
    clock.opposite_end (s + a) (L - a) e x (by omega) hc signs

private theorem eq_of_ne_complement {a b : Bool} (different : a ≠ !b) : a = b := by
  cases a <;> cases b <;> simp_all

/-- A run at least as long as the queue, together with its first opposite
letter, maps the whole state space into four states. -/
theorem long_run_then_flip (s L : ℕ) (e : Bool)
    (enough : n ≤ L) (sameSign : ∀ j < L, clock.sign (s + j) = e)
    (flip : clock.sign (s + L) = !e) :
    ∃ lock late early uniformStart : QueueState n, ∀ x : QueueState n,
      clock.run s x (L + 1) = lock ∨ clock.run s x (L + 1) = late ∨
        clock.run s x (L + 1) = early ∨ clock.run s x (L + 1) = uniformStart := by
  let lock := clock.step (s + L) (uniform (!e) (!e))
  let late : QueueState n := uniform e (!e)
  let early := clock.step (s + L) (clock.run (s + (L - n)) (uniform (!e) e) n)
  let uniformStart := clock.run s (uniform e e) (L + 1)
  refine ⟨lock, late, early, uniformStart, ?_⟩
  intro x
  have reduce (a : ℕ) (inside : a + n ≤ L) (control : (clock.run s x a).1 = !e) :
      clock.run s x (L + 1) = lock ∨ clock.run s x (L + 1) = early := by
    have outcome := clock.early_injection s L a e (clock.run s x a) inside control
      (fun j hj => by rw [Nat.add_assoc]; exact sameSign _ (by omega))
    rw [← clock.run_from s L a x (by omega)] at outcome
    rcases outcome with atLock | atEarly
    · exact Or.inl (congrArg (clock.step (s + L)) atLock)
    · exact Or.inr (congrArg (clock.step (s + L)) atEarly)
  by_cases opposite : x.1 = !e
  · rcases reduce 0 (by omega) opposite with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  have matching : x.1 = e := eq_of_ne_complement opposite
  classical
  let bad := fun j => j < L ∧ ¬ clock.Active (s + j) (clock.run s x j)
  by_cases fails : ∃ j, bad j
  · let j := Nat.find fails
    have atJ := Nat.find_spec fails
    change j < L ∧ ¬ clock.Active (s + j) (clock.run s x j) at atJ
    have prior (k : ℕ) (before : k < j) : clock.Active (s + k) (clock.run s x k) := by
      by_contra inactive
      have hbad : bad k := ⟨before.trans atJ.1, inactive⟩
      have le : j ≤ k := Nat.find_min' fails hbad
      omega
    have reset : clock.run s x (j + 1) = uniform (!e) e := by
      rw [run, step, ite_eq_right atJ.2, sameSign j atJ.1, clock.active_control s j x prior, matching]
    by_cases earlyEnough : j + 1 + n ≤ L
    · rcases reduce (j + 1) earlyEnough (congrArg Prod.fst reset) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · right
      left
      rw [run, clock.run_from s L (j + 1) x (by omega), reset]
      have initial := clock.uniform_prefix (s + (j + 1)) (L - (j + 1)) (!e) e
        ⟨0, clock.positive⟩ (by simp only; omega)
        (fun k hk => by rw [Nat.add_assoc]; exact sameSign _ (by omega))
      have inactive : ¬ clock.Active (s + L)
          (clock.run (s + (j + 1)) (uniform (!e) e) (L - (j + 1))) := by
        rw [Active, initial.2, flip]
        cases e <;> decide
      simp only [step, ite_eq_right inactive, flip, Bool.not_not, initial.1, late]
  · have all (j : ℕ) (hj : j < n) : clock.Active (s + j) (clock.run s x j) := by
      by_contra inactive
      exact fails ⟨j, by dsimp [bad]; exact ⟨hj.trans_le enough, inactive⟩⟩
    have initial : x = uniform e e := by
      apply Prod.ext matching
      funext i
      exact (clock.active_queue s x all i).trans (sameSign i.val (i.isLt.trans_le enough))
    exact Or.inr (Or.inr (Or.inr (congrArg (fun y => clock.run s y (L + 1)) initial)))

end Clock

end PEqualNP.Research.OverwriteImageBound

#print axioms PEqualNP.Research.OverwriteImageBound.Clock.active_queue
#print axioms PEqualNP.Research.OverwriteImageBound.Clock.uniform_prefix
#print axioms PEqualNP.Research.OverwriteImageBound.Clock.early_injection
#print axioms PEqualNP.Research.OverwriteImageBound.Clock.long_run_then_flip
