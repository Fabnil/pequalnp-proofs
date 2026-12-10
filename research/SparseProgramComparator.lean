import Mathlib

namespace SparseProgramComparator

def program (quarter u : Nat) : Nat :=
  if u < quarter then 2 * u
  else if u < 2 * quarter then u + quarter
  else 3 * quarter + (u - 2 * quarter) / 2

theorem program_monotone (quarter : Nat) : Monotone (program quarter) := by
  intro p q hpq
  unfold program
  (repeat' split) <;> omega

theorem program_lt (quarter u : Nat) (hu : u < 4 * quarter) :
    program quarter u < 4 * quarter := by
  unfold program
  (repeat' split) <;> omega

theorem program_shared_fiber {quarter p q : Nat} (hpq : p < q)
    (heq : program quarter p = program quarter q) :
    2 * quarter ≤ p ∧ q = p + 1 ∧ p % 2 = 0 := by
  unfold program at heq
  (repeat' split at heq) <;> omega

def direction (tap : Nat → Bool) (p : Nat) : Bool :=
  xor (decide (p % 2 = 1)) (tap p)

def work (quarter bound : Nat) (tap : Nat → Bool)
    (forward backward helper : Nat → Nat → Nat) (p x : Nat) : Nat :=
  if p < 2 * quarter then
    if direction tap p then forward p x else backward p x
  else if direction tap p then helper p x
  else if p % 2 = 0 then 0 else bound

theorem work_bounded (quarter bound : Nat) (tap : Nat → Bool)
    (forward backward helper : Nat → Nat → Nat)
    (hF : ∀ p x, forward p x ≤ bound)
    (hI : ∀ p x, backward p x ≤ bound)
    (hJ : ∀ p x, helper p x ≤ bound)
    (p x : Nat) : work quarter bound tap forward backward helper p x ≤ bound := by
  unfold work
  (repeat' split) <;> first | exact hF p x | exact hI p x | exact hJ p x | omega

theorem work_mono_in_suffix (quarter bound : Nat) (tap : Nat → Bool)
    (forward backward helper : Nat → Nat → Nat)
    (hF : ∀ p, Monotone (forward p))
    (hI : ∀ p, Monotone (backward p))
    (hJ : ∀ p, Monotone (helper p))
    (p : Nat) : Monotone (work quarter bound tap forward backward helper p) := by
  intro x y hxy
  unfold work
  by_cases hp : p < 2 * quarter <;> by_cases hd : direction tap p = true <;>
    simp [hp, hd, hF p hxy, hI p hxy, hJ p hxy]

theorem twin_fiber_suffix_order (quarter bound : Nat) (tap : Nat → Bool)
    (forward backward helper : Nat → Nat → Nat)
    (htap : ∀ p, p % 2 = 0 → tap p = tap (p + 1))
    (hJ : ∀ p x, helper p x ≤ bound)
    {p q : Nat} (hpq : p < q) (heq : program quarter p = program quarter q) (x y : Nat) :
    work quarter bound tap forward backward helper p x ≤
      work quarter bound tap forward backward helper q y := by
  obtain ⟨hp, rfl, hpeven⟩ := program_shared_fiber hpq heq
  have hodd : (p + 1) % 2 = 1 := by omega
  have ht := htap p hpeven
  have hp' : ¬ p < 2 * quarter := by omega
  have hq' : ¬ p + 1 < 2 * quarter := by omega
  unfold work direction
  cases hcase : tap p
  · simp [hp', hq', hpeven, hodd, ← ht, hcase]
  · simpa [hp', hq', hpeven, hodd, ← ht, hcase] using hJ p x

def update (quarter bound : Nat) (tap : Nat → Bool)
    (forward backward helper : Nat → Nat → Nat) (p x : Nat) : Nat :=
  program quarter p * (bound + 1) + work quarter bound tap forward backward helper p x

theorem update_order (quarter bound : Nat) (tap : Nat → Bool)
    (forward backward helper : Nat → Nat → Nat)
    (htap : ∀ p, p % 2 = 0 → tap p = tap (p + 1))
    (hF : ∀ p, Monotone (forward p))
    (hI : ∀ p, Monotone (backward p))
    (hJ : ∀ p, Monotone (helper p))
    (hbF : ∀ p x, forward p x ≤ bound)
    (hbI : ∀ p x, backward p x ≤ bound)
    (hbJ : ∀ p x, helper p x ≤ bound)
    {p q x y : Nat} (h : p < q ∨ p = q ∧ x ≤ y) :
    update quarter bound tap forward backward helper p x ≤
      update quarter bound tap forward backward helper q y := by
  unfold update
  rcases h with hpq | ⟨rfl, hxy⟩
  · have hprog := program_monotone quarter hpq.le
    rcases lt_or_eq_of_le hprog with hlt | heq
    · have hfirst := work_bounded quarter bound tap forward backward helper hbF hbI hbJ p x
      have hcross : (program quarter p + 1) * (bound + 1) ≤
          program quarter q * (bound + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hcross
      omega
    · have hw := twin_fiber_suffix_order quarter bound tap forward backward helper
          htap hbJ hpq heq x y
      rw [heq]
      exact Nat.add_le_add_left hw _
  · exact Nat.add_le_add_left (work_mono_in_suffix quarter bound tap forward backward helper
        hF hI hJ p hxy) _

theorem sparse_scan (quarter init m : Nat) (h : 2 ^ m * init < quarter) :
    ∀ i ≤ m, (program quarter)^[i] init = 2 ^ i * init := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
      intro hi
      have hipow : 2 ^ i ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      have hactive : 2 ^ i * init < quarter := (Nat.mul_le_mul_right _ hipow).trans_lt h
      rw [Function.iterate_succ_apply', ih (by omega)]
      have heq : program quarter (2 ^ i * init) = 2 * (2 ^ i * init) :=
        ite_eq_left hactive
      rw [heq, pow_succ]
      ac_rfl

#print axioms program_monotone
#print axioms program_lt
#print axioms program_shared_fiber
#print axioms twin_fiber_suffix_order
#print axioms update_order
#print axioms sparse_scan

end SparseProgramComparator
