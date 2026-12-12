import Mathlib

namespace LogMomentParityLift

def bit (b : Bool) : ℕ := if b then 1 else 0

theorem edge_complement_of_sum_one {a b : Bool}
    (h : bit a + bit b = 1) : b = !a := by
  cases a <;> cases b <;> simp_all [bit]

def toggle {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

theorem toggle_cons_zero {n : ℕ} (x : Fin n → Bool) :
    toggle (Fin.cons false x) 0 = Fin.cons true x := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [toggle]
  · simp [toggle, Fin.succ_ne_zero]

theorem toggle_cons_succ {n : ℕ} (b : Bool) (x : Fin n → Bool) (i : Fin n) :
    toggle (Fin.cons b x) i.succ = Fin.cons b (toggle x i) := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [toggle, Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · by_cases h : k = i
    · subst k
      simp [toggle]
    · have hs : k.succ ≠ i.succ := fun e => h (Fin.succ_inj.mp e)
      simp [toggle, Function.update_of_ne hs, Function.update_of_ne h]

/-- A Boolean function alternating across each edge is fixed by its value at zero. -/
theorem determined_by_zero {n : ℕ} (f g : (Fin n → Bool) → Bool)
    (hf : ∀ x i, f (toggle x i) = !(f x))
    (hg : ∀ x i, g (toggle x i) = !(g x))
    (h0 : f (fun _ => false) = g (fun _ => false)) : f = g := by
  induction n with
  | zero =>
    ext x
    have hx : x = fun _ => false := by
      ext i
      exact Fin.elim0 i
    rw [hx, h0]
  | succ n ih =>
    let f₀ := fun x : Fin n → Bool => f (Fin.cons false x)
    let g₀ := fun x : Fin n → Bool => g (Fin.cons false x)
    have he : (Fin.cons false (fun _ : Fin n => false)) = fun _ => false := by
      ext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp
    have low : f₀ = g₀ := by
      apply ih
      · intro x i
        simpa [f₀, toggle_cons_succ] using hf (Fin.cons false x) i.succ
      · intro x i
        simpa [g₀, toggle_cons_succ] using hg (Fin.cons false x) i.succ
      · simpa only [f₀, g₀, he] using h0
    have high (x : Fin n → Bool) : f (Fin.cons true x) = g (Fin.cons true x) := by
      rw [← toggle_cons_zero, hf, hg]
      exact congrArg (fun h : (Fin n → Bool) → Bool => !(h x)) low
    ext x
    conv_lhs => rw [← Fin.cons_self_tail x]
    conv_rhs => rw [← Fin.cons_self_tail x]
    cases h : x 0
    · exact congrArg (fun h : (Fin n → Bool) → Bool => h (Fin.tail x)) low
    · exact high (Fin.tail x)

/-- Edge counts equal to one leave only the alternating extension. -/
theorem one_per_edge_determines {n : ℕ} (f g : (Fin n → Bool) → Bool)
    (hf : ∀ x i, bit (f x) + bit (f (toggle x i)) = 1)
    (hg : ∀ x i, bit (g x) + bit (g (toggle x i)) = 1)
    (h0 : f (fun _ => false) = g (fun _ => false)) : f = g :=
  determined_by_zero f g (fun x i => edge_complement_of_sum_one (hf x i))
    (fun x i => edge_complement_of_sum_one (hg x i)) h0

end LogMomentParityLift
