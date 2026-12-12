import Mathlib

namespace BinaryMonotoneClock

variable {m : ℕ}

def label (f : Fin m → Bool) (t : ℕ) (q : Bool) : Bool :=
  if q then
    if h : t % 2 = 1 ∧ t / 2 < m then f ⟨t / 2, h.2⟩ else false
  else true

@[simp] theorem even_label (f : Fin m → Bool) (i : ℕ) (q : Bool) :
    label f (2 * i) q = !q := by
  have h : (2 * i) % 2 = 0 := by omega
  cases q <;> simp [label, h]

@[simp] theorem odd_label (f : Fin m → Bool) (i : Fin m) (q : Bool) :
    label f (2 * i.val + 1) q = (!q || f i) := by
  have div : (2 * i.val + 1) / 2 = i.val := by omega
  have mod : (2 * i.val + 1) % 2 = 1 := by omega
  have valid : (2 * i.val + 1) % 2 = 1 ∧ (2 * i.val + 1) / 2 < m :=
    ⟨mod, by rw [div]; exact i.isLt⟩
  cases q
  · rfl
  · unfold label
    simp only [ite_true, dite_eq_left valid, Bool.not_true, Bool.false_or]
    exact congrArg f (Fin.ext div)

theorem label_edges (A B f : Fin m → Bool)
    (positive : ∀ x, A x = true → f x = true)
    (negative : ∀ x, B x = true → f x = false) :
    (∀ (x : Fin m) (q : Bool), label f (2 * x.val) q ≤ label f (2 * x.val + 1) (A x)) ∧
    (∀ (x : Fin m) (q : Bool),
      label f (2 * x.val + 1) q ≤ label f (2 * x.val + 2) (B x && q)) := by
  constructor
  · intro x q
    rw [even_label, odd_label]
    cases h : A x
    · simp
    · simp [positive x h]
  · intro x q
    have same : 2 * x.val + 2 = 2 * (x.val + 1) := by omega
    rw [odd_label, same, even_label]
    cases h : B x
    · simp
    · simp [negative x h]

theorem ordinary_clock_label (A B : Fin m → Bool)
    (disjoint : ∀ x, A x = true → B x = false) :
    label A 0 false = true ∧ label A (2 * m) true = false ∧
    (∀ (x : Fin m) (q : Bool), label A (2 * x.val) q ≤ label A (2 * x.val + 1) (A x)) ∧
    (∀ (x : Fin m) (q : Bool),
      label A (2 * x.val + 1) q ≤ label A (2 * x.val + 2) (B x && q)) := by
  have negative (x : Fin m) (hb : B x = true) : A x = false := by
    cases ha : A x
    · rfl
    · have clash := disjoint x ha
      simp [hb] at clash
  exact ⟨rfl, by simp, label_edges A B A (fun _ h => h) negative⟩

/-- The even terminal layer is the greatest data address. The terminal comparison
    is the only even-layer monotonicity needed for the two-state equivalence. -/
theorem monotoneBinaryClockEquiv (m : ℕ) (A B : Fin m → Bool)
    (R : Fin m → Fin m → Prop) (disjoint : ∀ x, A x = true → B x = false) :
    (∃ C : ℕ → Bool → Bool,
      C 0 false = true ∧ C (2 * m) true = false ∧
      (∀ i : Fin (m + 1), C (2 * i.val) true ≤ C (2 * m) true) ∧
      (∀ (x : Fin m) (q : Bool), C (2 * x.val) q ≤ C (2 * x.val + 1) (A x)) ∧
      (∀ (x : Fin m) (q : Bool), C (2 * x.val + 1) q ≤ C (2 * x.val + 2) (B x && q)) ∧
      (∀ x y, R x y → ∀ q, C (2 * x.val + 1) q ≤ C (2 * y.val + 1) q)) ↔
    (∃ f : Fin m → Bool, (∀ x y, R x y → f x ≤ f y) ∧
      (∀ x, A x = true → f x = true) ∧ (∀ x, B x = true → f x = false)) := by
  constructor
  · rintro ⟨C, init, finish, evenToTop, firstEdge, secondEdge, oddMono⟩
    have evenReject (i : Fin (m + 1)) : C (2 * i.val) true = false := by
      have le := evenToTop i
      rw [finish] at le
      exact le_antisymm le (Bool.false_le _)
    have evenAccept (i : ℕ) (within : i ≤ m) : C (2 * i) false = true := by
      induction i with
      | zero => simpa using init
      | succ i ih =>
        let x : Fin m := ⟨i, by omega⟩
        have reset : (B x && A x) = false := by
          cases ha : A x
          · simp
          · simp [disjoint x ha]
        have afterFirst := firstEdge x false
        have afterBoth := afterFirst.trans (secondEdge x (A x))
        rw [reset] at afterBoth
        change C (2 * i) false ≤ C (2 * i + 2) false at afterBoth
        rw [ih (by omega)] at afterBoth
        simpa [Nat.mul_succ] using le_antisymm (Bool.le_true _) afterBoth
    refine ⟨fun x => C (2 * x.val + 1) true, fun x y xy => oddMono x y xy true, ?_, ?_⟩
    · intro x yes
      have move := firstEdge x false
      rw [evenAccept x.val x.isLt.le, yes] at move
      exact le_antisymm (Bool.le_true _) move
    · intro x no
      have move := secondEdge x true
      rw [no, Bool.true_and] at move
      have even := evenReject x.succ
      change C (2 * (x.val + 1)) true = false at even
      rw [Nat.mul_succ] at even
      rw [even] at move
      exact le_antisymm move (Bool.false_le _)
  · rintro ⟨f, mono, positive, negative⟩
    obtain ⟨firstEdge, secondEdge⟩ := label_edges A B f positive negative
    refine ⟨label f, rfl, by simp, ?_, firstEdge, secondEdge, ?_⟩
    · intro i
      simp
    · intro x y xy q
      cases q
      · simp
      · simpa using mono x y xy

/-- The first negative probe can be accepted in an ordinary coherent cut. -/
theorem ordinary_negative_can_accept :
    let B : Fin 2 → Bool := fun x => decide (x = 0)
    let C : ℕ → Bool → Bool := fun t q => !q || decide (t = 1 ∨ t = 2)
    C 0 false = true ∧ C 4 true = false ∧ C 1 true = true ∧
    (∀ (x : Fin 2) (q : Bool), C (2 * x.val) q ≤ C (2 * x.val + 1) false) ∧
    (∀ (x : Fin 2) (q : Bool), C (2 * x.val + 1) q ≤ C (2 * x.val + 2) (B x && q)) := by
  decide

end BinaryMonotoneClock
