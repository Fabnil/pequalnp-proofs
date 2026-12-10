import Mathlib

namespace ComparatorPhaseObstruction

abbrev Row := Fin 8 → Bool

def IsOrdered (r : Row) : Prop :=
  ∀ i j : Fin 8, i ≤ j → r i = true → r j = true

def leadingCubic (r : Row) : Bool :=
  xor (xor (xor (r 0) (r 1)) (xor (r 2) (r 3)))
    (xor (xor (r 4) (r 5)) (xor (r 6) (r 7)))

def headPayloadQuadratic (r : Row) : Bool :=
  xor (xor (r 0) (r 1)) (xor (r 4) (r 5))

def threshold (a : Nat) : Row := fun i => decide (a ≤ i.val)

private theorem bool_true_of_not_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

theorem even_threshold_forces_no_payload_term (r : Row) (horder : IsOrdered r)
    (hparity : leadingCubic r = false) : headPayloadQuadratic r = false := by
  classical
  by_cases hnonempty : ∃ i, r i = true
  · let candidates := (Finset.univ : Finset (Fin 8)).filter fun i => r i = true
    have hne : candidates.Nonempty := by
      obtain ⟨i, hi⟩ := hnonempty
      exact ⟨i, by simp [candidates, hi]⟩
    let first := candidates.min' hne
    have hmem : first ∈ candidates := Finset.min'_mem candidates hne
    have hfirst : r first = true := by simpa [candidates] using hmem
    have hrepr : r = threshold first.val := by
      funext i
      by_cases hi : first ≤ i
      · have hout := horder first i hi hfirst
        simpa [threshold, show first.val ≤ i.val from hi] using hout
      · have hout : r i = false := by
          by_contra hf
          have hm : i ∈ candidates := by simpa [candidates] using bool_true_of_not_false hf
          exact hi (Finset.min'_le _ _ hm)
        have hval : ¬ first.val ≤ i.val := hi
        simpa [threshold, hval] using hout
    rw [hrepr] at hparity ⊢
    have hcheck : ∀ i : Fin 8, leadingCubic (threshold i.val) = false →
        headPayloadQuadratic (threshold i.val) = false := by decide
    exact hcheck first hparity
  · have hnone (i : Fin 8) : r i = false := by
      by_contra hf
      exact hnonempty ⟨i, bool_true_of_not_false hf⟩
    simp [headPayloadQuadratic, hnone]

def embedBit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem constant_on_nonzero_side {Z : Type*} [AddCommGroup Z] (gamma d : Z → ZMod 2)
    (hgamma : ∀ x y z, gamma (x + y + z) = gamma x + gamma y + gamma z)
    (hd : ∀ x y z, d (x + y + z) = d x + d y + d z)
    (hzero : ∀ x, gamma x = 0 → d x = 0)
    {q x y : Z} (hq : gamma q = 0) (hx : gamma x = 1) (hy : gamma y = 1) :
    d x = d y := by
  have hg : gamma (q + x + y) = 0 := by rw [hgamma, hq, hx, hy]; decide
  have hd0 := hzero _ hg
  rw [hd, hzero q hq, zero_add] at hd0
  have htwo : (2 : ZMod 2) = 0 := by decide
  linear_combination hd0 - d y * htwo

theorem ordered_configuration_obstruction {Z : Type*} [AddCommGroup Z]
    (r₀ r₁ : Z → Row) (gamma d : Z → ZMod 2)
    (hord₀ : ∀ x, IsOrdered (r₀ x)) (hord₁ : ∀ x, IsOrdered (r₁ x))
    (hc₀ : ∀ x, gamma x = embedBit (leadingCubic (r₀ x)))
    (hc₁ : ∀ x, gamma x = embedBit (leadingCubic (r₁ x)))
    (hcoef : ∀ x, d x =
      embedBit (headPayloadQuadratic (r₀ x)) + embedBit (headPayloadQuadratic (r₁ x)))
    (hgamma : ∀ x y z, gamma (x + y + z) = gamma x + gamma y + gamma z)
    (hd : ∀ x y z, d (x + y + z) = d x + d y + d z)
    {q x y : Z} (hq : gamma q = 0) (hx : gamma x = 1) (hy : gamma y = 1) :
    d x = d y := by
  have hzero : ∀ x, gamma x = 0 → d x = 0 := by
    intro a ha
    have hpar₀ : leadingCubic (r₀ a) = false := by
      have h := hc₀ a
      rw [ha] at h
      cases e : leadingCubic (r₀ a) with
      | false => rfl
      | true => simp [e, embedBit] at h
    have hpar₁ : leadingCubic (r₁ a) = false := by
      have h := hc₁ a
      rw [ha] at h
      cases e : leadingCubic (r₁ a) with
      | false => rfl
      | true => simp [e, embedBit] at h
    rw [hcoef, even_threshold_forces_no_payload_term _ (hord₀ _) hpar₀,
      even_threshold_forces_no_payload_term _ (hord₁ _) hpar₁]
    simp [embedBit]
  exact constant_on_nonzero_side gamma d hgamma hd hzero hq hx hy

theorem standard_signature :
    leadingCubic (threshold 3) = true ∧ leadingCubic (threshold 5) = true ∧
    leadingCubic (threshold 2) = false ∧ leadingCubic (threshold 6) = false ∧
    xor (headPayloadQuadratic (threshold 3)) (headPayloadQuadratic (threshold 5)) = true := by
  decide

def forwardTop (b : Bool) (i : Fin 8) : Bool :=
  let g := decide (4 ≤ i.val)
  let h := decide (2 ≤ i.val % 4)
  let p := decide (i.val % 2 = 1)
  xor g ((xor g h && !(xor g b)) && xor g p)

def backwardTop (b : Bool) (i : Fin 8) : Bool :=
  let g := decide (4 ≤ i.val)
  let h := decide (2 ≤ i.val % 4)
  xor g (xor g h && xor g b)

theorem comparator_top_rows (i : Fin 8) :
    forwardTop false i = threshold 3 i ∧ forwardTop true i = threshold 5 i ∧
    backwardTop false i = threshold 6 i ∧ backwardTop true i = threshold 2 i := by
  have hcheck : ∀ j : Fin 8,
      forwardTop false j = threshold 3 j ∧ forwardTop true j = threshold 5 j ∧
      backwardTop false j = threshold 6 j ∧ backwardTop true j = threshold 2 j := by
    decide
  exact hcheck i

theorem no_quartic_comparator_configuration {Z : Type*} [AddCommGroup Z]
    (r₀ r₁ : Z → Row) (gamma d : Z → ZMod 2)
    (hord₀ : ∀ x, IsOrdered (r₀ x)) (hord₁ : ∀ x, IsOrdered (r₁ x))
    (hc₀ : ∀ x, gamma x = embedBit (leadingCubic (r₀ x)))
    (hc₁ : ∀ x, gamma x = embedBit (leadingCubic (r₁ x)))
    (hcoef : ∀ x, d x =
      embedBit (headPayloadQuadratic (r₀ x)) + embedBit (headPayloadQuadratic (r₁ x)))
    (hgamma : ∀ x y z, gamma (x + y + z) = gamma x + gamma y + gamma z)
    (hd : ∀ x y z, d (x + y + z) = d x + d y + d z)
    {q x y : Z} (hq : r₀ q = backwardTop false)
    (hx₀ : r₀ x = forwardTop false) (hx₁ : r₁ x = forwardTop true)
    (hy₀ : r₀ y = forwardTop false) (hy₁ : r₁ y = forwardTop false) : False := by
  have hfor₀ : forwardTop false = threshold 3 :=
    funext (fun i => (comparator_top_rows i).1)
  have hfor₁ : forwardTop true = threshold 5 :=
    funext (fun i => (comparator_top_rows i).2.1)
  have hback : backwardTop false = threshold 6 :=
    funext (fun i => (comparator_top_rows i).2.2.1)
  have hγq : gamma q = 0 := by
    rw [hc₀, hq, hback]
    decide
  have hγx : gamma x = 1 := by
    rw [hc₀, hx₀, hfor₀]
    decide
  have hγy : gamma y = 1 := by
    rw [hc₀, hy₀, hfor₀]
    decide
  have hbad := ordered_configuration_obstruction r₀ r₁ gamma d hord₀ hord₁ hc₀ hc₁
    hcoef hgamma hd hγq hγx hγy
  rw [hcoef, hcoef, hx₀, hx₁, hy₀, hy₁, hfor₀, hfor₁] at hbad
  exact (by decide : ¬ (embedBit (headPayloadQuadratic (threshold 3)) +
    embedBit (headPayloadQuadratic (threshold 5)) =
    embedBit (headPayloadQuadratic (threshold 3)) +
    embedBit (headPayloadQuadratic (threshold 3)))) hbad

theorem differing_top_rows_in_open_window (f g : Nat → Nat) (hf : Monotone f) (hg : Monotone g)
    (hfval : ∀ x, f x ≤ 1) (hgval : ∀ x, g x ≤ 1)
    {a b x : Nat} (hfa : f a = 0) (hga : g a = 0) (hfb : f b = 1) (hgb : g b = 1)
    (hdiff : f x ≠ g x) : a < x ∧ x < b := by
  constructor
  · by_contra h
    have hle : x ≤ a := by omega
    exact hdiff (by have h₀ := hf hle; have h₁ := hg hle; omega)
  · by_contra h
    have hle : b ≤ x := by omega
    exact hdiff (by
      have h₀ := hf hle
      have h₁ := hg hle
      have h₂ := hfval x
      have h₃ := hgval x
      omega)

def forwardZero (h d x : Nat) : Nat :=
  if x < 2 * h then x
  else if x < 3 * h then 2 * h + 2 * (x - 2 * h) + d
  else if x < 4 * h then 4 * h + 2 * (x - 3 * h) + d
  else if x < 6 * h then 6 * h + (x - 4 * h) / 2
  else 7 * h + (x - 6 * h) / 2

def forwardOne (h d x : Nat) : Nat :=
  if x < 2 * h then x / 2
  else if x < 4 * h then h + (x - 2 * h) / 2
  else if x < 5 * h then 2 * h + 2 * (x - 4 * h) + d
  else if x < 6 * h then 4 * h + 2 * (x - 5 * h) + d
  else x

theorem inverse_zero_window (h d : Nat) (hh : 2 ≤ h) (hd : d ≤ 1) :
    forwardZero h d (4 * h - 2 + d) = 6 * h - 4 + 3 * d ∧
    forwardZero h d (4 * h + d) = 6 * h := by
  constructor <;> unfold forwardZero <;> (repeat' split) <;> omega

theorem inverse_one_window (h d : Nat) (hh : 2 ≤ h) (hd : d ≤ 1) :
    forwardOne h d (4 * h - 2 + d) = 2 * h - 1 ∧
    forwardOne h d (4 * h + d) = 2 * h + 3 * d := by
  constructor <;> unfold forwardOne <;> (repeat' split) <;> omega

#print axioms even_threshold_forces_no_payload_term
#print axioms ordered_configuration_obstruction
#print axioms standard_signature
#print axioms comparator_top_rows
#print axioms no_quartic_comparator_configuration
#print axioms differing_top_rows_in_open_window
#print axioms inverse_zero_window
#print axioms inverse_one_window

end ComparatorPhaseObstruction
