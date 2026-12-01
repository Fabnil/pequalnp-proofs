import IntervalSeparator

namespace PEqualNP.ResolutionCover.SliceComparator.IntervalSeparator

open PEqualNP.Outside.L_lib_823 (Cb)

variable {ι J : Type} {s : ℕ}

def signed (positive : Bool) (value : Bool) : Bool := if positive then value else !value

def signedLe (sign : J → Bool) (x y : Word J) : Prop :=
  ∀ j, signed (sign j) (x j) ≤ signed (sign j) (y j)

/-- Assign each coordinate to the side that has only one available literal
sign. The positive support can increase on its coordinates. The negative
support can decrease on the remaining coordinates. -/
def OneSided (sign left : J → Bool) (P Q : Word J → Prop) : Prop :=
  (∀ x y, P x → signedLe sign x y → (∀ j, left j = false → x j = y j) → P y) ∧
  (∀ x y, Q y → signedLe sign x y → (∀ j, left j = true → x j = y j) → Q x)

private theorem no_order_on_support [DecidableEq J] (sign left : J → Bool)
    {P Q : Word J → Prop} {D : Word J → Bool} (sides : OneSided sign left P Q)
    (valid : Separates P Q D) (S : Finset J)
    (depends : ∀ x y, (∀ j ∈ S, x j = y j) → D x = D y)
    {x y : Word J} (pos : P x) (neg : Q y) :
    ¬ (∀ j ∈ S, signed (sign j) (x j) ≤ signed (sign j) (y j)) := by
  intro order
  let x' (j : J) := if j ∈ S ∧ left j = true then y j else x j
  let y' (j : J) := if j ∈ S ∧ left j = false then x j else y j
  have pos' : P x' := by
    apply sides.1 x x' pos
    · intro j
      by_cases h : j ∈ S ∧ left j = true
      · simpa [x', h] using order j h.1
      · simp [x', h]
    · intro j side
      simp [x', side]
  have neg' : Q y' := by
    apply sides.2 y' y neg
    · intro j
      by_cases h : j ∈ S ∧ left j = false
      · simpa [y', h] using order j h.1
      · simp [y', h]
    · intro j side
      simp [y', side]
  have agreed : ∀ j ∈ S, x' j = y' j := by
    intro j member
    cases side : left j <;> simp [x', y', member, side]
  exact Bool.noConfusion ((valid.1 x' pos').symm.trans
    ((depends x' y' agreed).trans (valid.2 y' neg')))

def wireCopy (port : J → ι ⊕ Bool) (phase : J → Bool) (x : Word ι) (j : J) : Bool :=
  (port j).elim (fun i => signed (phase j) (x i)) id

private theorem signed_copy (sign phase b : Bool) :
    signed sign (signed phase b) = signed (decide (sign = phase)) b := by
  cases sign <;> cases phase <;> cases b <;> rfl

private theorem ordered_wireCopy_of_no_sign [DecidableEq ι] {i : ι} {x y : Word ι}
    (step : BitStep i x y) (port : J → ι ⊕ Bool) (phase sign : J → Bool)
    (rising : Bool) (j : J)
    (missing : ¬ (port j = .inl i ∧ decide (sign j = phase j) = rising)) :
    if rising then signed (sign j) (wireCopy port phase y j) ≤ signed (sign j) (wireCopy port phase x j)
    else signed (sign j) (wireCopy port phase x j) ≤ signed (sign j) (wireCopy port phase y j) := by
  cases hp : port j with
  | inr value => cases rising <;> simp [wireCopy, hp]
  | inl k =>
    simp only [wireCopy, hp, Sum.elim_inl, signed_copy]
    by_cases same : k = i
    · subst k
      have other : decide (sign j = phase j) ≠ rising := fun eq => missing ⟨hp, eq⟩
      rw [step.before, step.after]
      cases ht : decide (sign j = phase j) <;> cases rising <;> simp_all [signed]
    · rw [step.fixed k same]
      cases rising <;> simp

/-- Every binate datum needs an essential copy of each effective sign.
The input encoding may use arbitrary copies, negated copies, and constants. -/
theorem cb_budget_ge_of_signed_wireCopy [Fintype ι] [Fintype J] {F : Word ι → Bool}
    {P Q : Word J → Prop} {D : Word J → Bool}
    (port : J → ι ⊕ Bool) (phase sign left : J → Bool)
    (binate : Binate F) (sides : OneSided sign left P Q)
    (pos : ∀ x, F x = true → P (wireCopy port phase x))
    (neg : ∀ x, F x = false → Q (wireCopy port phase x))
    (valid : Separates P Q D) (compiled : Cb J s D) : 2 * Fintype.card ι ≤ s+1 := by
  classical
  obtain ⟨A, count, depends⟩ := cb_essential_support compiled
  have copy (i : ι) (rising : Bool) : ∃ j ∈ A, port j = .inl i ∧
      decide (sign j = phase j) = rising := by
    by_contra missing
    have order (j : J) (member : j ∈ A) :
        ¬ (port j = .inl i ∧ decide (sign j = phase j) = rising) :=
      fun h => missing ⟨j, member, h⟩
    cases rising with
    | true =>
      obtain ⟨x,y,step,fx,fy⟩ := (binate i).1
      exact no_order_on_support sign left sides valid A depends (pos y fy) (neg x fx)
        (fun j member => ordered_wireCopy_of_no_sign step port phase sign true j (order j member))
    | false =>
      obtain ⟨x,y,step,fx,fy⟩ := (binate i).2
      exact no_order_on_support sign left sides valid A depends (pos x fx) (neg y fy)
        (fun j member => ordered_wireCopy_of_no_sign step port phase sign false j (order j member))
  let select (i : ι × Bool) : {j // j ∈ A} :=
    ⟨Classical.choose (copy i.1 i.2), (Classical.choose_spec (copy i.1 i.2)).1⟩
  have maps (i : ι × Bool) : port (select i) = .inl i.1 ∧
      decide (sign (select i) = phase (select i)) = i.2 := (Classical.choose_spec (copy i.1 i.2)).2
  have injective : Function.Injective select := by
    intro i k same
    have ports := (maps i).1.symm.trans ((congrArg (fun j : {j // j ∈ A} => port j) same).trans (maps k).1)
    have phases := (maps i).2.symm.trans ((congrArg
      (fun j : {j // j ∈ A} => decide (sign j = phase j)) same).trans (maps k).2)
    exact Prod.ext (Sum.inl.inj ports) phases
  have need := Fintype.card_le_of_injective select injective
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at need
  rw [Nat.mul_comm 2]
  exact need.trans count

end PEqualNP.ResolutionCover.SliceComparator.IntervalSeparator
