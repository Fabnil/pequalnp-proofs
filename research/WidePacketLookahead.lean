import Mathlib

namespace WidePacketLookahead

/-- State bits are numbered from most to least significant. -/
abbrev State := ℕ → Bool

def AgreeThrough (x y : State) (i : ℕ) : Prop :=
  ∀ j ≤ i, x j = y j

def OneLookahead (width : ℕ) (update : State → State) : Prop :=
  ∀ i < width, ∀ x y, AgreeThrough x y (i + 1) → update x i = update y i

def left (width : ℕ) (x : State) (i : ℕ) : Bool :=
  if i + 1 < width then x 0 || x (i + 1) else true

/-- The work register consists of the leading word, the carry bit and the tail.
The right rail writes follow these work bits in numerical order. -/
def right (leading workWidth : ℕ) (rail : State → ℕ → Bool) (x : State) (i : ℕ) : Bool :=
  if i = 0 then x 0 && x 1
  else if i = 1 then x 0 && !(x 1)
  else if i < leading then if x 0 then x i else x (i - 1)
  else if i = leading then x (leading - 1) && x leading
  else if i = leading + 1 then xor (x (leading - 1)) (x leading)
  else if i < workWidth then !(x leading) && x (i - 1)
  else rail x (i - workWidth)

theorem left_oneLookahead (width : ℕ) : OneLookahead width (left width) := by
  intro i _ x y agree
  simp [left, agree 0 (by omega), agree (i + 1) le_rfl]

theorem right_closed_below_head {leading workWidth : ℕ}
    (rail : State → ℕ → Bool)
    (railPrefix : ∀ x y : State, (∀ j < workWidth, x j = y j) → ∀ j, rail x j = rail y j)
    {i : ℕ} (positive : 0 < i) (x y : State) (agree : AgreeThrough x y i) :
    right leading workWidth rail x i = right leading workWidth rail y i := by
  have agreeZero := agree 0 (by omega)
  have agreeOne := agree 1 (by omega)
  have agreeSelf := agree i le_rfl
  have agreePred := agree (i - 1) (by omega)
  by_cases inHead : i = 1
  · simp [right, inHead, agreeZero, agreeOne]
  by_cases inLeading : i < leading
  · simp [right, Nat.ne_of_gt positive, inHead, inLeading, agreeZero, agreeSelf, agreePred]
  have agreeLeading := agree leading (by omega)
  have agreeBeforeLeading := agree (leading - 1) (by omega)
  by_cases inWork : i < workWidth
  · simp [right, Nat.ne_of_gt positive, inHead, inLeading, inWork, agreeBeforeLeading,
      agreeLeading, agreePred]
  have agreeRail := railPrefix x y (fun j h => agree j (by omega)) (i - workWidth)
  simp [right, Nat.ne_of_gt positive, inHead, inLeading, inWork, agreeBeforeLeading,
    agreeLeading, agreeRail]

theorem right_oneLookahead {leading workWidth width : ℕ}
    (rail : State → ℕ → Bool)
    (railPrefix : ∀ x y : State, (∀ j < workWidth, x j = y j) → ∀ j, rail x j = rail y j) :
    OneLookahead width (right leading workWidth rail) := by
  intro i _ x y agree
  by_cases h : i = 0
  · subst i
    simp [right, agree 0 (by decide), agree 1 (by decide)]
  exact right_closed_below_head rail railPrefix (Nat.pos_of_ne_zero h) x y
    (fun j hle => agree j (by omega))

theorem packet_oneLookahead {leading workWidth width : ℕ}
    (phase : Bool) (rail : State → ℕ → Bool)
    (railPrefix : ∀ x y : State, (∀ j < workWidth, x j = y j) → ∀ j, rail x j = rail y j) :
    OneLookahead width (if phase then right leading workWidth rail else left width) := by
  cases phase
  · exact left_oneLookahead width
  · exact right_oneLookahead rail railPrefix

/-- Every internal cut in a left phase is open, although a row never reads
past the next raw bit. -/
theorem left_opens_each_internal_cut {width i : ℕ} (internal : i + 1 < width) :
    ∃ x y : State, AgreeThrough x y i ∧ left width x i ≠ left width y i := by
  refine ⟨fun _ => false, fun j => decide (j = i + 1), ?_, ?_⟩
  · intro j hj
    have h : j ≠ i + 1 := by omega
    simp [h]
  · simp [left, internal]

#print axioms packet_oneLookahead
#print axioms right_closed_below_head
#print axioms left_opens_each_internal_cut

end WidePacketLookahead
