import Mathlib

namespace MedianCopy

def majorityBit (a b c : Bool) : Bool :=
  if a = b then a else c

def majority {I : Type*} (x y w : I → Bool) : I → Bool :=
  fun i => majorityBit (x i) (y i) (w i)

def MajorityClosed {I : Type*} (S : Set (I → Bool)) : Prop :=
  ∀ x y w : S, majority x.val y.val w.val ∈ S

def selectedMajority {I : Type*} {S : Set (I → Bool)} (closed : MajorityClosed S)
    (x y w : S) : S :=
  ⟨majority x.val y.val w.val, closed x y w⟩

variable {I : Type*} [Fintype I]

private def disagreements (x y : I → Bool) : Finset I :=
  Finset.univ.filter fun i => x i ≠ y i

private theorem distance_sum (x y w : I → Bool) :
    (disagreements x (majority x y w)).card + (disagreements (majority x y w) y).card =
      (disagreements x y).card := by
  classical
  have disjoint : Disjoint (disagreements x (majority x y w))
      (disagreements (majority x y w) y) := by
    apply Finset.disjoint_left.mpr
    intro i left right
    have hleft := (Finset.mem_filter.mp left).2
    have hright := (Finset.mem_filter.mp right).2
    cases hx : x i <;> cases hy : y i <;> cases hw : w i <;>
      simp [majority, majorityBit, hx, hy, hw] at hleft hright
  have union_eq : disagreements x (majority x y w) ∪ disagreements (majority x y w) y =
      disagreements x y := by
    ext i
    simp only [Finset.mem_union, disagreements, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hx : x i <;> cases hy : y i <;> cases hw : w i <;>
      simp [majority, majorityBit, hx, hy, hw]
  simpa only [union_eq] using (Finset.card_union_of_disjoint disjoint).symm

private theorem distance_pos {S : Set (I → Bool)} {x y : S} (hne : x ≠ y) :
    0 < (disagreements x.val y.val).card := by
  apply Finset.card_pos.mpr
  by_contra empty
  apply hne
  apply Subtype.ext
  funext i
  by_contra different
  exact empty ⟨i, by simpa [disagreements] using different⟩

/-- A Boolean majority morphism on a subset of a Boolean cube is a constant
or a signed copy of one input coordinate. -/
theorem constant_or_signed_copy (S : Set (I → Bool)) (f : S → Bool)
    (closed : MajorityClosed S)
    (preserves : ∀ x y w : S, f (selectedMajority closed x y w) = majorityBit (f x) (f y) (f w)) :
    (∃ b, ∀ x, f x = b) ∨ ∃ i b, ∀ x, f x = (x.val i ^^ b) := by
  classical
  by_cases same : ∀ x y : S, f x = f y
  · by_cases occupied : Nonempty S
    · obtain ⟨root⟩ := occupied
      exact Or.inl ⟨f root, fun x => same x root⟩
    · exact Or.inl ⟨false, fun x => (occupied ⟨x⟩).elim⟩
  · push Not at same
    obtain ⟨u, v, different⟩ := same
    let P (d : ℕ) := ∃ x y : S, f x ≠ f y ∧ (disagreements x.val y.val).card = d
    have existsDistance : ∃ d, P d := ⟨_, u, v, different, rfl⟩
    obtain ⟨x, y, opposite, minimal⟩ := Nat.find_spec existsDistance
    have lower (a b : S) (h : f a ≠ f b) :
        Nat.find existsDistance ≤ (disagreements a.val b.val).card :=
      Nat.find_min' existsDistance ⟨a, b, h, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ y.val i := by
      by_contra! h
      exact opposite (congrArg f (Subtype.ext (funext h)))
    refine Or.inr ⟨i, x.val i ^^ f x, fun w => ?_⟩
    let m := selectedMajority closed x y w
    have value : f m = f w := by
      change f (selectedMajority closed x y w) = f w
      simp [preserves, majorityBit, opposite]
    have coord : m.val i = w.val i := by
      simp [m, selectedMajority, majority, majorityBit, hi]
    have endpoint : m = x ∨ m = y := by
      by_contra! h
      have sum : (disagreements x.val m.val).card + (disagreements m.val y.val).card =
          Nat.find existsDistance := (distance_sum x.val y.val w.val).trans minimal
      have hx := distance_pos h.1.symm
      have hy := distance_pos h.2
      by_cases hfx : f x = f m
      · have bound := lower m y (fun e => opposite (hfx.trans e))
        omega
      · have bound := lower x m hfx
        omega
    rw [← value, ← coord]
    rcases endpoint with endpoint | endpoint
    · rw [endpoint, ← Bool.xor_assoc]
      simp
    · rw [endpoint]
      cases hx : x.val i <;> cases hy : y.val i <;> cases hfx : f x <;>
        cases hfy : f y <;> simp_all

end MedianCopy

#print axioms MedianCopy.constant_or_signed_copy
