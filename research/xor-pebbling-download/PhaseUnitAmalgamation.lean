import PairedImplicationPaths

namespace PairedImplicationPaths.Route

variable {ι : Type*} [DecidableEq ι]
variable {E : RawLiteral ι → RawLiteral ι → Prop}

/-- Each used switch choice has a witness with an allowed start and an allowed output. -/
def Explained (E : RawLiteral ι → RawLiteral ι → Prop)
    (A B : RawLiteral ι → Prop) (W : Support ι) : Prop :=
  ∀ i mode, (i, mode) ∈ W → ∃ c d T,
    A c ∧ B d ∧ T ⊆ W ∧ (i, mode) ∈ T ∧ Route E c d.dual T

private theorem cross_into_family (A B : RawLiteral ι → Prop) {a z : RawLiteral ι}
    {S W : Support ι} (P : Route E a z S) (hS : Consistent S) (hW : Consistent W)
    (old : Explained E A B W) (skew : Skew E) :
    Consistent (S ∪ W) ∨ ∃ U ⊆ S ∪ W, Consistent (U ∪ W) ∧
      ((∃ c, A c ∧ Route E a c.dual U) ∨ (∃ d, B d ∧ Route E a d.dual U)) := by
  induction P with
  | refl => exact Or.inl (by simpa using hW)
  | fixed edge _ ih =>
    rcases ih hS with h | ⟨U, sub, healthy, cross⟩
    · exact Or.inl h
    · refine Or.inr ⟨U, sub, healthy, ?_⟩
      rcases cross with ⟨c, hc, Q⟩ | ⟨d, hd, Q⟩
      · exact Or.inl ⟨c, hc, .fixed edge Q⟩
      · exact Or.inr ⟨d, hd, .fixed edge Q⟩
  | @switched u z mode tail _ ih =>
    have small : tail ⊆ insert (u.block, mode) tail := Finset.subset_insert _ _
    have own := opposite_not_mem hS (Finset.mem_insert_self (u.block, mode) tail)
    by_cases clashes : (u.block, !mode) ∈ W
    · obtain ⟨c, d, T, cA, dB, subT, uses, Q⟩ := old _ _ clashes
      have compatible (U : Support ι) (subU : U ⊆ T) : Consistent (U ∪ W) := by
        rw [Finset.union_eq_right.mpr (subU.trans subT)]
        exact hW
      rcases Q.visits_or_dual_of_control uses with visit | visit
      · obtain ⟨L, R, _, subR, _, suffix⟩ := visit
        exact Or.inr ⟨R, (subR.trans subT).trans Finset.subset_union_right,
          compatible R subR, Or.inr ⟨d, dB, suffix⟩⟩
      · obtain ⟨L, R, subL, _, before, _⟩ := visit
        have other : Route E u c.dual L := by simpa using before.reverseDual skew
        exact Or.inr ⟨L, (subL.trans subT).trans Finset.subset_union_right,
          compatible L subL, Or.inl ⟨c, cA, other⟩⟩
    · have absent : (u.block, !mode) ∉ tail ∪ W := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · exact own (small h)
        · exact clashes h
      rcases ih (consistent_mono small hS) with h | ⟨U, sub, healthy, cross⟩
      · exact Or.inl (by simpa [Finset.insert_union] using consistent_insert h absent)
      · have notNew : (u.block, !mode) ∉ U ∪ W := by
          intro h
          rcases Finset.mem_union.mp h with h | h
          · exact absent (sub h)
          · exact clashes h
        have subNew : insert (u.block, mode) U ⊆ insert (u.block, mode) tail ∪ W := by
          rw [Finset.insert_union]
          exact Finset.insert_subset_insert _ sub
        refine Or.inr ⟨_, subNew, by
          simpa [Finset.insert_union] using consistent_insert healthy notNew, ?_⟩
        rcases cross with ⟨c, hc, Q⟩ | ⟨d, hd, Q⟩
        · exact Or.inl ⟨c, hc, .switched Q⟩
        · exact Or.inr ⟨d, hd, .switched Q⟩

/-- Add a requested output without changing any other chosen switch modes when
the output probes have no consistent implication conflict among themselves. -/
theorem extend_output (A B : RawLiteral ι → Prop) {a b : RawLiteral ι} {S W : Support ι}
    (skew : Skew E) (quiet : ∀ c d, B c → B d → ∀ T, Consistent T → ¬Route E c d.dual T)
    (aA : A a) (bB : B b) (P : Route E a b.dual S) (hS : Consistent S)
    (hW : Consistent W) (old : Explained E A B W) :
    ∃ c U, A c ∧ Route E c b.dual U ∧ Consistent (U ∪ W) := by
  have backward : Route E b a.dual S := by simpa using P.reverseDual skew
  rcases cross_into_family A B backward hS hW old skew with both | ⟨U, _, healthy, cross⟩
  · exact ⟨a, S, aA, P, both⟩
  · rcases cross with ⟨c, hc, Q⟩ | ⟨d, hd, Q⟩
    · have opposite : Route E c b.dual U := by simpa using Q.reverseDual skew
      exact ⟨c, U, hc, opposite, healthy⟩
    · exact False.elim (quiet b d bB hd U (consistent_mono Finset.subset_union_left healthy) Q)

/-- Every individually attainable output has a witness at one common phase. -/
theorem simultaneous_outputs {I : Type*} [DecidableEq I] (indices : Finset I)
    (A B : RawLiteral ι → Prop) (target : I → RawLiteral ι)
    (skew : Skew E) (quiet : ∀ c d, B c → B d → ∀ T, Consistent T → ¬Route E c d.dual T)
    (inside : ∀ i ∈ indices, B (target i))
    (individually : ∀ i ∈ indices, ∃ a S, A a ∧ Consistent S ∧ Route E a (target i).dual S) :
    ∃ p : ι → Bool, ∀ i ∈ indices, ∃ a S, A a ∧ Agree p S ∧ Route E a (target i).dual S := by
  have accumulate (J : Finset I) (sub : J ⊆ indices) :
      ∃ W, Consistent W ∧ Explained E A B W ∧
        ∀ i ∈ J, ∃ a S, A a ∧ S ⊆ W ∧ Route E a (target i).dual S := by
    induction J using Finset.induction_on with
    | empty =>
      exact ⟨∅, ⟨fun _ => false, by simp [Agree]⟩, by simp [Explained], by simp⟩
    | @insert j J fresh ih =>
      have hj : j ∈ indices := sub (Finset.mem_insert_self j J)
      obtain ⟨W, hW, old, found⟩ := ih fun i hi => sub (Finset.mem_insert_of_mem hi)
      obtain ⟨a, S, ha, hS, P⟩ := individually j hj
      obtain ⟨c, U, hc, Q, healthy⟩ := extend_output A B skew quiet ha (inside j hj) P hS hW old
      refine ⟨U ∪ W, healthy, ?_, ?_⟩
      · intro i mode hi
        rcases Finset.mem_union.mp hi with left | right
        · exact ⟨c, target j, U, hc, inside j hj, Finset.subset_union_left, left, Q⟩
        · obtain ⟨a, b, T, ha, hb, small, uses, R⟩ := old i mode right
          exact ⟨a, b, T, ha, hb, small.trans Finset.subset_union_right, uses, R⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact ⟨c, U, hc, Finset.subset_union_left, Q⟩
        · obtain ⟨a, T, ha, small, R⟩ := found i hi
          exact ⟨a, T, ha, small.trans Finset.subset_union_right, R⟩
  obtain ⟨W, ⟨p, hp⟩, _, found⟩ := accumulate indices (by simp)
  refine ⟨p, fun i hi => ?_⟩
  obtain ⟨a, S, ha, small, P⟩ := found i hi
  exact ⟨a, S, ha, fun block mode membership => hp block mode (small membership), P⟩

end PairedImplicationPaths.Route

#print axioms PairedImplicationPaths.Route.extend_output
#print axioms PairedImplicationPaths.Route.simultaneous_outputs
