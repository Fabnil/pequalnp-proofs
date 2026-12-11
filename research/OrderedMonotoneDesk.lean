import OrderedCutMonotoneInterpolation

namespace PEqualNP.ResolutionCover.SliceComparator.OrderedCutMonotoneInterpolation

open OrderedCutBlock

theorem monotoneOrderedClockEquiv (m : ℕ) (A B : Fin m → Bool)
    (R : Fin m → Fin m → Prop) (disjoint : ∀ x, A x = true → B x = false) :
    let step : Fin m → Fin 8 → Fin 4 → Fin 4 := fun x j q =>
      let set : Fin 4 := if q.val < 2 then 1 else 3
      let clear := if q = 1 then 0 else q
      match j.val with
      | 0 => if q.val < 2 then 0 else 2
      | 1 => if A x then q else set
      | 2 => if B x then q else set
      | 3 => if q = 2 then 1 else q
      | 4 => if A x then q else clear
      | 5 => if B x then q else clear
      | 6 => if q = 0 then 0 else 2
      | _ => q
    (∃ C : ℕ → Fin 4 → Bool,
      (∀ q, q.val < 2 → C 0 q = true) ∧
      (∀ q, 2 ≤ q.val → C (8 * m) q = false) ∧
      (∀ (x : Fin m) (j : Fin 8) q,
        C (8 * x.val + j.val) q ≤ C (8 * x.val + j.val + 1) (step x j q)) ∧
      (∀ (x y : Fin m), R x y → ∀ (j : Fin 9) q,
        C (8 * x.val + j.val) q ≤ C (8 * y.val + j.val) q)) ↔
    (∃ f : Fin m → Bool, (∀ x y, R x y → f x ≤ f y) ∧
      (∀ x, A x = true → f x = true) ∧ (∀ x, B x = true → f x = false)) := by
  intro step
  have same (x : Fin m) (j : Fin 8) (q : State) :
      step x j q = paddedStep (!(A x)) (!(B x)) j q := by
    cases hp : A x <;> cases hn : B x <;> fin_cases j <;> fin_cases q <;>
      simp [step, paddedStep, entry, setBit, expose, clearBit, exit, hp, hn]
  let tests := testsFromCertificates A B
  constructor
  · rintro ⟨C, start, finish, cohere, mono⟩
    let c : ClockLabel m := fun t w => C t.val (decode w)
    have cut : LayeredGraphCut (clockGraph tests) c := by
      constructor
      · intro w starts
        apply start
        exact of_decide_eq_true ((low_decode w).trans starts)
      · intro w forbidden
        apply finish
        have excluded : low (decode w) = false := by
          change w 1 = true at forbidden
          simp [low_decode, forbidden]
        exact Nat.le_of_not_lt (of_decide_eq_false excluded)
      · intro i u v edge
        let x := addressBlock i
        let j := addressPhase i
        have time : 8 * x.val + j.val = i.val := by
          change 8 * (i.val / 8) + i.val % 8 = i.val
          omega
        have motion : paddedStep (!(A x)) (!(B x)) j (decode u) = decode v :=
          of_decide_eq_true edge
        have le := cohere x j (decode u)
        rw [same, motion, time] at le
        exact le
    have monotoneData : MonotoneInData R c := by
      intro x y xy j q
      simpa [localRead, c, blockTime] using mono x y xy j q
    obtain ⟨f, hf, pos, neg⟩ := (clock_iff_separator R A B disjoint).mp ⟨c, cut, monotoneData⟩
    exact ⟨f, fun _ _ xy => hf xy, pos, neg⟩
  · rintro ⟨f, hf, pos, neg⟩
    obtain ⟨c, cut, mono⟩ := (clock_iff_separator R A B disjoint).mpr
      ⟨f, fun _ _ xy => hf _ _ xy, pos, neg⟩
    let C (t : ℕ) (q : State) : Bool :=
      if h : t < 8 * m + 1 then c ⟨t, h⟩ (encode q) else false
    have atClock (t : Fin (8 * m + 1)) (q : State) : C t.val q = c t (encode q) := by
      unfold C
      rw [dite_eq_left t.isLt]
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · intro q h
      change C (0 : Fin (8 * m + 1)).val q = true
      rw [atClock]
      apply cut.accepts
      change !(encode q 1) = true
      simp [encode, show ¬ 2 ≤ q.val by omega]
    · intro q h
      change C (Fin.last (8 * m)).val q = false
      rw [atClock]
      apply cut.rejects
      change encode q 1 = true
      simp [encode, h]
    · intro x j q
      rw [same]
      change C ((stepTime x j).castSucc).val q ≤
        C ((stepTime x j).succ).val (paddedStep (!(A x)) (!(B x)) j q)
      simp only [atClock, stepTime_castSucc, stepTime_succ]
      exact localRead_step cut x j q
    · intro x y xy j q
      change C (blockTime x j).val q ≤ C (blockTime y j).val q
      simp only [atClock]
      exact mono xy j q

end PEqualNP.ResolutionCover.SliceComparator.OrderedCutMonotoneInterpolation
