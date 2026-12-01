import OccurrenceEquality
import SignedWireCopyLower

namespace PEqualNP.ResolutionCover.SliceComparator.IntervalSeparator

open PEqualNP.Outside.L_lib_823 (Cb)
open ParityWitnessGraph (CNF Holds)
open OccurrenceCnf (uses)

variable {ι J U V : Type}

/-- The interface bits are shared, while each side has its own witnesses. -/
def cnfSupport (F : CNF (J ⊕ U)) (x : Word J) : Prop :=
  ∃ w : Word U, Holds (Sum.elim x w) F

private theorem pure_of_one_use [DecidableEq J] [DecidableEq U]
    (F : CNF (J ⊕ U)) (j : J) (count : uses F (.inl j) ≤ 1) :
    ∃ b : Bool, ∀ c : Bool, (Sum.inl j,c) ∈ F.flatten → c = b := by
  let lits := F.flatten.filter fun l => decide (l.1 = Sum.inl j)
  have cap : lits.length ≤ 1 := by
    simpa only [uses, List.countP_eq_length_filter, lits] using count
  have inside (c : Bool) (member : (Sum.inl j,c) ∈ F.flatten) : (Sum.inl j,c) ∈ lits := by
    exact List.mem_filter.mpr ⟨member, by simp⟩
  cases eq : lits with
  | nil => exact ⟨false, fun c member => (List.not_mem_nil (eq ▸ inside c member)).elim⟩
  | cons a tail =>
    have empty : tail = [] := by
      rw [eq, List.length_cons] at cap
      exact List.length_eq_zero_iff.mp (by omega)
    refine ⟨a.2, fun c member => ?_⟩
    have only := inside c member
    rw [eq,empty] at only
    exact congrArg Prod.snd (List.mem_singleton.mp only)

private theorem preserve_rise {b x y : Bool} (order : signed b x ≤ signed b y)
    (hit : x = b) : y = b := by
  cases b <;> cases x <;> cases y <;> simp_all [signed]
  all_goals exact Bool.noConfusion (Bool.le_iff_imp.mp order rfl)

private theorem preserve_drop {b x y : Bool} (order : signed b x ≤ signed b y)
    (hit : y = !b) : x = !b := by
  cases b <;> cases x <;> cases y <;> simp_all [signed]
  all_goals exact Bool.noConfusion (Bool.le_iff_imp.mp order rfl)

/-- At most three total occurrences at a shared coordinate leave at most
one occurrence on one side. Use that side's literal sign to orient the
coordinate and keep the same private witnesses under the allowed changes. -/
theorem oneSided_of_readThree [DecidableEq J] [DecidableEq U] [DecidableEq V]
    (F : CNF (J ⊕ U)) (G : CNF (J ⊕ V))
    (count : ∀ j, uses F (.inl j) + uses G (.inl j) ≤ 3) :
    ∃ sign left, OneSided sign left (cnfSupport F) (cnfSupport G) := by
  classical
  let small (j : J) := uses F (.inl j) ≤ 1
  have other (j : J) (large : ¬ small j) : uses G (.inl j) ≤ 1 := by
    dsimp [small] at large
    have capped := count j
    omega
  let owner (j : J) : Bool := decide (small j)
  let sign (j : J) : Bool := if h : small j then Classical.choose (pure_of_one_use F j h)
    else !Classical.choose (pure_of_one_use G j (other j h))
  have positive (j : J) (left : owner j = true) (b : Bool)
      (inF : (Sum.inl j,b) ∈ F.flatten) : b = sign j := by
    have available : small j := of_decide_eq_true left
    simpa only [sign, dite_eq_left available] using
      Classical.choose_spec (pure_of_one_use F j available) b inF
  have negative (j : J) (right : owner j = false) (b : Bool)
      (inG : (Sum.inl j,b) ∈ G.flatten) : b = !sign j := by
    have unavailable : ¬ small j := of_decide_eq_false right
    simpa only [sign, dite_eq_right unavailable, Bool.not_not] using
      Classical.choose_spec (pure_of_one_use G j (other j unavailable)) b inG
  refine ⟨sign,owner,?_,?_⟩
  · rintro x y ⟨u,satisfies⟩ order same
    refine ⟨u, fun C hC => ?_⟩
    obtain ⟨⟨port,b⟩,member,hit⟩ := satisfies C hC
    refine ⟨(port,b),member,?_⟩
    cases port with
    | inl j =>
      change y j = b
      change x j = b at hit
      cases side : owner j with
      | false => exact (same j side).symm.trans hit
      | true =>
        have pol := positive j side b (List.mem_flatten.mpr ⟨C,hC,member⟩)
        exact (preserve_rise (order j) (hit.trans pol)).trans pol.symm
    | inr k => exact hit
  · rintro x y ⟨v,satisfies⟩ order same
    refine ⟨v, fun C hC => ?_⟩
    obtain ⟨⟨port,b⟩,member,hit⟩ := satisfies C hC
    refine ⟨(port,b),member,?_⟩
    cases port with
    | inl j =>
      change x j = b
      change y j = b at hit
      cases side : owner j with
      | false =>
        have pol := negative j side b (List.mem_flatten.mpr ⟨C,hC,member⟩)
        exact (preserve_drop (order j) (hit.trans pol)).trans pol.symm
      | true => exact (same j side).trans hit
    | inr k => exact hit

/-- A faithful copy-only encoding of a binate total decision into a pair
of read-three CNF supports requires twice as many read positions. -/
theorem cb_budget_ge_of_readThree [Fintype ι] [Fintype J]
    [DecidableEq J] [DecidableEq U] [DecidableEq V] {s : ℕ} {F : Word ι → Bool}
    (L : CNF (J ⊕ U)) (R : CNF (J ⊕ V)) (port : J → ι ⊕ Bool) (phase : J → Bool)
    (count : ∀ j, uses L (.inl j) + uses R (.inl j) ≤ 3) (binate : Binate F)
    (pos : ∀ z, F z = true → cnfSupport L (wireCopy port phase z))
    (neg : ∀ z, F z = false → cnfSupport R (wireCopy port phase z))
    {D : Word J → Bool} (valid : Separates (cnfSupport L) (cnfSupport R) D)
    (compiled : Cb J s D) : 2 * Fintype.card ι ≤ s+1 := by
  obtain ⟨sign,left,sides⟩ := oneSided_of_readThree L R count
  exact cb_budget_ge_of_signed_wireCopy port phase sign left binate sides pos neg valid compiled

end PEqualNP.ResolutionCover.SliceComparator.IntervalSeparator
