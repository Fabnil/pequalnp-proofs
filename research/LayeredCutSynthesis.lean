import LayeredImplicationCut
import LinearPathProjection
import SparseAssignmentCheck

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)
open scoped BigOperators

namespace LinearPathProjection

/-- A pinned position has at most one next pinned position along the path. -/
private theorem next_unique {n : ℕ} {pinned : Fin (n+1) → Prop}
    {p q q' : Fin (n+1)} (first : ConsecutivePinned pinned p q)
    (second : ConsecutivePinned pinned p q') : q = q' := by
  rcases lt_trichotomy q q' with lt | equal | gt
  · exact (second.2.2.2 q first.2.2.1 lt first.2.1).elim
  · exact equal
  · exact (first.2.2.2 q' second.2.2.1 gt second.2.1).elim

/-- Each pinned position contributes at most one two-literal implication.
Its cost includes two uses of the circuits for reading pins. -/
theorem cb_extension {n b : ℕ} {ι : Type} (active : Fin n → Prop)
    (pinned : Fin (n+1) → Prop) [DecidablePred pinned]
    (bit : Fin (n+1) → (ι → Bool) → Bool)
    (reads : ∀ p, pinned p → Cb ι b (bit p)) :
    Cb ι ((2*b+3)*Fintype.card {p // pinned p}+1)
      (fun x => @decide (∃ v, Extends active pinned (fun p => bit p x) v)
        (Classical.propDecidable _)) := by
  classical
  let I := {p // pinned p}
  let next (p : I) (q : Fin (n+1)) :=
    ConsecutivePinned pinned p.val q ∧ Reach active p.val q
  let test (p : I) (x : ι → Bool) : Bool :=
    if found : ∃ q, next p q then !bit p.val x || bit (Classical.choose found) x else true
  have compiled (p : I) : Cb ι (2*b+2) (test p) := by
    by_cases found : ∃ q, next p q
    · have reachable := Classical.choose_spec found
      have right := reads (Classical.choose found) reachable.1.2.1
      have check := (reads p.val p.property).not.or right
      exact Cb.congr (check.mono (by omega)) (fun x => by simp [test, found])
    · exact Cb.congr ((Cb.const true).mono (by omega)) (fun x => by simp [test, found])
  have joint := CriticalPair.cb_bigAnd_budget (fun _ : I => 2*b+2) test compiled
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at joint
  refine Cb.congr (joint.mono ?_) ?_
  · change Fintype.card I*(2*b+2)+Fintype.card I+1 ≤ (2*b+3)*Fintype.card I+1
    rw [Nat.mul_comm (2*b+3) (Fintype.card I)]
    simp only [Nat.mul_add]
    omega
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, exists_extension_iff]
  have implication (a c : Bool) : (!a || c) = true ↔ a ≤ c := by
    cases a <;> cases c <;> decide
  constructor
  · intro all p q consecutive reachable
    let u : I := ⟨p, consecutive.1⟩
    have found : ∃ q, next u q := ⟨q, consecutive, reachable⟩
    have chosen : Classical.choose found = q :=
      next_unique (Classical.choose_spec found).1 consecutive
    apply (implication _ _).mp
    simpa only [test, dite_eq_left found, chosen, u] using all u
  · intro all p
    by_cases found : ∃ q, next p q
    · have h := Classical.choose_spec found
      have ordered := all p.val (Classical.choose found) h.1 h.2
      simpa only [test, dite_eq_left found] using (implication _ _).mpr ordered
    · simp [test, found]

end LinearPathProjection

namespace LayeredImplicationPath

open LinearPathProjection

variable {m L r : ℕ} {G : LayeredCutGraph m L} (P : LayeredImplicationPath G r)

def pins (anchor i : Fin (L+1)) (j : Fin (r+1)) : Prop :=
  P.layer j = i ∨ (anchor < i ∧ (j = 0 ∨ j = Fin.last r))

instance (anchor i : Fin (L+1)) : DecidablePred (P.pins anchor i) :=
  fun j => inferInstanceAs (Decidable (P.layer j = i ∨ (anchor < i ∧ (j = 0 ∨ j = Fin.last r))))

theorem pins_card_le (anchor i : Fin (L+1)) :
    Fintype.card {j // P.pins anchor i j} ≤ Fintype.card {j // P.layer j = i}+2 := by
  let here := Finset.univ.filter (fun j => P.layer j = i)
  let ends : Finset (Fin (r+1)) := {0, Fin.last r}
  have subset : (Finset.univ.filter (P.pins anchor i)) ⊆ here ∪ ends := by
    intro j member
    rcases (Finset.mem_filter.mp member).2 with current | ⟨_, endpoint⟩
    · exact Finset.mem_union_left _ (by simp [here, current])
    · exact Finset.mem_union_right _ (by simpa [ends] using endpoint)
  have fromUnion := (Finset.card_le_card subset).trans (Finset.card_union_le here ends)
  have two : ends.card ≤ 2 := Finset.card_le_two
  simpa only [Fintype.card_subtype, here] using fromUnion.trans (Nat.add_le_add_left two here.card)

def readPin (i : Fin (L+1)) (b : Bool) (j : Fin (r+1)) (x : LayeredWord m) : Bool :=
  if P.layer j = i then P.value j x else if j = 0 then b else !b

def branch (anchor i : Fin (L+1)) (b : Bool) (x : LayeredWord m) : Prop :=
  ∃ v, Extends (fun e => (P.event e).val ≤ i.val) (P.pins anchor i)
    (fun j => P.readPin i b j x) v

theorem branch_iff {anchor i : Fin (L+1)} {b : Bool} {x : LayeredWord m}
    (start : P.layer 0 = anchor) (finish : P.layer (Fin.last r) = anchor)
    (positive : 0 < r) :
    P.branch anchor i b x ↔
      ∃ v, P.Prefix i x v ∧ (anchor < i → v 0 = b ∧ v (Fin.last r) = !b) := by
  have apart : Fin.last r ≠ 0 := by
    intro equal
    exact (Nat.ne_of_gt positive) (congrArg Fin.val equal)
  constructor
  · rintro ⟨v, fixed, checked⟩
    refine ⟨v, ⟨?_, checked⟩, ?_⟩
    · intro j atLayer
      simpa [readPin, atLayer] using fixed j (Or.inl atLayer)
    · intro earlier
      constructor
      · simpa [readPin, start, earlier.ne] using fixed 0 (Or.inr ⟨earlier,Or.inl rfl⟩)
      · simpa [readPin, finish, earlier.ne, apart] using fixed (Fin.last r)
          (Or.inr ⟨earlier, Or.inr rfl⟩)
  · rintro ⟨v, prefixValid, tied⟩
    refine ⟨v, ?_, prefixValid.checked⟩
    intro j hj
    rcases hj with here | ⟨earlier, hj | hj⟩
    · simpa [readPin, here] using prefixValid.atLayer j here
    · subst j
      simpa [readPin, start, earlier.ne] using (tied earlier).1
    · subst j
      simpa [readPin, finish, earlier.ne, apart] using (tied earlier).2

theorem cb_branch (anchor i : Fin (L+1)) (b : Bool)
    (reads : ∀ j, P.layer j = i → Cb (Fin m) 1 (P.value j)) :
    Cb (Fin m) (5*Fintype.card {j // P.pins anchor i j}+1)
      (fun x => @decide (P.branch anchor i b x) (Classical.propDecidable _)) := by
  refine cb_extension (b:=1) (fun e => (P.event e).val ≤ i.val)
    (P.pins anchor i) (P.readPin i b) (fun j _ => ?_)
  by_cases here : P.layer j = i
  · exact Cb.congr (reads j here) (fun x => by simp [readPin,here])
  · exact Cb.congr (Cb.const (if j = 0 then b else !b)) (fun x => by simp [readPin,here])

end LayeredImplicationPath

namespace LayeredImplicationRefutation

variable {m L r t : ℕ} {G : LayeredCutGraph m L} (R : LayeredImplicationRefutation G r t)

private theorem hasPrefix_iff_branch {i : Fin (L+1)} {x : LayeredWord m}
    (firstPositive : 0 < r) (secondPositive : 0 < t) :
    R.HasPrefix i x ↔ ∃ b : Bool,
      R.first.branch R.anchor i b x ∧ R.second.branch R.anchor i (!b) x := by
  simp only [R.first.branch_iff R.firstStart R.firstEnd firstPositive,
    R.second.branch_iff R.secondStart R.secondEnd secondPositive, Bool.not_not]
  constructor
  · rintro ⟨p, q, left, right, tied⟩
    by_cases earlier : R.anchor < i
    · obtain ⟨b, a, c, d, e⟩ := tied earlier.le
      exact ⟨b, ⟨p, left, fun _ => ⟨a, c⟩⟩, ⟨q, right, fun _ => ⟨d, e⟩⟩⟩
    · exact ⟨false, ⟨p, left, fun h => (earlier h).elim⟩,
        ⟨q, right, fun h => (earlier h).elim⟩⟩
  · rintro ⟨b, ⟨p, left, leftTie⟩, ⟨q, right, rightTie⟩⟩
    refine ⟨p, q, left, right, ?_⟩
    intro entered
    rcases lt_or_eq_of_le entered with earlier | here
    · exact ⟨b, (leftTie earlier).1, (leftTie earlier).2,
        (rightTie earlier).1, (rightTie earlier).2⟩
    · refine ⟨R.first.value 0 x, left.atLayer _ (R.firstStart.trans here), ?_, ?_, ?_⟩
      · exact (left.atLayer _ (R.firstEnd.trans here)).trans (R.firstFlip x)
      · exact (right.atLayer _ (R.secondStart.trans here)).trans (R.secondFlip x)
      · exact (right.atLayer _ (R.secondEnd.trans here)).trans (R.secondBack x)

/-- Compile the coherent cut with an explicit linear gate budget in the
number of current path positions and the at most four anchor positions. -/
theorem cb_cut (firstPositive : 0 < r) (secondPositive : 0 < t) (i : Fin (L+1))
    (firstReads : ∀ j, R.first.layer j = i → Cb (Fin m) 1 (R.first.value j))
    (secondReads : ∀ j, R.second.layer j = i → Cb (Fin m) 1 (R.second.value j)) :
    Cb (Fin m) (10*(Fintype.card {j // R.first.pins R.anchor i j} +
      Fintype.card {j // R.second.pins R.anchor i j})+7) (R.cut i) := by
  let c (b : Bool) :=
    (R.first.cb_branch R.anchor i b firstReads).and
      (R.second.cb_branch R.anchor i (!b) secondReads)
  refine Cb.congr (((c false).or (c true)).mono (by omega)) ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [cut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    hasPrefix_iff_branch R firstPositive secondPositive]
  constructor
  · rintro (⟨p, q⟩ | ⟨p, q⟩)
    · exact ⟨false, p, q⟩
    · exact ⟨true, p, q⟩
  · rintro ⟨b, p, q⟩
    cases b
    · exact Or.inl ⟨p,q⟩
    · exact Or.inr ⟨p,q⟩

/-- A bound on the number of occurrences per layer yields the same
single circuit budget at every layer of the coherent cut. -/
theorem exists_occurrence_bounded_cut (firstPositive : 0 < r) (secondPositive : 0 < t) {k : ℕ}
    (occurrences : ∀ i : Fin (L+1), Fintype.card {j // R.first.layer j = i} +
      Fintype.card {j // R.second.layer j = i} ≤ k)
    (firstReads : ∀ j, Cb (Fin m) 1 (R.first.value j))
    (secondReads : ∀ j, Cb (Fin m) 1 (R.second.value j)) :
    ∃ c, LayeredGraphCut G c ∧ ∀ i, Cb (Fin m) (10*k+47) (c i) := by
  refine ⟨R.cut, R.cut_valid, fun i => ?_⟩
  have left := R.first.pins_card_le R.anchor i
  have right := R.second.pins_card_le R.anchor i
  have count := occurrences i
  exact (R.cb_cut firstPositive secondPositive i (fun j _ => firstReads j)
    (fun j _ => secondReads j)).mono (by omega)

end LayeredImplicationRefutation
end PEqualNP.ResolutionCover.SliceComparator
