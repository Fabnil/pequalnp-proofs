import HornRefutation

namespace PEqualNP.ResolutionCover.SliceComparator.HornCut

structure GuardedRule (S V : Type) where
  guards : List S
  rule : Rule V

namespace GuardedRule

variable {S V : Type}

def Enabled (r : GuardedRule S V) (x : S → Bool) : Prop :=
  ∀ j ∈ r.guards, x j = true

def fires (r : GuardedRule S V) (x : S → Bool) (z : V → Bool) : Bool :=
  r.guards.all x && r.rule.body.all z

theorem fires_iff (r : GuardedRule S V) (x : S → Bool) (z : V → Bool) :
    r.fires x z = true ↔ r.Enabled x ∧ (∀ v ∈ r.rule.body, z v = true) := by
  simp [fires, Enabled, List.all_eq_true]

end GuardedRule

namespace GuardedClosure

variable {S V : Type}

def HasModel (rules : List (GuardedRule S V)) (x : S → Bool) : Prop :=
  ∃ z : V → Bool, ∀ r ∈ rules, r.Enabled x → r.rule.Holds z

variable [DecidableEq V]

/-- The Horn rules feeding a given head, with `none` for contradiction. -/
def atHead (rules : List (GuardedRule S V)) (h : Option V) : List (GuardedRule S V) :=
  rules.filter (fun r => decide (r.rule.head = h))

theorem mem_atHead (rules : List (GuardedRule S V)) (h : Option V) (r : GuardedRule S V) :
    r ∈ atHead rules h ↔ r ∈ rules ∧ r.rule.head = h := by
  simp [atHead]

def feed (rules : List (GuardedRule S V)) (x : S → Bool) (z : V → Bool)
    (h : Option V) : Bool :=
  (atHead rules h).any (fun r => r.fires x z)

theorem feed_iff (rules : List (GuardedRule S V)) (x : S → Bool) (z : V → Bool)
    (h : Option V) : feed rules x z h = true ↔
      ∃ r ∈ rules, r.rule.head = h ∧ r.Enabled x ∧ ∀ v ∈ r.rule.body, z v = true := by
  simp only [feed, List.any_eq_true, mem_atHead, GuardedRule.fires_iff]
  tauto

def step (rules : List (GuardedRule S V)) (x : S → Bool) (z : V → Bool) (v : V) : Bool :=
  z v || feed rules x z (some v)

def rounds (rules : List (GuardedRule S V)) (x : S → Bool) : Nat → V → Bool
  | 0 => fun _ => false
  | k+1 => step rules x (rounds rules x k)

theorem rounds_advance (rules : List (GuardedRule S V)) (x : S → Bool) (k : Nat) (v : V) :
    rounds rules x k v = true → rounds rules x (k+1) v = true := by
  intro h
  simp [rounds, step, h]

theorem rounds_persist (rules : List (GuardedRule S V)) (x : S → Bool) {i j : Nat} (h : i ≤ j)
    (v : V) : rounds rules x i v = true → rounds rules x j v = true := by
  induction h with
  | refl => exact id
  | @step j h ih => exact fun old => rounds_advance rules x j v (ih old)

theorem rounds_in_model (rules : List (GuardedRule S V)) (x : S → Bool) (z : V → Bool)
    (valid : ∀ r ∈ rules, r.Enabled x → r.rule.Holds z) (k : Nat) (v : V) :
    rounds rules x k v = true → z v = true := by
  induction k generalizing v with
  | zero => simp [rounds]
  | succ k ih =>
    simp only [rounds, step, Bool.or_eq_true, feed_iff]
    rintro (old | ⟨r, hr, head, hguard, body⟩)
    · exact ih v old
    · exact (Rule.holds_some_iff head z).mp (valid r hr hguard) (fun w hw => ih w (body w hw))

variable [Fintype V]

def contradiction (rules : List (GuardedRule S V)) (x : S → Bool) : Bool :=
  feed rules x (rounds rules x (Fintype.card V)) none

/-- After at most one round per atom, an enabled Horn contradiction is visible. -/
theorem contradiction_iff (rules : List (GuardedRule S V)) (x : S → Bool) :
    contradiction rules x = true ↔ ¬ HasModel rules x := by
  classical
  constructor
  · intro result
    rintro ⟨z, valid⟩
    obtain ⟨r, hr, hnone, hguard, antecedents⟩ :=
      (feed_iff rules x _ none).mp result
    exact (Rule.holds_none_iff hnone z).mp (valid r hr hguard) (fun v hv =>
      rounds_in_model rules x z valid _ v (antecedents v hv))
  · intro noModel
    let Active := {i : Fin rules.length // (rules.get i).Enabled x}
    let enabled : Active → Rule V := fun j => (rules.get j.val).rule
    have bad : ¬ ∃ z, ∀ j, (enabled j).Holds z := by
      rintro ⟨z, valid⟩
      apply noModel
      refine ⟨z, ?_⟩
      intro r hr hguard
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
      exact valid ⟨j,hguard⟩
    obtain ⟨refutation⟩ := exists_refutation_of_no_model enabled bad
    have inOrder (k : Nat) : ∀ j : Fin refutation.steps.length, j.val < k →
        rounds rules x k (refutation.steps.get j) = true := by
      induction k with
      | zero => intro j impossible; omega
      | succ k ih =>
        intro j now
        by_cases old : j.val < k
        · exact rounds_advance rules x k _ (ih j old)
        · have jeq : j.val = k := by omega
          let r := refutation.reason j
          have head : (rules.get r.val).rule.head = some (refutation.steps.get j) :=
            refutation.reason_head j
          change (rounds rules x k (refutation.steps.get j) ||
            feed rules x (rounds rules x k) (some (refutation.steps.get j))) = true
          rw [Bool.or_eq_true]
          right
          refine (feed_iff rules x _ _).mpr ⟨rules.get r.val, List.get_mem rules r.val, head, r.property, ?_⟩
          intro v hv
          obtain ⟨q, earlier, same⟩ := refutation.toDerivation.reason_body_precedes j v hv
          change q.val < j.val at earlier
          exact same ▸ ih q (jeq ▸ earlier)
    let r := refutation.last
    apply (feed_iff rules x _ none).mpr
    refine ⟨rules.get r.val, List.get_mem rules r.val, refutation.last_head, r.property, ?_⟩
    intro v hv
    obtain ⟨j, same⟩ := List.mem_iff_get.mp (refutation.last_body v hv)
    exact same ▸ inOrder _ j (j.isLt.trans_le refutation.distinct.length_le_card)

end GuardedClosure
end PEqualNP.ResolutionCover.SliceComparator.HornCut
