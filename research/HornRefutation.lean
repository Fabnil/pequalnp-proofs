import Mathlib

namespace PEqualNP.ResolutionCover.SliceComparator.HornCut

/-- A Horn rule, with no head for a negative clause. -/
structure Rule (V : Type) where
  body : List V
  head : Option V

def Rule.Holds {V : Type} (R : Rule V) (x : V → Bool) : Prop :=
  (∀ v ∈ R.body, x v = true) → ∃ v, R.head = some v ∧ x v = true

theorem Rule.holds_some_iff {V : Type} {R : Rule V} {v : V}
    (h : R.head = some v) (x : V → Bool) :
    R.Holds x ↔ ((∀ u ∈ R.body, x u = true) → x v = true) := by
  simp [Rule.Holds, h]

theorem Rule.holds_none_iff {V : Type} {R : Rule V}
    (h : R.head = none) (x : V → Bool) :
    R.Holds x ↔ ¬ (∀ u ∈ R.body, x u = true) := by
  simp [Rule.Holds, h]

variable {I V : Type}

/-- Every atom has one reason, whose antecedents precede it in the list. -/
structure Derivation (R : I → Rule V) where
  steps : List V
  distinct : steps.Nodup
  reason : Fin steps.length → I
  reason_head : ∀ j, (R (reason j)).head = some (steps.get j)
  reason_body : ∀ j v, v ∈ (R (reason j)).body → v ∈ steps.take j.val

/-- The final rule derives contradiction from the previously derived atoms. -/
structure Refutation (R : I → Rule V) extends Derivation R where
  last : I
  last_head : (R last).head = none
  last_body : ∀ v ∈ (R last).body, v ∈ steps

namespace Derivation

variable {R : I → Rule V}

theorem reason_body_precedes (d : Derivation R) (j : Fin d.steps.length)
    (v : V) (hv : v ∈ (R (d.reason j)).body) :
    ∃ k : Fin d.steps.length, k < j ∧ d.steps.get k = v := by
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp (d.reason_body j v hv)
  have before := hk.trans_le (List.length_take_le j.val d.steps)
  exact ⟨⟨k, before.trans j.isLt⟩, before,
    by simpa only [List.getElem_take, List.get_eq_getElem] using he⟩

private def empty (R : I → Rule V) : Derivation R where
  steps := []
  distinct := List.nodup_nil
  reason := Fin.elim0
  reason_head := fun j => Fin.elim0 j
  reason_body := fun j => Fin.elim0 j

private def snoc (d : Derivation R) (r : I) (v : V)
    (fresh : v ∉ d.steps) (head : (R r).head = some v)
    (body : ∀ a ∈ (R r).body, a ∈ d.steps) : Derivation R := by
  refine ⟨d.steps ++ [v], ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨d.distinct, by simp, ?_⟩
    intro a ha b hb hab
    have hb' : b = v := by simpa using hb
    subst b
    subst a
    exact fresh ha
  · exact fun j => if h : j.val < d.steps.length then d.reason ⟨j.val, h⟩ else r
  · intro j
    by_cases hj : j.val < d.steps.length
    · simpa only [dite_eq_left hj, List.get_eq_getElem, List.getElem_append_left hj] using
        d.reason_head ⟨j.val, hj⟩
    · have heq : j.val = d.steps.length := by
        have h := j.isLt
        simp only [List.length_append, List.length_singleton] at h
        omega
      rw [dite_eq_right hj]
      simpa only [List.get_eq_getElem, List.getElem_concat_length heq] using head
  · intro j a ha
    by_cases hj : j.val < d.steps.length
    · rw [dite_eq_left hj] at ha
      rw [List.take_append_of_le_length hj.le]
      exact d.reason_body ⟨j.val, hj⟩ a ha
    · have heq : j.val = d.steps.length := by
        have h := j.isLt
        simp only [List.length_append, List.length_singleton] at h
        omega
      rw [dite_eq_right hj] at ha
      rw [List.take_append_of_le_length heq.le, heq, List.take_length]
      exact body a ha

end Derivation

theorem Refutation.no_model {R : I → Rule V} (d : Refutation R) :
    ¬ ∃ x : V → Bool, ∀ r, (R r).Holds x := by
  rintro ⟨x, model⟩
  have truth : ∀ (n : ℕ) (hn : n < d.steps.length), x (d.steps.get ⟨n, hn⟩) = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let j : Fin d.steps.length := ⟨n, hn⟩
      apply (Rule.holds_some_iff (d.reason_head j) x).mp (model (d.reason j))
      intro v hv
      obtain ⟨k, before, eq⟩ := d.toDerivation.reason_body_precedes j v hv
      rw [← eq]
      exact ih k.val before k.isLt
  apply (Rule.holds_none_iff d.last_head x).mp (model d.last)
  intro v hv
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (d.last_body v hv)
  exact truth j.val j.isLt

/-- Closing a Horn instance under forward derivation either gives a model
or records a list of distinct derivations ending in a negative rule. -/
theorem exists_refutation_of_no_model [Fintype V] (R : I → Rule V)
    (no_model : ¬ ∃ x : V → Bool, ∀ r, (R r).Holds x) :
    Nonempty (Refutation R) := by
  classical
  let feasible (k : ℕ) := ∃ d : Derivation R, d.steps.length = k
  let k := Nat.findGreatest feasible (Fintype.card V)
  have empty : feasible 0 := ⟨Derivation.empty R, rfl⟩
  obtain ⟨d, hd⟩ := Nat.findGreatest_spec (P := feasible)
    (m := 0) (Nat.zero_le (Fintype.card V)) empty
  have closed (r : I) (v : V) (head : (R r).head = some v)
      (body : ∀ a ∈ (R r).body, a ∈ d.steps) : v ∈ d.steps := by
    by_contra fresh
    let new := d.snoc r v fresh head body
    have hlen : new.steps.length = k + 1 := by
      change (d.steps ++ [v]).length = _
      simp only [List.length_append, List.length_singleton, hd]
      rfl
    have hbound : k + 1 ≤ Fintype.card V := hlen ▸ new.distinct.length_le_card
    exact (Nat.findGreatest_is_greatest (P := feasible)
      (show Nat.findGreatest feasible (Fintype.card V) < k + 1 from Nat.lt_succ_self k)
      hbound) ⟨new, hlen⟩
  by_contra no_refutation
  apply no_model
  refine ⟨fun v => decide (v ∈ d.steps), ?_⟩
  intro r antecedents
  have body (v : V) (hv : v ∈ (R r).body) : v ∈ d.steps :=
    of_decide_eq_true (antecedents v hv)
  cases head : (R r).head with
  | none => exact (no_refutation ⟨⟨d, r, head, body⟩⟩).elim
  | some v => exact ⟨v, rfl, decide_eq_true (closed r v head body)⟩

theorem refutation_iff_no_model [Fintype V] (R : I → Rule V) :
    Nonempty (Refutation R) ↔ ¬ ∃ x : V → Bool, ∀ r, (R r).Holds x :=
  ⟨fun ⟨d⟩ => d.no_model, exists_refutation_of_no_model R⟩

end PEqualNP.ResolutionCover.SliceComparator.HornCut
