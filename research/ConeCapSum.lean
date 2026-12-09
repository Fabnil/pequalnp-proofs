import Mathlib

open scoped BigOperators

namespace PEqualNP.Research.ConeCapSum

/-- Closure under adjoining each possible apex, starting from the empty
chain, requires including every increasing chain. -/
theorem apex_extension_includes_chains {Vertex : Type*} [Preorder Vertex]
    (included : List Vertex → Prop) (empty_included : included [])
    (extend : ∀ (face : List Vertex) (apex : Vertex),
      (∀ v ∈ face, v < apex) → included face → included (face ++ [apex]))
    (face : List Vertex) (ordered : face.Pairwise (· < ·)) : included face := by
  induction face using List.reverseRecOn with
  | nil => exact empty_included
  | append_singleton base apex ih =>
    obtain ⟨ordered_base, _, below_apex⟩ := List.pairwise_append.mp ordered
    exact extend base apex (fun v hv => below_apex v hv apex (by simp)) (ih ordered_base)

/-- In a cone, cap truncation leaves precisely the sign of the unpaired
base faces at the cap, in addition to the unit from the empty base face. -/
theorem truncated_cone_signed_sum {Face : Type*}
    (faces : Finset Face) (length : Face → ℕ) (cap : ℕ) (positive : 0 < cap)
    (empty_unique : (faces.filter fun f => length f = 0).card = 1) :
    (∑ f ∈ faces,
      ((if 0 < length f ∧ length f ≤ cap then (-1 : ℤ) ^ (length f + 1) else 0) +
        (if length f < cap then (-1 : ℤ) ^ length f else 0))) =
      1 + (-1 : ℤ) ^ (cap + 1) * ((faces.filter fun f => length f = cap).card : ℤ) := by
  have face_value (n : ℕ) :
      ((if 0 < n ∧ n ≤ cap then (-1 : ℤ) ^ (n + 1) else 0) +
        (if n < cap then (-1 : ℤ) ^ n else 0)) =
      (if n = 0 then 1 else 0) +
        (if n = cap then (-1 : ℤ) ^ (cap + 1) else 0) := by
    rcases eq_or_ne n 0 with rfl | nonempty
    · simp [positive, ne_of_lt positive]
    rcases lt_trichotomy n cap with small | at_cap | large
    · have hn : 0 < n := Nat.pos_of_ne_zero nonempty
      simp [hn, small, small.le, nonempty, small.ne, pow_succ]
    · subst n
      simp [positive, Nat.ne_of_gt positive]
    · simp [nonempty, large.not_ge, not_lt_of_ge large.le, large.ne']
  calc
    _ = ∑ f ∈ faces, ((if length f = 0 then (1 : ℤ) else 0) +
          (if length f = cap then (-1 : ℤ) ^ (cap + 1) else 0)) := by
      exact Finset.sum_congr rfl fun f _ => face_value (length f)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [empty_unique, mul_comm]

end PEqualNP.Research.ConeCapSum

#print axioms PEqualNP.Research.ConeCapSum.truncated_cone_signed_sum
#print axioms PEqualNP.Research.ConeCapSum.apex_extension_includes_chains
