
namespace PEqualNP.Outside.L_meta_61135.Core

open Finset

theorem base_le {v m : Nat} : v ≤ D v m := by
  simpa using (Nat.mul_le_mul_left v (show 1 ≤ m+1 by omega))

theorem sign_eq {v m : Nat} {X : Fin v → Bool} {W : Finset (Trip v m)}
    (cover : Covers X W) {i : Fin v} {z y : Bool}
    (ht : pinTrip (m := m) i z y ∈ W) : z = X i := by
  have qv : v ≤ 2 * D v m := (base_le (v:=v) (m:=m)).trans (by omega)
  have hi := i.isLt
  have req := (cover.2 0 (pinTrip (m := m) i z y 0)).2 ⟨_, ht, rfl⟩
  have hval := (pin_coords (m:=m) i z y).1
  simp only [Requested, Fin.val_zero, ite_true, hval] at req
  rcases req with left | ⟨j, hj⟩
  · unfold Q at left
    cases z <;> simp [pinVal] at left <;> omega
  · have hjlt := j.isLt
    rcases hj with ⟨hj, eq⟩ | ⟨hj, eq⟩
    · cases z with
      | true =>
          simp only [pinVal, ite_true, Q] at eq
          omega
      | false =>
          simp only [pinVal, Bool.false_eq_true, ite_false] at eq
          have he : i = j := Fin.ext eq
          exact (he ▸ hj).symm
    · cases z with
      | false =>
          simp only [pinVal, Bool.false_eq_true, ite_false, Q] at eq
          omega
      | true =>
          simp only [pinVal, ite_true, Q] at eq
          have he : i = j := Fin.ext (by omega)
          exact (he ▸ hj).symm

def Shaped {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (t : Trip v m) : Prop :=
  (∃ i j p, t = cyc i j p) ∨
  (∃ i z y, (i ∈ U → y = z) ∧ t = pinTrip (m := m) i z y) ∨
  (∃ (h : Fin m) (i a : Fin v) (y : Bool),
    Clause.Allowed (fun j => L h j y) i a.val ∧ t = clauseTrip h i a y)

end PEqualNP.Outside.L_meta_61135.Core
