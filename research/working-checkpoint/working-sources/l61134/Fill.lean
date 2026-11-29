import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61134.Core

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

theorem leftover {v m : Nat} {X Y : Fin v → Bool} {W : Finset (Trip v m)}
    {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    (cover : Covers X W) (separate : Set.InjOn (fun t : Trip v m => t 0) W)
    (cycs : ∀ (i : Fin v) (j : Fin (m+1)), cyc i j (Y i) ∈ W)
    (shape : ∀ t ∈ W, Shaped U L t)
    (i : Fin v) (j : Fin (m+1)) :
    (j.val = 0 ∧ (i ∈ U → Y i = X i) ∧ pinTrip (m := m) i (X i) (Y i) ∈ W) ∨
    ∃ (h : Fin m) (a : Fin v), j.val = h.val+1 ∧
      Clause.Allowed (fun l => L h l (Y i)) i a.val ∧ clauseTrip h i a (Y i) ∈ W := by
  let key := 2*slot (m := m) i j.val+(Y i).toNat
  have hbit : (Y i).toNat ≤ 1 := by cases Y i <;> decide
  have hkey : key < Q v m := by
    unfold key Q
    have := slot_lt i j.val j.isLt
    omega
  let wire : Fin (N v m) := ⟨key,by unfold N; omega⟩
  have req : Requested X 2 wire := by simp [Requested, wire, hkey]
  obtain ⟨t, ht, he⟩ := (cover.2 2 wire).1 req
  have htval : (t 2).val = key := congrArg Fin.val he
  rcases shape t ht with ⟨i',j',p,rfl⟩ | ⟨i',z,y,hpin,rfl⟩ | ⟨h,i',a,y,hcl,rfl⟩
  · rw [(cyc_coords i' j' p).2.2] at htval
    obtain ⟨hi,hj,hp⟩ := bank2_eq j'.isLt j.isLt htval
    have hje : j' = j := Fin.ext hj
    subst i'
    subst j'
    have hsame : cyc i j p = cyc i j (Y i) :=
      separate ht (cycs i j) (Fin.ext
        ((cyc_coords i j p).1.trans (cyc_coords i j (Y i)).1.symm))
    have hout := congrArg (fun t : Trip v m => (t 2).val) hsame
    rw [(cyc_coords i j p).2.2,(cyc_coords i j (Y i)).2.2] at hout
    have hb := (bank2_eq j.isLt j.isLt hout).2.2
    rw [hp] at hb
    cases eqBit : Y i <;> simp only [eqBit, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false] at hb
  · rw [(pin_coords (m:=m) i' z y).2.2] at htval
    obtain ⟨hi,hj,hy⟩ := bank2_eq (Nat.succ_pos m) j.isLt htval
    subst i'
    subst y
    obtain rfl := sign_eq cover ht
    exact Or.inl ⟨hj.symm, hpin, ht⟩
  · rw [(clause_coords h i' a y).2.2] at htval
    obtain ⟨hi,hj,hy⟩ := bank2_eq (Nat.succ_lt_succ h.isLt) j.isLt htval
    subst i'
    subst y
    exact Or.inr ⟨h,a,hj.symm,hcl,ht⟩

theorem chooseFills {v m : Nat} {X Y : Fin v → Bool} {W : Finset (Trip v m)}
    {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    (cover : Covers X W) (separate0 : Set.InjOn (fun t : Trip v m => t 0) W)
    (separate1 : Set.InjOn (fun t : Trip v m => t 1) W)
    (cycs : ∀ (i : Fin v) (j : Fin (m+1)), cyc i j (Y i) ∈ W)
    (shape : ∀ t ∈ W, Shaped U L t) :
    (∀ i, i ∈ U → Y i = X i) ∧
    (∀ i, pinTrip (m := m) i (X i) (Y i) ∈ W) ∧
    ∃ f : Fin m → Fin v → Fin v, (∀ h, Function.Injective (f h)) ∧
      (∀ h i, Clause.Allowed (fun l => L h l (Y l)) i (f h i).val) ∧
      ∀ h i, clauseTrip h i (f h i) (Y i) ∈ W := by
  have hp (i : Fin v) : (i ∈ U → Y i = X i) ∧ pinTrip (m:=m) i (X i) (Y i) ∈ W := by
    rcases leftover cover separate0 cycs shape i (0 : Fin (m+1)) with ⟨_,h₁,h₂⟩ | ⟨h,_,he,_,_⟩
    · exact ⟨h₁,h₂⟩
    · simp at he
  have hcl (h : Fin m) (i : Fin v) : ∃ a : Fin v,
      Clause.Allowed (fun l => L h l (Y l)) i a.val ∧ clauseTrip h i a (Y i) ∈ W := by
    rcases leftover cover separate0 cycs shape i (clauseSlot h) with ⟨he,_,_⟩ | ⟨h',a,he,ok,hm⟩
    · have : h.val+1 = 0 := he
      omega
    · have eqv : h.val+1 = h'.val+1 := he
      have eq : h = h' := Fin.ext (by omega)
      subst h'
      exact ⟨a,ok,hm⟩
  choose f hf using hcl
  refine ⟨fun i => (hp i).1, fun i => (hp i).2, f, ?_, fun h i => (hf h i).1, fun h i => (hf h i).2⟩
  intro h i j he
  have eq : clauseTrip h i (f h i) (Y i) = clauseTrip h j (f h j) (Y j) :=
    separate1 (hf h i).2 (hf h j).2 (by rw [he]; rfl)
  have eq2 := congrArg (fun t : Trip v m => (t 2).val) eq
  rw [(clause_coords h i (f h i) (Y i)).2.2,
    (clause_coords h j (f h j) (Y j)).2.2] at eq2
  exact (bank2_eq (Nat.succ_lt_succ h.isLt) (Nat.succ_lt_succ h.isLt) eq2).1

end PEqualNP.Outside.L_meta_61134.Core
