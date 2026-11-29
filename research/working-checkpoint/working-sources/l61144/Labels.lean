import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61144.Labels

def port (i : Fin 3) (j : Nat) : Prop := i = 0 ∧ j < 2
def inside (s : Nat) (i : Fin 3) (j : Nat) : Prop :=
  if i = 0 then j < s+1 else j < s

def label (right : Bool) (i : Fin 3) (k : Nat) : Nat :=
  if i = 0 then if k = 0 then right.toNat else k+1 else k

theorem label_injective (right : Bool) (i : Fin 3) :
    Function.Injective (label right i) := by
  intro k l h
  by_cases hi : i = 0
  · have hb : right.toNat ≤ 1 := by cases right <;> decide
    by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [label,hi,hk,hl] at h ⊢ <;> omega
  · simpa [label,hi] using h

theorem label_inside {s : Nat} (right : Bool) (i : Fin 3) (k : Fin s) :
    inside s i (label right i k.val) := by
  by_cases hi : i = 0
  · have hb : right.toNat ≤ 1 := by cases right <;> decide
    have hk := k.isLt
    by_cases hz : k.val = 0 <;> simp [label, inside, hi,hz] <;> omega
  · simpa [label, inside, hi] using k.isLt

theorem cross {s : Nat} (i : Fin 3) (a b : Fin s) :
    label false i a.val = label true i b.val ↔ a = b ∧ (i ≠ 0 ∨ a.val ≠ 0) := by
  by_cases hi : i = 0
  · by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    all_goals simp [label,hi,ha,hb,Fin.ext_iff] <;> omega
  · simp [label,hi,Fin.ext_iff]

theorem label_exists {s : Nat} (hs : 0 < s) (right : Bool) (i : Fin 3) (j : Nat)
    (hj : inside s i j) :
    (∃ k : Fin s, label right i k.val = j) ↔ ¬port i j ∨ j = right.toNat := by
  by_cases hi : i = 0
  · simp [inside,hi] at hj
    constructor
    · rintro ⟨k,rfl⟩
      by_cases hz : k.val = 0
      · exact Or.inr (by simp [label,hi,hz])
      · exact Or.inl (by
          simp [label,port,hi,hz])
    · rintro (h | rfl)
      · have h₂ : 2 ≤ j := by
          simp [port,hi] at h
          omega
        refine ⟨⟨j-1,by omega⟩,?_⟩
        simp [label,hi,show j-1 ≠ 0 by omega]
        omega
      · exact ⟨⟨0,hs⟩,by simp [label,hi]⟩
  · have hj' : j < s := by simpa [inside,hi] using hj
    simp [port,hi]
    exact ⟨⟨j,hj'⟩,by simp [label,hi]⟩

abbrev Triple := Fin 3 → Nat

def left {s : Nat} (x : Fin s) : Triple := fun i => label false i x.val

def right {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) (y : Fin s) : Triple :=
  fun i => label true i ((e i).symm y).val

def encode {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s)) : Fin s ⊕ Fin s → Triple :=
  Sum.elim left (right e)

theorem encode_injective {s : Nat} (e : Fin 3 → Equiv.Perm (Fin s))
    (ed : ∀ x, Function.Injective (fun i => e i x)) :
    Function.Injective (encode e) := by
  intro x y he
  cases x with
  | inl x =>
      cases y with
      | inl y =>
          have h : label false 1 x.val = label false 1 y.val := congrFun he 1
          exact congrArg Sum.inl (Fin.ext (label_injective false 1 h))
      | inr y =>
          have at1 : e 1 x = y := by
            have h : label false 1 x.val = label true 1 ((e 1).symm y).val := congrFun he 1
            have hh := (cross 1 x ((e 1).symm y)).mp h
            exact (congrArg (e 1) hh.1).trans ((e 1).apply_symm_apply y)
          have at2 : e 2 x = y := by
            have h : label false 2 x.val = label true 2 ((e 2).symm y).val := congrFun he 2
            have hh := (cross 2 x ((e 2).symm y)).mp h
            exact (congrArg (e 2) hh.1).trans ((e 2).apply_symm_apply y)
          have ec : (1 : Fin 3) = 2 := ed x (at1.trans at2.symm)
          exact False.elim ((by decide : (1 : Fin 3) ≠ 2) ec)
  | inr x =>
      cases y with
      | inl y =>
          have flip : encode e (Sum.inl y) = encode e (Sum.inr x) := he.symm
          have h1 := (cross 1 y ((e 1).symm x)).mp (congrFun flip 1)
          have h2 := (cross 2 y ((e 2).symm x)).mp (congrFun flip 2)
          have p1 := (congrArg (e 1) h1.1).trans ((e 1).apply_symm_apply x)
          have p2 := (congrArg (e 2) h2.1).trans ((e 2).apply_symm_apply x)
          have ec : (1 : Fin 3) = 2 := ed y (p1.trans p2.symm)
          exact False.elim ((by decide : (1 : Fin 3) ≠ 2) ec)
      | inr y =>
          have h : label true 1 ((e 1).symm x).val = label true 1 ((e 1).symm y).val :=
            congrFun he 1
          exact congrArg Sum.inr ((e 1).symm.injective (Fin.ext (label_injective true 1 h)))

end PEqualNP.Outside.L_meta_61144.Labels
