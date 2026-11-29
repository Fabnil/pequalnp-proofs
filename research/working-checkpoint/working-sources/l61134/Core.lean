import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61134.Core

open Finset

abbrev D (v m : Nat) := v * (m + 1)
abbrev Q (v m : Nat) := 2 * D v m
abbrev N (v m : Nat) := Q v m + v

abbrev Slot (v m : Nat) := Fin v × Fin (m+1)
abbrev Trip (v m : Nat) := Fin 3 → Fin (N v m)

def slot {v m : Nat} (i : Fin v) (j : Nat) : Nat := i.val * (m+1) + j
def slotEquiv (v m : Nat) : Slot v m ≃ Fin (D v m) := finProdFinEquiv

theorem slot_val {v m : Nat} (i : Fin v) (j : Fin (m+1)) :
    (slotEquiv v m (i,j)).val = slot (m := m) i j.val := by
  simp [slotEquiv, finProdFinEquiv, slot, Nat.mul_comm, Nat.add_comm]

theorem slot_lt {v m : Nat} (i : Fin v) (j : Nat) (hj : j < m+1) :
    slot (m := m) i j < D v m := by
  rw [← slot_val i (⟨j,hj⟩ : Fin (m+1))]
  exact (slotEquiv v m (i,⟨j,hj⟩)).isLt

theorem slot_inj {v m : Nat} {i i' : Fin v} {j j' : Nat} (hj : j < m+1) (hj' : j' < m+1)
    (he : slot (m := m) i j = slot (m := m) i' j') : i = i' ∧ j = j' := by
  have hpair : (i, (⟨j,hj⟩ : Fin (m+1))) = (i',⟨j',hj'⟩) := by
    apply (slotEquiv v m).injective
    exact Fin.ext ((slot_val i ⟨j,hj⟩).trans (he.trans (slot_val i' ⟨j',hj'⟩).symm))
  exact ⟨congrArg Prod.fst hpair, congrArg (fun p : Slot v m => p.2.val) hpair⟩

theorem slot_surj {v m : Nat} (a : Nat) (ha : a < D v m) :
    ∃ (i : Fin v) (j : Fin (m+1)), slot (m := m) i j.val = a := by
  obtain ⟨⟨i,j⟩, eq⟩ := (slotEquiv v m).surjective ⟨a, ha⟩
  exact ⟨i,j,(slot_val i j).symm.trans (congrArg Fin.val eq)⟩

def next {m : Nat} (j : Fin (m+1)) : Fin (m+1) :=
  ⟨(j.val+1)%(m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩

def low {v m : Nat} (j : Fin (m+1)) (i : Fin v) : Nat := j.val*v+i.val

def lowEquiv (v m : Nat) : Fin (m+1) × Fin v ≃ Fin (D v m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm (m+1) v))

theorem low_val {v m : Nat} (j : Fin (m+1)) (i : Fin v) :
    (lowEquiv v m (j,i)).val = low j i := by
  simp [lowEquiv, finProdFinEquiv, low, Nat.mul_comm, Nat.add_comm]

theorem low_inj {v m : Nat} {i i' : Fin v} {j j' : Fin (m+1)}
    (he : low j i = low j' i') : j = j' ∧ i = i' := by
  have hpair : (j,i) = (j',i') :=
    (lowEquiv v m).injective (Fin.ext ((low_val j i).trans (he.trans (low_val j' i').symm)))
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

theorem low_lt {v m : Nat} (j : Fin (m+1)) (i : Fin v) : low j i < D v m := by
  rw [← low_val j i]
  exact (lowEquiv v m (j,i)).isLt

theorem low_surj {v m : Nat} (a : Nat) (ha : a < D v m) :
    ∃ (j : Fin (m+1)) (i : Fin v), low j i = a := by
  obtain ⟨⟨j,i⟩, eq⟩ := (lowEquiv v m).surjective ⟨a, ha⟩
  exact ⟨j,i,(low_val j i).symm.trans (congrArg Fin.val eq)⟩

def clauseSlot {m : Nat} (h : Fin m) : Fin (m+1) := h.succ

theorem clause_low {v m : Nat} (h : Fin m) (i : Fin v) :
    low (clauseSlot h) i = v+h.val*v+i.val := by
  simp [low, clauseSlot, Nat.add_mul, Nat.add_comm, Nat.add_left_comm]

def pinVal {v m : Nat} (i : Fin v) (z : Bool) : Nat := if z then Q v m+i.val else i.val

theorem pinVal_lt {v m : Nat} (i : Fin v) (z : Bool) : pinVal (m := m) i z < N v m := by
  unfold N Q
  cases z <;> simp [pinVal] <;> omega

theorem front_lt {v m : Nat} (i : Fin v) : i.val < D v m := by
  have h := Nat.mul_le_mul_left v (show 1 ≤ m+1 by omega)
  rw [Nat.mul_one] at h
  exact i.isLt.trans_le h

def triple {v m : Nat} (a b c : Nat) (ha : a < N v m) (hb : b < N v m)
    (hc : c < N v m) : Trip v m := ![⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩]

theorem ext3 {v m : Nat} {t u : Trip v m}
    (a : (t 0).val = (u 0).val) (b : (t 1).val = (u 1).val)
    (c : (t 2).val = (u 2).val) : t = u := by
  funext i
  fin_cases i
  · exact Fin.ext a
  · exact Fin.ext b
  · exact Fin.ext c

def cyc {v m : Nat} (i : Fin v) (j : Fin (m+1)) (straight : Bool) : Trip v m :=
  let j' := if straight then j else next j
  triple (D v m + slot (m := m) i j.val) (D v m + slot (m := m) i j'.val)
    (2 * slot (m := m) i j.val + (!straight).toNat)
    (by unfold N Q; have := slot_lt i j.val j.isLt; omega)
    (by unfold N Q; have := slot_lt i j'.val j'.isLt; omega)
    (by unfold N Q; have := slot_lt i j.val j.isLt; cases straight <;> simp <;> omega)

def pinTrip {v m : Nat} (i : Fin v) (z y : Bool) : Trip v m :=
  triple (pinVal (m := m) i z) i.val (2 * slot (m := m) i 0 + y.toNat)
    (pinVal_lt i z) (by unfold N Q; have := i.isLt; omega)
    (by unfold N Q; have := slot_lt i 0 (Nat.succ_pos m); cases y <;> simp <;> omega)

def clauseTrip {v m : Nat} (h : Fin m) (i a : Fin v) (y : Bool) : Trip v m :=
  triple (low (clauseSlot h) a) (low (clauseSlot h) a)
    (2 * slot (m := m) i (h.val+1) + y.toNat)
    (by unfold N Q; have := low_lt (clauseSlot h) a; omega)
    (by unfold N Q; have := low_lt (clauseSlot h) a; omega)
    (by unfold N Q; have := slot_lt i (h.val+1) (Nat.succ_lt_succ h.isLt); cases y <;> simp <;> omega)

theorem cyc_coords {v m : Nat} (i : Fin v) (j : Fin (m+1)) (p : Bool) :
    ((cyc i j p 0).val = D v m + slot (m := m) i j.val) ∧
    ((cyc i j p 1).val = D v m + slot (m := m) i (if p then j else next j).val) ∧
    ((cyc i j p 2).val = 2 * slot (m := m) i j.val + (!p).toNat) := ⟨rfl,rfl,rfl⟩

theorem pin_coords {v m : Nat} (i : Fin v) (z y : Bool) :
    ((pinTrip (m := m) i z y 0).val = pinVal (m := m) i z) ∧
    ((pinTrip (m := m) i z y 1).val = i.val) ∧
    ((pinTrip (m := m) i z y 2).val = 2 * slot (m := m) i 0 + y.toNat) := ⟨rfl,rfl,rfl⟩

theorem clause_coords {v m : Nat} (h : Fin m) (i a : Fin v) (y : Bool) :
    ((clauseTrip h i a y 0).val = low (clauseSlot h) a) ∧
    ((clauseTrip h i a y 1).val = low (clauseSlot h) a) ∧
    ((clauseTrip h i a y 2).val = 2 * slot (m := m) i (h.val+1) + y.toNat) := ⟨rfl,rfl,rfl⟩

theorem bank2_eq {v m : Nat} {i i' : Fin v} {j j' : Nat} {p p' : Bool}
    (hj : j < m+1) (hj' : j' < m+1)
    (h : 2*slot (m := m) i j + p.toNat = 2*slot (m := m) i' j' + p'.toNat) :
    i = i' ∧ j = j' ∧ p = p' := by
  have hp : p.toNat ≤ 1 := by cases p <;> decide
  have hp' : p'.toNat ≤ 1 := by cases p' <;> decide
  have he : slot (m := m) i j = slot (m := m) i' j' := by omega
  have hs := slot_inj hj hj' he
  refine ⟨hs.1,hs.2,?_⟩
  cases p <;> cases p' <;> simp_all

def Requested {v m : Nat} (X : Fin v → Bool) (bank : Fin 3) (j : Fin (N v m)) : Prop :=
  if bank.val = 0 then (v ≤ j.val ∧ j.val < Q v m) ∨
    ∃ h : Fin v, (X h = false ∧ j.val = h.val) ∨ (X h = true ∧ j.val = Q v m+h.val)
  else j.val < Q v m

def Covers {v m : Nat} (X : Fin v → Bool) (W : Finset (Trip v m)) : Prop :=
  W.card ≤ Q v m ∧ ∀ bank j, Requested X bank j ↔ ∃ t ∈ W, t bank = j

def Reads {v m : Nat} (W : Finset (Trip v m)) (i : Fin v) : Prop :=
  ∃ t ∈ W, (t 0).val = D v m + slot (m := m) i 0 ∧ (t 2).val = 2*slot (m := m) i 0

end PEqualNP.Outside.L_meta_61134.Core
