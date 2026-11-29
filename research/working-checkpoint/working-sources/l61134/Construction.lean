import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61134.Construction

open PEqualNP.Outside.L_meta_61134.Core

variable {v m : Nat} (X Y : Fin v → Bool) (f : Fin m → Fin v → Fin v)

def fill (i : Fin v) (j : Fin (m+1)) : Trip v m :=
  Fin.cases (pinTrip (m := m) i (X i) (Y i))
    (fun h => clauseTrip h i (f h i) (Y i)) j

def layout : Slot v m × Bool → Trip v m
  | ((i,j), true) => cyc i j (Y i)
  | ((i,j), false) => fill X Y f i j

def witness : Finset (Trip v m) := Finset.univ.image (layout X Y f)

theorem cyc_mem (i : Fin v) (j : Fin (m+1)) : cyc i j (Y i) ∈ witness X Y f :=
  Finset.mem_image.mpr ⟨((i,j), true), Finset.mem_univ _, rfl⟩

theorem fill_mem (i : Fin v) (j : Fin (m+1)) : fill X Y f i j ∈ witness X Y f :=
  Finset.mem_image.mpr ⟨((i,j), false), Finset.mem_univ _, rfl⟩

theorem pin_mem (i : Fin v) : pinTrip (m := m) i (X i) (Y i) ∈ witness X Y f := by
  simpa [fill] using fill_mem X Y f i 0

theorem clause_mem (h : Fin m) (i : Fin v) :
    clauseTrip h i (f h i) (Y i) ∈ witness X Y f := by
  simpa [fill, clauseSlot] using fill_mem X Y f i (clauseSlot h)

theorem mem_witness_iff {t : Trip v m} : t ∈ witness X Y f ↔
    (∃ i j, t = cyc i j (Y i)) ∨
    (∃ i, t = pinTrip (m := m) i (X i) (Y i)) ∨
    (∃ h i, t = clauseTrip h i (f h i) (Y i)) := by
  constructor
  · intro ht
    obtain ⟨⟨⟨i,j⟩, b⟩, _, rfl⟩ := Finset.mem_image.mp ht
    cases b
    · refine Fin.cases ?_ (fun h => ?_) j
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr ⟨h, i, rfl⟩)
    · exact Or.inl ⟨i, j, rfl⟩
  · rintro (⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨h,i,rfl⟩)
    · exact cyc_mem X Y f i j
    · exact pin_mem X Y f i
    · exact clause_mem X Y f h i

theorem card_witness : (witness X Y f).card ≤ Q v m := by
  calc
    _ ≤ (Finset.univ : Finset (Slot v m × Bool)).card := Finset.card_image_le
    _ = _ := by
      simp [Slot, Q, D, Fintype.card_prod]
      ring

private theorem fill_third (i : Fin v) (j : Fin (m+1)) :
    (fill X Y f i j 2).val = 2 * slot (m := m) i j.val + (Y i).toNat := by
  refine Fin.cases ?_ (fun h => ?_) j
  · simpa [fill] using (pin_coords (m := m) i (X i) (Y i)).2.2
  · simpa [fill, clauseSlot] using (clause_coords h i (f h i) (Y i)).2.2

private theorem low_cover (inj : ∀ h, Function.Injective (f h))
    (j : Fin (m+1)) (i : Fin v) : ∃ t ∈ witness X Y f,
    (t 1).val = low j i ∧ (j ≠ 0 → (t 0).val = low j i) := by
  refine Fin.cases ?_ (fun h => ?_) j
  · refine ⟨pinTrip (m := m) i (X i) (Y i), pin_mem X Y f i, ?_, fun h => (h rfl).elim⟩
    simpa [low] using (pin_coords (m := m) i (X i) (Y i)).2.1
  · obtain ⟨a, ha⟩ := Finite.surjective_of_injective (inj h) i
    obtain ⟨h0, h1, _⟩ := clause_coords h a (f h a) (Y a)
    exact ⟨clauseTrip h a (f h a) (Y a), clause_mem X Y f h a,
      by simpa [clauseSlot, ha] using h1,
      fun _ => by simpa [clauseSlot, ha] using h0⟩

private theorem stage_surj (p : Bool) :
    Function.Surjective (fun j : Fin (m+1) => if p then j else next j) := by
  apply Finite.surjective_of_injective
  intro j k eq
  apply Cycle.injective_choice m p
  cases p <;> simpa [next] using congrArg Fin.val eq

private theorem le_D : v ≤ D v m := by
  have h := Nat.mul_le_mul_left v (show 1 ≤ m+1 by omega)
  simpa using h

private theorem sound {t : Trip v m} (ht : t ∈ witness X Y f) (bank : Fin 3) :
    Requested X bank (t bank) := by
  rcases (mem_witness_iff X Y f).mp ht with ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨h,i,rfl⟩
  · obtain ⟨h0,h1,h2⟩ := cyc_coords i j (Y i)
    have hD := le_D (v := v) (m := m)
    have first := slot_lt i j.val j.isLt
    have second := slot_lt i (if Y i then j else next j).val (if Y i then j else next j).isLt
    fin_cases bank
    · apply Or.inl
      change v ≤ (cyc i j (Y i) 0).val ∧ (cyc i j (Y i) 0).val < 2 * D v m
      rw [h0]
      omega
    · change (cyc i j (Y i) 1).val < 2 * D v m
      rw [h1]
      omega
    · change (cyc i j (Y i) 2).val < 2 * D v m
      rw [h2]
      have bit : (!(Y i)).toNat ≤ 1 := by cases Y i <;> decide
      omega
  · obtain ⟨h0,h1,h2⟩ := pin_coords (m := m) i (X i) (Y i)
    fin_cases bank
    · apply Or.inr
      refine ⟨i, ?_⟩
      cases xi : X i with
      | false => exact Or.inl ⟨rfl, by simpa [xi, pinVal] using h0⟩
      | true => exact Or.inr ⟨rfl, by simpa [xi, pinVal] using h0⟩
    · change (pinTrip (m := m) i (X i) (Y i) 1).val < 2 * D v m
      rw [h1]
      have := front_lt (m := m) i
      omega
    · change (pinTrip (m := m) i (X i) (Y i) 2).val < 2 * D v m
      rw [h2]
      have hslot := slot_lt i 0 (Nat.succ_pos m)
      have bit : (Y i).toNat ≤ 1 := by cases Y i <;> decide
      omega
  · obtain ⟨h0,h1,h2⟩ := clause_coords h i (f h i) (Y i)
    have hlow := low_lt (clauseSlot h) (f h i)
    fin_cases bank
    · apply Or.inl
      change v ≤ (clauseTrip h i (f h i) (Y i) 0).val ∧
        (clauseTrip h i (f h i) (Y i) 0).val < 2 * D v m
      rw [h0]
      refine ⟨?_, by omega⟩
      rw [clause_low]
      omega
    · change (clauseTrip h i (f h i) (Y i) 1).val < 2 * D v m
      rw [h1]
      omega
    · change (clauseTrip h i (f h i) (Y i) 2).val < 2 * D v m
      rw [h2]
      have hslot := slot_lt i (h.val+1) (Nat.succ_lt_succ h.isLt)
      have bit : (Y i).toNat ≤ 1 := by cases Y i <;> decide
      omega

private theorem complete (inj : ∀ h, Function.Injective (f h))
    (bank : Fin 3) (k : Fin (N v m)) (hk : Requested X bank k) :
    ∃ t ∈ witness X Y f, t bank = k := by
  fin_cases bank
  · change (_ ∧ _) ∨ ∃ h, (_ ∧ _) ∨ (_ ∧ _) at hk
    rcases hk with ⟨hle, hq⟩ | ⟨i, hi⟩
    · change k.val < 2 * D v m at hq
      by_cases hD : k.val < D v m
      · obtain ⟨j,i,hji⟩ := low_surj k.val hD
        have nz : j ≠ 0 := by
          rintro rfl
          simp [low] at hji
          have := i.isLt
          omega
        obtain ⟨t,ht,_,h0⟩ := low_cover X Y f inj j i
        exact ⟨t,ht,Fin.ext ((h0 nz).trans hji)⟩
      · obtain ⟨i,j,hij⟩ := slot_surj (k.val-D v m) (by omega : k.val-D v m < D v m)
        refine ⟨cyc i j (Y i), cyc_mem X Y f i j, Fin.ext ?_⟩
        change (cyc i j (Y i) 0).val = k.val
        have := (cyc_coords i j (Y i)).1
        omega
    · refine ⟨pinTrip (m := m) i (X i) (Y i), pin_mem X Y f i, Fin.ext ?_⟩
      rcases hi with ⟨bit,h⟩ | ⟨bit,h⟩ <;>
        simpa [pinVal, bit, ← h] using (pin_coords (m := m) i (X i) (Y i)).1
  · change k.val < 2 * D v m at hk
    by_cases hD : k.val < D v m
    · obtain ⟨j,i,hji⟩ := low_surj k.val hD
      obtain ⟨t,ht,h1,_⟩ := low_cover X Y f inj j i
      exact ⟨t,ht,Fin.ext (h1.trans hji)⟩
    · obtain ⟨i,j,hij⟩ := slot_surj (k.val-D v m) (by omega : k.val-D v m < D v m)
      obtain ⟨a,ha⟩ := stage_surj (m := m) (Y i) j
      refine ⟨cyc i a (Y i), cyc_mem X Y f i a, Fin.ext ?_⟩
      change (cyc i a (Y i) 1).val = k.val
      have h1 := (cyc_coords i a (Y i)).2.1
      change (if Y i then a else next a) = j at ha
      rw [ha] at h1
      omega
  · change k.val < 2 * D v m at hk
    obtain ⟨i,j,hij⟩ := slot_surj (k.val/2) (by omega : k.val/2 < D v m)
    by_cases he : k.val = 2 * slot (m := m) i j.val + (Y i).toNat
    · exact ⟨fill X Y f i j, fill_mem X Y f i j,
        Fin.ext ((fill_third X Y f i j).trans he.symm)⟩
    · refine ⟨cyc i j (Y i), cyc_mem X Y f i j, Fin.ext ?_⟩
      change (cyc i j (Y i) 2).val = k.val
      have h2 := (cyc_coords i j (Y i)).2.2
      rw [h2]
      cases yi : Y i <;> simp [yi] at he ⊢ <;> omega

theorem cover (inj : ∀ h, Function.Injective (f h)) : ∀ bank k,
    Requested X bank k ↔ ∃ t ∈ witness X Y f, t bank = k := by
  intro bank k
  constructor
  · exact complete X Y f inj bank k
  · rintro ⟨t,ht,rfl⟩
    exact sound X Y f ht bank

end PEqualNP.Outside.L_meta_61134.Construction
