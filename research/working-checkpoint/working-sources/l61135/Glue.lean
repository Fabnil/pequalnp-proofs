
namespace PEqualNP.Outside.L_meta_61135.Core

open Finset

noncomputable def Board {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool) :
    Finset (Trip v m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (Listed U L)

theorem mem_board {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    {t : Trip v m} : t ∈ Board U L ↔ Shaped U L t := by
  unfold Board
  simp only [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_univ, true_and]
  exact listed_iff U L t

def Sat {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (X Y : Fin v → Bool) : Prop :=
  (∀ i ∈ U, Y i = X i) ∧ ∀ h, ∃ i, L h i (Y i) = true

def Solves {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (X Y : Fin v → Bool) (W : Finset (Trip v m)) : Prop :=
  (W ⊆ Board U L ∧ Covers X W) ∧ ∀ i, Y i = true ↔ Reads W i

theorem witness_solves {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    {X Y : Fin v → Bool} (pin : ∀ i ∈ U, Y i = X i) {f : Fin m → Fin v → Fin v}
    (inj : ∀ h, Function.Injective (f h))
    (ok : ∀ h i, Clause.Allowed (fun j => L h j (Y j)) i (f h i).val) :
    Solves U L X Y (Construction.witness X Y f) := by
  have covers : Covers X (Construction.witness X Y f) :=
    ⟨Construction.card_witness X Y f, Construction.cover X Y f inj⟩
  refine ⟨⟨?_,covers⟩,?_⟩
  · intro t ht
    apply mem_board.mpr
    rcases (Construction.mem_witness_iff X Y f).mp ht with
      ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨h,i,rfl⟩
    · exact Or.inl ⟨i,j,Y i,rfl⟩
    · exact Or.inr (Or.inl ⟨i,X i,Y i,pin i,rfl⟩)
    · have allowed :
          Clause.Allowed (fun _ => L h i (Y i)) i (f h i).val := ok h i
      exact Or.inr (Or.inr ⟨h,i,f h i,Y i,allowed,rfl⟩)
  · intro i
    constructor
    · intro hi
      exact ⟨cyc i (0 : Fin (m+1)) (Y i), Construction.cyc_mem X Y f i 0,
        (cyc_coords i (0 : Fin (m+1)) (Y i)).1,
        by rw [(cyc_coords i (0 : Fin (m+1)) (Y i)).2.2,hi]; rfl⟩
    · rintro ⟨t,ht,ha,hc⟩
      have he : t = cyc i (0 : Fin (m+1)) (Y i) :=
        cover_inj covers 0 ht (Construction.cyc_mem X Y f i 0)
          (Fin.ext (ha.trans (cyc_coords i (0 : Fin (m+1)) (Y i)).1.symm))
      rw [he,(cyc_coords i (0 : Fin (m+1)) (Y i)).2.2] at hc
      cases hb : Y i
      · simp only [hb, Bool.not_false, Bool.toNat_true] at hc
        omega
      · rfl

noncomputable def Menu {v m : Nat} (X : Fin v → Bool) (bank : Fin 3) :
    Finset (Fin (N v m)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun j =>
    if bank.val = 0 then (v ≤ j.val ∧ j.val < Q v m) ∨
      ∃ h : Fin v, (X h = false ∧ j.val = h.val) ∨ (X h = true ∧ j.val = Q v m+h.val)
    else j.val < Q v m)

theorem mem_menu {v m : Nat} {X : Fin v → Bool} {bank : Fin 3} {j : Fin (N v m)} :
    j ∈ Menu X bank ↔ Requested X bank j := by
  unfold Menu
  simp only [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_univ, true_and]
  by_cases hb : bank.val = 0 <;> simp only [Requested, hb, ite_true, ite_false]

def RawSolves {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (X Y : Fin v → Bool) (W : Finset (Trip v m)) : Prop :=
  (W ⊆ Board U L ∧ W.card ≤ Q v m ∧
    ∀ bank j, j ∈ Menu X bank ↔ ∃ t ∈ W, t bank = j) ∧
    ∀ i, Y i = true ↔ Reads W i

theorem raw_iff {v m : Nat} (U : Finset (Fin v)) (L : Fin m → Fin v → Bool → Bool)
    (X Y : Fin v → Bool) (W : Finset (Trip v m)) :
    RawSolves U L X Y W ↔ Solves U L X Y W := by
  simp only [RawSolves, Solves, Covers, mem_menu]

end PEqualNP.Outside.L_meta_61135.Core
