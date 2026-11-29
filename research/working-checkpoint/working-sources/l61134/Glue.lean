import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61134.Core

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

theorem decode {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
    {X Y : Fin v → Bool} {W : Finset (Trip v m)} (hv : 0 < v) (sol : Solves U L X Y W) :
    Sat U L X Y ∧ ∃ f : Fin m → Fin v → Fin v, (∀ h, Function.Injective (f h)) ∧
      (∀ h i, Clause.Allowed (fun l => L h l (Y l)) i (f h i).val) ∧
      W = Construction.witness X Y f := by
  have shape (t : Trip v m) (ht : t ∈ W) : Shaped U L t := mem_board.mp (sol.1.1 ht)
  have cs := cycles sol.1.2 sol.2 (by
    intro t ht
    rcases shape t ht with hc | ⟨i,z,y,_,he⟩ | ⟨h,i,a,y,_,he⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨i,z,y,he⟩)
    · exact Or.inr (Or.inr ⟨h,i,a,y,he⟩))
  obtain ⟨pin,hp,f,inj,ok,hcl⟩ :=
    chooseFills sol.1.2 (cover_inj sol.1.2 0) (cover_inj sol.1.2 1) cs shape
  refine ⟨⟨pin,fun h => Clause.satisfies hv _ (f h) (inj h) (ok h)⟩,f,inj,ok,?_⟩
  have covers : Covers X (Construction.witness X Y f) :=
    ⟨Construction.card_witness X Y f, Construction.cover X Y f inj⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    rcases (Construction.mem_witness_iff X Y f).mp ht with
      ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨h,i,rfl⟩
    · exact cs i j
    · exact hp i
    · exact hcl h i
  · rw [cover_card sol.1.2, cover_card covers]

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

theorem count_solutions {v m : Nat} (hv : 0 < v) (U : Finset (Fin v))
    (L : Fin m → Fin v → Bool → Bool) (X Y : Fin v → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ((Board U L).powerset.filter (RawSolves U L X Y)).card = if Sat U L X Y then 1 else 0 := by
  classical
  have memf (W : Finset (Trip v m)) :
      W ∈ ((Board U L).powerset.filter (RawSolves U L X Y)) ↔ Solves U L X Y W := by
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _),Finset.mem_powerset, raw_iff]
    exact ⟨And.right, fun sol => ⟨sol.1.1,sol⟩⟩
  by_cases hs : Sat U L X Y
  · rw [ite_eq_left hs, Finset.card_eq_one]
    have choices (h : Fin m) : ∃ f : Fin v → Fin v,
        (Function.Injective f ∧ ∀ i, Clause.Allowed (fun l => L h l (Y l)) i (f i).val) ∧
        ∀ g : Fin v → Fin v,
          (Function.Injective g ∧ ∀ i, Clause.Allowed (fun l => L h l (Y l)) i (g i).val) → g = f :=
      Clause.exists_unique hv _ (hs.2 h)
    choose f hf using choices
    refine ⟨Construction.witness X Y f,?_⟩
    ext W
    rw [memf,Finset.mem_singleton]
    constructor
    · intro sol
      obtain ⟨_,g,inj,ok,eq⟩ := decode hv sol
      have same : g = f := funext fun h => (hf h).2 (g h) ⟨inj h, ok h⟩
      simpa only [same] using eq
    · rintro rfl
      exact witness_solves hs.1 (fun h => (hf h).1.1) (fun h => (hf h).1.2)
  · rw [ite_eq_right hs, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro W hw
    exact hs (decode hv ((memf W).mp hw)).1

end PEqualNP.Outside.L_meta_61134.Core
