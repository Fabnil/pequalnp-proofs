namespace PEqualNP.Outside.L_meta_61135.Plan

open Compiler Inputs Core

variable {v m : Nat}
variable (f : (Fin v → Bool) → Fin v → Bool)

def signs : Set (Sig v) :=
  Set.range (fun i => bnt (raw i)) ∪ Set.range (fun i => bnt (assigned f i))

def withSigns : Set (Sig v) := basis f ∪ signs f

theorem signsPlan : Build (basis f) (signs f) (2*v) := by
  have a := finG (fun i : Fin v => bnt (raw i)) 1
    (fun i => notG (A := basis f) (Or.inl ⟨i,rfl⟩))
  have b := finG (fun i : Fin v => bnt (assigned f i)) 1
    (fun i => notG (A := basis f ∪ Set.range (fun i => bnt (raw i)))
      (Or.inl (Or.inr (Or.inl ⟨i,rfl⟩))))
  exact relax (seq a b) le_rfl le_rfl (by omega)

theorem raw_sign (i : Fin v) (b : Bool) : Tap.sel (raw i) b ∈ withSigns f := by
  cases b
  · exact Or.inr (Or.inl ⟨i,rfl⟩)
  · exact Or.inl (Or.inl ⟨i,rfl⟩)

theorem assigned_sign (i : Fin v) (b : Bool) : Tap.sel (assigned f i) b ∈ withSigns f := by
  cases b
  · exact Or.inr (Or.inr ⟨i,rfl⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨i,rfl⟩))

theorem constant_mem (b : Bool) : constSignal (v:=v) b ∈ withSigns f :=
  Or.inl (Or.inr (Or.inr ⟨b,rfl⟩))

theorem constant_sign (a b : Bool) : Tap.sel (constSignal a) b ∈ withSigns f := by
  cases b
  · exact constant_mem f (!a)
  · exact constant_mem f a

theorem lit_sign (L : Fin m → Fin v → Bool → Bool) (h : Fin m) (i : Fin v) (b : Bool) :
    Tap.sel (Model.lit L f h i) b ∈ withSigns f := by
  cases lo : L h i false <;> cases hi : L h i true
  · have eq : Model.lit L f h i = constSignal false := by
      funext X
      cases eqX : f X i <;> simp [Model.lit,constSignal,eqX,lo,hi]
    rw [eq]
    exact constant_sign f false b
  · have eq : Model.lit L f h i = assigned f i := by
      funext X
      cases eqX : f X i <;> simp [Model.lit,assigned,eqX,lo,hi]
    rw [eq]
    exact assigned_sign f i b
  · have eq : Model.lit L f h i = bnt (assigned f i) := by
      funext X
      cases eqX : f X i <;> simp [Model.lit,bnt,assigned,eqX,lo,hi]
    rw [eq]
    cases b
    · have double : Tap.sel (bnt (assigned f i)) false = assigned f i := by
        funext X
        simp [Tap.sel,bnt]
      rw [double]
      exact assigned_sign f i true
    · exact assigned_sign f i false
  · have eq : Model.lit L f h i = constSignal true := by
      funext X
      cases eqX : f X i <;> simp [Model.lit,constSignal,eqX,lo,hi]
    rw [eq]
    exact constant_sign f true b

def perClause (L : Fin m → Fin v → Bool → Bool) (h : Fin m) : Set (Sig v) :=
  {s | ∃ i : Fin v, s = Scan.prefixSignal (Model.lit L f h) i.val} ∪
  {s | ∃ i : Fin v, s = bnt (Scan.prefixSignal (Model.lit L f h) i.val)}

def scans (L : Fin m → Fin v → Bool → Bool) : Set (Sig v) := ⋃ h, perClause f L h

theorem scanPlan (L : Fin m → Fin v → Bool → Bool) :
    Build (withSigns f) (scans f L) (m*(2*v)) :=
  finSets (perClause f L) (2*v) (fun h =>
    Scan.plan (Model.lit L f h) (fun i => lit_sign f L h i true) (constant_mem f false))

variable {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}

def flags (hs : ∀ X, Sat U L X (f X)) : Set (Sig v) :=
  {s | ∃ t ∈ Board U L, s = Model.flag hs t}

theorem flagsPlan (hs : ∀ X, Sat U L X (f X)) :
    Build (withSigns f ∪ scans f L) (flags f hs) ((Board U L).card*2) := by
  classical
  let A := withSigns f ∪ scans f L
  let S := {t : Trip v m // t ∈ Board U L}
  let enum : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let output (i : Fin (Fintype.card S)) := Model.flag hs (enum i).val
  have hOne (i : Fin (Fintype.card S)) : Build A {output i} 2 := by
    apply Tap.one hs (A := A) ?_ ?_ ?_ ?_ ?_ (enum i).val (enum i).property
    · intro j b
      exact Or.inl (raw_sign f j b)
    · intro j b
      exact Or.inl (assigned_sign f j b)
    · intro h j
      exact Or.inr (Set.mem_iUnion.mpr ⟨h, Or.inl ⟨j,rfl⟩⟩)
    · intro h j
      exact Or.inr (Set.mem_iUnion.mpr ⟨h, Or.inr ⟨j,rfl⟩⟩)
    · intro h j b
      exact Or.inl (lit_sign f L h j b)
  refine relax (finG output 2 hOne) le_rfl ?_ ?_
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨i,hi⟩ := enum.surjective ⟨t,ht⟩
    exact ⟨i,by simp only [output,hi]⟩
  · change Fintype.card {t : Trip v m // t ∈ Board U L}*2 ≤ _
    rw [Fintype.card_coe]

theorem full (hv : 0 < v) (hs : ∀ X, Sat U L X (f X)) :
    Build (basis f) (flags f hs) (32*(D v m+1)) := by
  have prebuilt :=  seq (signsPlan f) (scanPlan f L)
  have last := relax (flagsPlan f hs)
    (show withSigns f ∪ scans f L ⊆ basis f ∪ (signs f ∪ scans f L) by
      rw [withSigns,Set.union_assoc]) le_rfl le_rfl
  refine relax (seq prebuilt last) le_rfl Set.subset_union_right ?_
  have bd := Budget.card_bound v m hv U L
  change (Board U L).card ≤ 6*D v m at bd
  have costs : 2*v + m*(2*v) = 2*D v m := by unfold D; ring
  rw [costs]
  omega

end PEqualNP.Outside.L_meta_61135.Plan
