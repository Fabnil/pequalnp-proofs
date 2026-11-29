import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61135.Tap

open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Core

def sel {v : Nat} (u : Sig v) (b : Bool) : Sig v := if b then u else bnt u

private theorem sel_true {v : Nat} (u : Sig v) (b : Bool) (X : Fin v → Bool) :
    sel u b X = true ↔ b = u X := by
  cases b <;> cases hu : u X <;> simp [sel,bnt,hu]

private theorem eq_bool {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem pref_neg_true {v k : Nat} (L : Fin k → Sig v) (n : Nat) (X : Fin v → Bool) :
    bnt (Scan.prefixSignal L n) X = true ↔ ∀ i : Fin k, i.val < n → L i X = false := by
  change (!Scan.prefixSignal L n X) = true ↔ _
  rw [Bool.not_eq_true']
  constructor
  · intro hf i hi
    cases hit : L i X with
    | false => rfl
    | true =>
        have ht := (Scan.prefix_true L n X).mpr ⟨i,hi,hit⟩
        rw [hf] at ht
        contradiction
  · intro hf
    cases hp : Scan.prefixSignal L n X with
    | false => rfl
    | true =>
        obtain ⟨i,hi,hit⟩ := (Scan.prefix_true L n X).mp hp
        rw [hf i hi] at hit
        contradiction

private theorem position_iff {v : Nat} {a b : Fin v} {r : Nat} (ha : a.val = r) :
    a = b ↔ b.val = r := by
  constructor
  · rintro rfl
    exact ha
  · intro hb
    exact Fin.ext (ha.trans hb.symm)

private theorem idle_two {v : Nat} {A : Set (Sig v)} {u : Sig v} (hu : u ∈ A) :
    Build A {u} 2 :=
  relax (idle (Set.singleton_subset_iff.mpr hu)) le_rfl le_rfl (by decide)

private theorem and_two {v : Nat} {A : Set (Sig v)} {u w : Sig v}
    (hu : u ∈ A) (hw : w ∈ A) : Build A {ban u w} 2 :=
  relax (andG hu hw) le_rfl le_rfl (by decide)

private theorem and_three {v : Nat} {A : Set (Sig v)} {u w z : Sig v}
    (hu : u ∈ A) (hw : w ∈ A) (hz : z ∈ A) : Build A {ban u (ban w z)} 2 := by
  have inner := andG hw hz
  have outer := andG (A := A ∪ {ban w z}) (Or.inl hu) (Or.inr rfl)
  exact relax (seq inner outer) le_rfl (Set.singleton_subset_iff.mpr (Or.inr rfl)) le_rfl

variable {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
variable {f : (Fin v → Bool) → Fin v → Bool}

private theorem clause_flag (hs : ∀ X, Sat U L X (f X))
    (h : Fin m) (i a : Fin v) (y : Bool) (guard : Sig v)
    (ok : ∀ X, a = Model.loc hs X h i ↔ guard X = true) :
    Model.flag hs (clauseTrip h i a y) = ban (sel (fun X => f X i) y) guard := by
  funext X
  apply eq_bool
  simp only [Model.flag_true, Model.mem_clause, ban, Bool.and_eq_true, sel_true, ok]

theorem one (hs : ∀ X, Sat U L X (f X)) {A : Set (Sig v)}
    (hx : ∀ (i : Fin v) b, sel (fun X => X i) b ∈ A)
    (hy : ∀ (i : Fin v) b, sel (fun X => f X i) b ∈ A)
    (hp : ∀ (h : Fin m) (i : Fin v), Scan.prefixSignal (Model.lit L f h) i.val ∈ A)
    (hnp : ∀ (h : Fin m) (i : Fin v), bnt (Scan.prefixSignal (Model.lit L f h) i.val) ∈ A)
    (hl : ∀ (h : Fin m) (i : Fin v) b, sel (Model.lit L f h i) b ∈ A)
    (t : Trip v m) (ht : t ∈ Board U L) : Build A {Model.flag hs t} 2 := by
  rcases mem_board.mp ht with ⟨i,j,p,rfl⟩ | ⟨i,z,y,_,rfl⟩ | ⟨h,i,a,y,allowed,rfl⟩
  · have he : Model.flag hs (cyc i j p) = sel (fun X => f X i) p := by
      funext X
      apply eq_bool
      rw [Model.flag_true, Model.mem_cycle, sel_true]
    rw [he]
    exact idle_two (hy i p)
  · have he : Model.flag hs (pinTrip (m := m) i z y) =
        ban (sel (fun X => X i) z) (sel (fun X => f X i) y) := by
      funext X
      apply eq_bool
      simp only [Model.flag_true, Model.mem_pin, ban, Bool.and_eq_true, sel_true]
    rw [he]
    exact and_two (hx i z) (hy i y)
  · let p := Scan.prefixSignal (Model.lit L f h) i.val
    let u := Model.lit L f h i
    rcases allowed with ⟨atRoot,_⟩ | ⟨_,atNext,_⟩ | ⟨positive,atSelf⟩
    · have hguard : ∀ X, a = Model.loc hs X h i ↔ ban (bnt p) u X = true := by
        intro X
        rw [position_iff atRoot, Model.loc, Clause.loc_zero_iff]
        simp only [ban, Bool.and_eq_true, p, pref_neg_true, u, Model.lit]
      rw [clause_flag hs h i a y _ hguard]
      exact and_three (hy i y) (hnp h i) (hl h i true)
    · have hguard : ∀ X, a = Model.loc hs X h i ↔ ban (bnt p) (bnt u) X = true := by
        intro X
        rw [position_iff atNext, Model.loc, Clause.loc_succ_iff]
        simp only [ban, Bool.and_eq_true, p, pref_neg_true]
        simp only [u, bnt, Bool.not_eq_true', Model.lit]
      rw [clause_flag hs h i a y _ hguard]
      exact and_three (hy i y) (hnp h i) (hl h i false)
    · have hguard : ∀ X, a = Model.loc hs X h i ↔ p X = true := by
        intro X
        rw [position_iff atSelf, Model.loc, Clause.loc_self_iff _ _ positive]
        exact (Scan.prefix_true (Model.lit L f h) i.val X).symm
      rw [clause_flag hs h i a y _ hguard]
      exact and_two (hy i y) (hp h i)

end PEqualNP.Outside.L_meta_61135.Tap
