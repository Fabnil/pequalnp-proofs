import GirthIndex
import GirthValidity

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples
open PEqualNP.Outside.L_meta_61145
open PEqualNP.SparseDegree (width count enum E menu fromIndex toIndex
  mem_fromIndex mem_toIndex from_to to_from old_iff pick pick_true FlagCircuit)
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible BitCircuit)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

variable {h s v m : Nat} {len : Fin m → Nat}

noncomputable def girthBoard (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) : Finset (Fin 3 → Nat) :=
  boardOf (encodeEmb (E := E U F) hs K)

def GirthCover (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (X : Fin v → Bool)
    (W : Finset (Fin 3 → Nat)) : Prop :=
  W ⊆ girthBoard hs K U F ∧ BoardValid (3*s*count U F) (menu (len := len) X) W

noncomputable def bitIndex (U : Finset (Fin v)) (F : Formula v m len)
    (i : Fin v) : Fin (count U F) :=
  (enum U F).symm ⟨cycleTrip F (.inl i) true,mem_board.mpr (Or.inl ⟨.inl i,true,rfl⟩)⟩

noncomputable def bitTriple (U : Finset (Fin v)) (F : Formula v m len)
    (i : Fin v) : Fin 3 → Nat :=
  diagonal (width v len) (bitIndex U F i)

theorem bitTriple_mem (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (i : Fin v) :
    bitTriple U F i ∈ girthBoard hs K U F :=
  Finset.mem_map.mpr ⟨Sum.inr (bitIndex U F i),Finset.mem_univ _,rfl⟩

def GirthSolves (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (X Y : Fin v → Bool)
    (W : Finset (Fin 3 → Nat)) : Prop :=
  GirthCover hs K U F X W ∧ ∀ i, Y i = true ↔ bitTriple U F i ∈ W

noncomputable def decoded (U : Finset (Fin v)) (F : Formula v m len)
    (W : Finset (Fin 3 → Nat)) : Finset (PEqualNP.SparseTriples.Triple v len) :=
  fromIndex U F (readBoard (width v len) (count U F) W)

theorem bitTriple_mem_iff {U : Finset (Fin v)} {F : Formula v m len}
    (W : Finset (Fin 3 → Nat)) (i : Fin v) :
    bitTriple U F i ∈ W ↔ cycleTrip F (.inl i) true ∈ decoded U F W := by
  classical
  unfold decoded
  rw [mem_fromIndex]
  have bit : (enum U F (bitIndex U F i)).val = cycleTrip F (.inl i) true := by
    simp [bitIndex]
  rw [← bit]
  have one (r : Fin (count U F)) :
      (enum U F r).val = (enum U F (bitIndex U F i)).val ↔ r = bitIndex U F i :=
    ⟨fun e => (enum U F).injective (Subtype.ext e),fun e => congrArg (fun a => (enum U F a).val) e⟩
  simp only [one,exists_eq_right,readBoard,Finset.mem_filter,Finset.mem_univ,true_and,
    bitTriple]
  rfl

theorem girth_cover_read {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {X : Fin v → Bool}
    {W : Finset (Fin 3 → Nat)} (ok : GirthCover hs K U F X W) :
    Old (E U F) (menu X) (readBoard (width v len) (count U F) W) ∧
    W.card = 3*s*count U F+(readBoard (width v len) (count U F) W).card :=
  (all_covers (concreteCover (E := E U F) hs K) hs (fun _ => rfl) (menu X)).2 W ok.1 ok.2

theorem girth_decodes {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    {W : Finset (Fin 3 → Nat)} (ok : GirthSolves hs K U F X Y W) :
    Solves U F X Y (decoded U F W) := by
  refine ⟨?_,(old_iff U F X _).mp (girth_cover_read ok.1).1,fun i =>
    (ok.2 i).trans (bitTriple_mem_iff W i)⟩
  intro t ht
  obtain ⟨r,_,rfl⟩ := (mem_fromIndex U F).mp ht
  exact (enum U F r).property

theorem girth_assignment {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    {W : Finset (Fin 3 → Nat)} (ok : GirthSolves hs K U F X Y W) :
    Satisfies U F X Y :=
  solves_requires_sat (girth_decodes ok)

theorem lift_girth_solution (hs : 0 < s) (K : Switch h s)
    {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    {W : Finset (PEqualNP.SparseTriples.Triple v len)} (ok : Solves U F X Y W) :
    ∃! W', GirthCover hs K U F X W' ∧
      readBoard (width v len) (count U F) W' = toIndex U F W := by
  have old : Old (E U F) (menu X) (toIndex U F W) := by
    apply (old_iff U F X _).mpr
    rw [from_to U F W ok.1]
    exact ok.2.1
  obtain ⟨W',valid,one⟩ :=
    (all_covers (concreteCover (E := E U F) hs K) hs (fun _ => rfl) (menu X)).1 _ old
  exact ⟨W',⟨⟨valid.1,valid.2.1⟩,valid.2.2⟩,fun Z good =>
    one Z ⟨good.1.1,good.1.2,good.2⟩⟩

theorem unique_girth_solution (hs : 0 < s) (K : Switch h s)
    {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) : ∃! W, GirthSolves hs K U F X Y W := by
  have ok := selected_solves F sat
  obtain ⟨W,hw,one⟩ := lift_girth_solution hs K ok
  refine ⟨W,⟨hw.1,fun i => ?_⟩,fun W' good => ?_⟩
  · rw [bitTriple_mem_iff,decoded,hw.2,from_to U F _ ok.1]
    exact ok.2.2 i
  · apply one W'
    refine ⟨good.1,?_⟩
    have eq := (solves_iff_selected sat _).mp (girth_decodes good)
    rw [← eq,decoded,to_from]

theorem girth_solution_count (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (X Y : Fin v → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ((girthBoard hs K U F).powerset.filter (GirthSolves hs K U F X Y)).card =
      if Satisfies U F X Y then 1 else 0 := by
  classical
  by_cases sat : Satisfies U F X Y
  · obtain ⟨W,ok,one⟩ := unique_girth_solution hs K sat
    have eq : ((girthBoard hs K U F).powerset.filter (GirthSolves hs K U F X Y)) = {W} := by
      ext Z
      simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_singleton]
      exact ⟨fun z => one Z z.2,fun e => e.symm ▸ ⟨ok.1.1,ok⟩⟩
    rw [eq,Finset.card_singleton,ite_eq_left sat]
  · have eq : ((girthBoard hs K U F).powerset.filter (GirthSolves hs K U F X Y)) = ∅ := by
      ext Z
      simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
      exact fun z => sat (girth_assignment z.2)
    rw [eq,Finset.card_empty,ite_eq_right sat]

theorem unique_girth_cover (hs : 0 < s) (K : Switch h s)
    {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    (sat : Satisfies U F X Y) (unique : ∀ Z, Satisfies U F X Z → Z = Y) :
    ∃! W, GirthCover hs K U F X W := by
  obtain ⟨W,ok,one⟩ := unique_girth_solution hs K sat
  refine ⟨W,ok.1,fun Z good => ?_⟩
  let decode (i : Fin v) : Bool := @decide (bitTriple U F i ∈ Z) (Classical.propDecidable _)
  have hZ : GirthSolves hs K U F X decode Z :=
    ⟨good,fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)⟩
  exact one Z ((unique decode (girth_assignment hZ)) ▸ hZ)

end PEqualNP.SparseGirth
