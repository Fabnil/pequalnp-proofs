import PinnedTransfer

namespace PEqualNP.MonotoneMatching

open PEqualNP.SparseGirth
open PEqualNP.SparseTriples (Formula Satisfies slots cycleTrip)
open PEqualNP.SparseDegree (width count E menu enum)
open PEqualNP.Outside.L_meta_61145 (Triple Switch NoShort IsActive BoardValid diagonal)

variable {v m h s : Nat} {len : Fin m → Nat}

/-- Discard triples meeting a vertex outside the fixed demand. -/
noncomputable def trimBoard (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (X : Fin v → Bool) : Finset Triple := by
  classical
  exact (girthBoard hs K U F).filter
    (fun t => ∀ i, IsActive (3*s*count U F) (menu (len := len) X) i (t i))

theorem trim_subset (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (X : Fin v → Bool) :
    trimBoard hs K U F X ⊆ girthBoard hs K U F := by
  classical
  exact Finset.filter_subset _ _

theorem covering_trimmed {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {X : Fin v → Bool}
    {W : Finset Triple} (ok : GirthCover hs K U F X W) :
    W ⊆ trimBoard hs K U F X := by
  classical
  intro t ht
  apply Finset.mem_filter.mpr
  refine ⟨ok.1 ht,fun i => ?_⟩
  by_contra inactive
  have card := ok.2 i (t i)
  rw [ite_eq_right inactive] at card
  let fiber := @Finset.filter Triple (fun t' => t' i = t i)
    (fun _ => Classical.propDecidable _) W
  have member : t ∈ fiber := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
    ⟨ht,rfl⟩
  have positive : 0 < fiber.card := Finset.card_pos.mpr ⟨t,member⟩
  change fiber.card = 0 at card
  omega

theorem bitTriple_trimmed (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (X : Fin v → Bool) (i : Fin v) :
    bitTriple U F i ∈ trimBoard hs K U F X := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨bitTriple_mem hs K U F i,fun bank => Or.inr ⟨by simp [bitTriple,diagonal],?_⟩⟩
  change width v len + (bitIndex U F i).val < width v len + 3*s*count U F
  have scale : count U F ≤ (3*s)*count U F := by
    simpa using Nat.mul_le_mul_right (count U F) (show 1 ≤ 3*s by omega)
  exact Nat.add_lt_add_left ((bitIndex U F i).isLt.trans_le scale) _

theorem bitTriple_injective (U : Finset (Fin v)) (F : Formula v m len) :
    Function.Injective (bitTriple U F) := by
  intro i j eq
  have label := congrFun eq (0 : Fin 3)
  change width v len + (bitIndex U F i).val = width v len + (bitIndex U F j).val at label
  have rt : bitIndex U F i = bitIndex U F j := Fin.ext (Nat.add_left_cancel label)
  have ct := congrArg (fun r => (enum U F r).val) rt
  have bits : cycleTrip F (.inl i) true = cycleTrip F (.inl j) true := by
    simpa [bitIndex] using ct
  have left := congrArg Prod.fst bits
  simpa [cycleTrip] using left

theorem trimmed_geometry (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (X : Fin v → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (trimBoard hs K U F X).card ≤ 6*(6*s+1)*slots v len ∧
    NoShort h (trimBoard hs K U F X) ∧
    ∀ i j, ((trimBoard hs K U F X).filter (fun t => t i=j)).card ≤ 3 := by
  classical
  obtain ⟨size,long,_,degree⟩ := sparse_girth_geometry hs K U F
  have sub := trim_subset hs K U F X
  refine ⟨(Finset.card_le_card sub).trans size,?_,fun i j => ?_⟩
  · intro l hl bad
    obtain ⟨e,a,ei,ai,inc⟩ := bad
    exact long l hl ⟨e,a,ei,ai,fun r => ⟨sub (inc r).1,(inc r).2⟩⟩
  · apply (Finset.card_le_card ?_).trans (degree i j)
    intro t ht
    obtain ⟨onBoard,hit⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp ht
    exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨sub onBoard,hit⟩

/-- If an input permission is false, its designated triple is unavailable. -/
noncomputable def restrictBoard {α : Type*} (B : Finset Triple) (mark : α → Triple)
    (A : α → Bool) : Finset Triple := by
  classical
  exact B.filter (fun t => ∀ a, t = mark a → A a = true)

theorem mem_restrictBoard {α : Type*} {B : Finset Triple} {mark : α → Triple}
    {A : α → Bool} {t : Triple} :
    t ∈ restrictBoard B mark A ↔ t ∈ B ∧ ∀ a, t = mark a → A a = true := by
  classical
  exact Finset.mem_filter

theorem restrictBoard_subset {α : Type*} (B : Finset Triple) (mark : α → Triple)
    (A : α → Bool) : restrictBoard B mark A ⊆ B :=
  fun _ ht => (mem_restrictBoard.mp ht).1

theorem restrictBoard_mono {α : Type*} {B : Finset Triple} {mark : α → Triple}
    {A A' : α → Bool} (mono : ∀ a, A a = true → A' a = true) :
    restrictBoard B mark A ⊆ restrictBoard B mark A' := by
  intro t ht
  obtain ⟨mem,permit⟩ := mem_restrictBoard.mp ht
  exact mem_restrictBoard.mpr ⟨mem,fun a eq => mono a (permit a eq)⟩

def RestrictedCover {α : Type*} (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (X : Fin v → Bool)
    (idx : α → Fin v) (A : α → Bool) (W : Finset Triple) : Prop :=
  W ⊆ restrictBoard (trimBoard hs K U F X) (bitTriple U F ∘ idx) A ∧
    BoardValid (3*s*count U F) (menu (len := len) X) W

noncomputable def readBits (U : Finset (Fin v)) (F : Formula v m len)
    (W : Finset Triple) (i : Fin v) : Bool :=
  @decide (bitTriple U F i ∈ W) (Classical.propDecidable _)

theorem readBits_true (U : Finset (Fin v)) (F : Formula v m len)
    (W : Finset Triple) (i : Fin v) : readBits U F W i = true ↔ bitTriple U F i ∈ W :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

theorem restricted_reads {α : Type*} {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {X : Fin v → Bool}
    {idx : α → Fin v} {A : α → Bool} {W : Finset Triple}
    (ok : RestrictedCover hs K U F X idx A W) :
    Satisfies U F X (readBits U F W) ∧
      ∀ a, readBits U F W (idx a) = true → A a = true := by
  have cov : GirthCover hs K U F X W :=
    ⟨(ok.1.trans (restrictBoard_subset _ _ _)).trans (trim_subset hs K U F X),ok.2⟩
  refine ⟨girth_assignment ⟨cov,readBits_true U F W⟩,fun a used => ?_⟩
  exact (mem_restrictBoard.mp (ok.1 ((readBits_true U F W _).mp used))).2 a rfl

theorem restricted_iff_solves {α : Type*} {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    {idx : α → Fin v} {A : α → Bool} {W : Finset Triple}
    (ok : GirthSolves hs K U F X Y W) :
    RestrictedCover hs K U F X idx A W ↔ ∀ a, Y (idx a) = true → A a = true := by
  constructor
  · intro restricted a used
    exact (mem_restrictBoard.mp (restricted.1 ((ok.2 _).mp used))).2 a rfl
  · intro permit
    refine ⟨?_,ok.1.2⟩
    intro t ht
    apply mem_restrictBoard.mpr
    refine ⟨covering_trimmed ok.1 ht,fun a eq => permit a ((ok.2 _).mpr ?_)⟩
    change t = bitTriple U F (idx a) at eq
    rw [← eq]
    exact ht

/-- Toggling only the marked triples restricts the assignments without changing their multiplicities. -/
noncomputable def restricted_equiv {α : Type*} (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) (X : Fin v → Bool)
    (idx : α → Fin v) (A : α → Bool) :
    {W // RestrictedCover hs K U F X idx A W} ≃
      {Y // Satisfies U F X Y ∧ ∀ a, Y (idx a) = true → A a = true} := by
  classical
  let forward (W : {W // RestrictedCover hs K U F X idx A W}) :
      {Y // Satisfies U F X Y ∧ ∀ a, Y (idx a) = true → A a = true} :=
    ⟨readBits U F W.val,restricted_reads W.property⟩
  have reads (W : {W // RestrictedCover hs K U F X idx A W}) :
      GirthSolves hs K U F X (readBits U F W.val) W.val :=
    ⟨⟨(W.property.1.trans (restrictBoard_subset _ _ _)).trans
      (trim_subset hs K U F X),W.property.2⟩,readBits_true U F W.val⟩
  refine Equiv.ofBijective forward ⟨?_,?_⟩
  · intro W Z eq
    have bits := congrArg Subtype.val eq
    change readBits U F W.val = readBits U F Z.val at bits
    have w := reads W
    have z := reads Z
    rw [← bits] at z
    obtain ⟨L,_,one⟩ := unique_girth_solution hs K (girth_assignment w)
    exact Subtype.ext ((one W.val w).trans (one Z.val z).symm)
  · intro Y
    obtain ⟨W,ok,_⟩ := unique_girth_solution hs K Y.property.1
    let positive := (restricted_iff_solves ok).mpr Y.property.2
    refine ⟨⟨W,positive⟩,Subtype.ext (funext fun i => ?_)⟩
    exact Bool.eq_iff_iff.mpr ((readBits_true U F W i).trans (ok.2 i).symm)

end PEqualNP.MonotoneMatching
