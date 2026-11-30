import HammingBandMonotoneCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.CircuitLowerBounds (Circuit)

variable {n K q d : ℕ}

/-- The set of selected coordinates. Its size is the Hamming weight. -/
def sparseSupport (X : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => X i = true

@[simp] theorem mem_sparseSupport {X : Fin n → Bool} {i : Fin n} :
    i ∈ sparseSupport X ↔ X i = true := by
  simp [sparseSupport]

/-- Keep precisely the selected coordinates whose color is in the guess. -/
def colorMask (h : Fin n → Fin K) (I : Finset (Fin K)) (X : Fin n → Bool) :
    Fin n → Bool := fun i => if h i ∈ I then X i else false

/-- If a selected color is occupied uniquely, another selected coordinate
of that color supplies the negative literal. -/
def colorNeg (h : Fin n → Fin K) (I : Finset (Fin K)) (X : Fin n → Bool) :
    Fin n → Bool := fun i =>
  if h i ∈ I then decide (∃ j, j ≠ i ∧ h j = h i ∧ X j = true) else true

def colorCollision (h : Fin n → Fin K) (X : Fin n → Bool) : Prop :=
  ∃ i j, i ≠ j ∧ h i = h j ∧ X i = true ∧ X j = true

def colorTest (C : Circuit) (q d : ℕ) (h : Fin n → Fin K)
    (I : Finset (Fin K)) (X : Fin n → Bool) : Prop :=
  q ≤ I.card ∧ I.card ≤ q+d ∧ I ⊆ (sparseSupport X).image h ∧
    C.eval (literalWord (colorMask h I X) (colorNeg h I X)) = true

theorem not_colorCollision_iff (h : Fin n → Fin K) (X : Fin n → Bool) :
    ¬ colorCollision h X ↔ Set.InjOn h ↑(sparseSupport X) := by
  classical
  constructor
  · intro no i hi j hj equal
    by_contra different
    exact no ⟨i,j,different,equal,mem_sparseSupport.mp hi,mem_sparseSupport.mp hj⟩
  · rintro inj ⟨i,j,different,equal,hi,hj⟩
    exact different (inj (mem_sparseSupport.mpr hi) (mem_sparseSupport.mpr hj) equal)

private theorem colorMask_le (h : Fin n → Fin K) (I : Finset (Fin K)) (X : Fin n → Bool) :
    colorMask h I X ≤ X := by
  intro i
  by_cases hi : h i ∈ I <;> simp [colorMask,hi]

private theorem colorMask_all (h : Fin n → Fin K) (X : Fin n → Bool) :
    colorMask h ((sparseSupport X).image h) X = X := by
  funext i
  cases hi : X i
  · simp [colorMask,hi]
  · have mem : h i ∈ (sparseSupport X).image h :=
      Finset.mem_image.mpr ⟨i,mem_sparseSupport.mpr hi,rfl⟩
    simp [colorMask,mem,hi]

private theorem colorMask_card {h : Fin n → Fin K} {X : Fin n → Bool}
    (inj : Set.InjOn h ↑(sparseSupport X)) {I : Finset (Fin K)}
    (present : I ⊆ (sparseSupport X).image h) :
    hammingWeight (colorMask h I X) = I.card := by
  classical
  have subset : sparseSupport (colorMask h I X) ⊆ sparseSupport X := by
    intro i hi
    have bit := mem_sparseSupport.mp hi
    by_cases mem : h i ∈ I
    · exact mem_sparseSupport.mpr (by simpa [colorMask,mem] using bit)
    · simp [colorMask,mem] at bit
  have image : (sparseSupport (colorMask h I X)).image h = I := by
    ext c
    constructor
    · rintro hc
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
      have bit := mem_sparseSupport.mp hi
      by_contra no
      simp [colorMask,no] at bit
    · intro hc
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (present hc)
      refine Finset.mem_image.mpr ⟨i,mem_sparseSupport.mpr ?_,rfl⟩
      simpa [colorMask,hc] using mem_sparseSupport.mp hi
  change (sparseSupport (colorMask h I X)).card = I.card
  calc
    _ = ((sparseSupport (colorMask h I X)).image h).card :=
      (Finset.card_image_of_injOn (inj.mono (by simpa using subset))).symm
    _ = I.card := congrArg Finset.card image

private theorem colorNeg_eq_not {h : Fin n → Fin K} {X : Fin n → Bool}
    (inj : Set.InjOn h ↑(sparseSupport X)) {I : Finset (Fin K)}
    (present : I ⊆ (sparseSupport X).image h) (i : Fin n) :
    colorNeg h I X i = !(colorMask h I X i) := by
  classical
  by_cases keep : h i ∈ I
  · cases bit : X i
    · obtain ⟨j,hj,same⟩ := Finset.mem_image.mp (present keep)
      have on : X j = true := mem_sparseSupport.mp hj
      have diff : j ≠ i := by rintro rfl; simp [bit] at on
      simp [colorNeg,colorMask,keep,bit]
      exact ⟨j,diff,same,on⟩
    · have absent : ¬ ∃ j, j ≠ i ∧ h j = h i ∧ X j = true := by
        rintro ⟨j,diff,same,on⟩
        exact diff (inj (mem_sparseSupport.mpr on) (mem_sparseSupport.mpr bit) same)
      simp [colorNeg,colorMask,keep,bit,absent]
  · simp [colorNeg,colorMask,keep]

/-- An OR over occupied-color subsets simulates the original circuit on an
injective hash. Colliding hashes may accept unconditionally. An AND across
a family that hits every allowed support gives the correct result. -/
theorem sparse_hash_interpolation {f : (Fin n → Bool) → Bool} {C : Circuit}
    (sound : ∀ Y, C.eval (literalWord Y (fun i => !Y i)) = f Y)
    (H : Finset (Fin n → Fin K))
    (hits : ∀ S : Finset (Fin n), S.card ≤ q+d → ∃ h ∈ H, Set.InjOn h ↑S)
    (X : Fin n → Bool) (inside : OnHammingBand q d X)
    (upward : ∀ Y, OnHammingBand q d Y → Y ≤ X → f Y = true → f X = true) :
    (∀ h : ↥H, colorCollision h.val X ∨ ∃ I, colorTest C q d h.val I X) ↔ f X = true := by
  classical
  constructor
  · intro all
    obtain ⟨h,mem,inj⟩ := hits (sparseSupport X) inside.2
    rcases all ⟨h,mem⟩ with bad | ⟨I,low,high,present,accepts⟩
    · exact ((not_colorCollision_iff h X).mpr inj bad).elim
    · let Y := colorMask h I X
      have size : hammingWeight Y = I.card := colorMask_card inj present
      have inY : OnHammingBand q d Y := ⟨by rw [size]; exact low,by rw [size]; exact high⟩
      have rails : colorNeg h I X = (fun i => !Y i) :=
        funext (colorNeg_eq_not inj present)
      rw [rails, sound Y] at accepts
      exact upward Y inY (colorMask_le h I X) accepts
  · intro accepts h
    by_cases bad : colorCollision h.val X
    · exact Or.inl bad
    · refine Or.inr ⟨(sparseSupport X).image h.val, ?_⟩
      have inj := (not_colorCollision_iff h.val X).mp bad
      have size := Finset.card_image_of_injOn inj
      have rails := funext (colorNeg_eq_not inj (Finset.Subset.refl _))
      have kept := colorMask_all h.val X
      have low : q ≤ ((sparseSupport X).image h.val).card := size ▸ inside.1
      have high : ((sparseSupport X).image h.val).card ≤ q+d := size ▸ inside.2
      refine ⟨low,high,Finset.Subset.refl _,?_⟩
      rw [rails,kept,sound X,accepts]

end PEqualNP.ResolutionCover.SliceComparator
