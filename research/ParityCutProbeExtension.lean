import ParityReachInterval

namespace PEqualNP.ResolutionCover.SliceComparator

variable {n : ℕ}

abbrev CutWord (n : ℕ) := Fin n → Bool

/-- A true mark can be the bottom vertex or a prescribed true answer. -/
def cutTrueMarks (P : Set (CutWord n)) : Set (CutWord n) := P ∪ {fun _ => false}

/-- A false mark can be the top vertex or a prescribed false answer. -/
def cutFalseMarks (Q : Set (CutWord n)) : Set (CutWord n) := Q ∪ {fun _ => true}

/-- A path blocks simultaneous true and false labels at its endpoints. -/
def CutMarksConflict (f : CutWord n → Bool) (P Q : Set (CutWord n)) : Prop :=
  ∃ X ∈ cutTrueMarks P, ∃ Y ∈ cutFalseMarks Q, ParityReach f X Y

/-- Take the forward closure of the true marks. -/
noncomputable def cutFromTrueMarks (f : CutWord n → Bool) (P : Set (CutWord n))
    (Y : CutWord n) : Bool := by
  classical
  exact decide (∃ X ∈ cutTrueMarks P, ParityReach f X Y)

theorem cutFromTrueMarks_true_iff (f : CutWord n → Bool) (P : Set (CutWord n))
    (Y : CutWord n) :
    cutFromTrueMarks f P Y = true ↔ ∃ X ∈ cutTrueMarks P, ParityReach f X Y := by
  classical
  simp only [cutFromTrueMarks,decide_eq_true_eq]

/-- A cut extends prescribed positive and negative marks exactly when no
positive mark can reach a negative mark. Zero-length paths are allowed. -/
theorem criticalCut_extends_marks_iff (f : CutWord n → Bool) (P Q : Set (CutWord n)) :
    (∃ c, CriticalCut f c ∧ (∀ X ∈ P, c X = true) ∧ (∀ Y ∈ Q, c Y = false)) ↔
      ¬ CutMarksConflict f P Q := by
  constructor
  · rintro ⟨c,cut,positive,negative⟩ ⟨X,markX,Y,markY,path⟩
    have accepted : c X = true := by
      rcases markX with inP | atZero
      · exact positive X inP
      · rw [Set.mem_singleton_iff.mp atZero]
        exact cut.bottom
    have rejected : c Y = false := by
      rcases markY with inQ | atTop
      · exact negative Y inQ
      · rw [Set.mem_singleton_iff.mp atTop]
        exact cut.top
    have follow := cut.le_of_parityReach path
    rw [accepted,rejected] at follow
    contradiction
  · intro clear
    let c := cutFromTrueMarks f P
    have yes (X : CutWord n) (marked : X ∈ cutTrueMarks P) : c X = true :=
      (cutFromTrueMarks_true_iff f P X).mpr ⟨X,marked,Relation.ReflTransGen.refl⟩
    have no (Y : CutWord n) (marked : Y ∈ cutFalseMarks Q) : c Y = false := by
      apply Bool.eq_false_of_not_eq_true
      intro accepted
      obtain ⟨X,start,path⟩ := (cutFromTrueMarks_true_iff f P Y).mp accepted
      exact clear ⟨X,start,Y,marked,path⟩
    refine ⟨c,⟨yes _ (Or.inr rfl),no _ (Or.inr rfl),?_⟩,
      fun X marked => yes X (Or.inl marked),fun Y marked => no Y (Or.inl marked)⟩
    intro X Y order next correctX correctY
    apply Bool.le_iff_imp.mpr
    intro accepted
    obtain ⟨Z,start,path⟩ := (cutFromTrueMarks_true_iff f P X).mp accepted
    exact (cutFromTrueMarks_true_iff f P Y).mpr ⟨Z,start,path.tail ⟨order,next,correctX,correctY⟩⟩

/-- The maximal cut accepts exactly words that cannot reach the top. -/
noncomputable def cutWithoutSuffix (f : CutWord n → Bool) (X : CutWord n) : Bool := by
  classical
  exact decide (¬ ParityReach f X (fun _ => true))

theorem cutWithoutSuffix_false_iff (f : CutWord n → Bool) (X : CutWord n) :
    cutWithoutSuffix f X = false ↔ ParityReach f X (fun _ => true) := by
  classical
  unfold cutWithoutSuffix
  simp

theorem cutWithoutSuffix_criticalCut (f : CutWord n → Bool)
    (clear : ¬ ParityReach f (fun _ => false) (fun _ => true)) :
    CriticalCut f (cutWithoutSuffix f) := by
  classical
  constructor
  · exact decide_eq_true clear
  · exact (cutWithoutSuffix_false_iff f _).mpr Relation.ReflTransGen.refl
  · intro X Y order next labelX labelY
    apply Bool.le_iff_imp.mpr
    intro yes
    apply Bool.eq_true_of_not_eq_false
    intro no
    have tail := (cutWithoutSuffix_false_iff f Y).mp no
    have suffix := (Relation.ReflTransGen.single
      (show ParityStep f X Y from ⟨order,next,labelX,labelY⟩)).trans tail
    exact Bool.noConfusion (yes.symm.trans ((cutWithoutSuffix_false_iff f X).mpr suffix))

theorem criticalCut_bounds_extreme {f c : CutWord n → Bool} (cut : CriticalCut f c) :
    parityReachIndicator f ≤ c ∧ c ≤ cutWithoutSuffix f := by
  constructor
  · intro X
    apply Bool.le_iff_imp.mpr
    intro reached
    exact cut.true_of_parity_prefix ((parityReachIndicator_true_iff f X).mp reached)
  · intro X
    apply Bool.le_iff_imp.mpr
    intro yes
    apply Bool.eq_true_of_not_eq_false
    intro no
    have opposite := cut.false_of_parity_suffix ((cutWithoutSuffix_false_iff f X).mp no)
    exact Bool.noConfusion (yes.symm.trans opposite)

/-- Distinct words of one layer have no parity path between them. -/
theorem eq_of_parityReach_of_weight_eq {f : CutWord n → Bool} {X Y : CutWord n}
    (path : ParityReach f X Y) (layer : hammingWeight X = hammingWeight Y) : X = Y :=
  eq_of_le_of_hammingWeight_eq path.le layer

/-- Within a single weight layer, the bottom and top paths are the
only consistency conditions besides agreement at repeated marks. -/
theorem criticalCut_extends_layer_marks {f : CutWord n → Bool} {P Q : Set (CutWord n)}
    (clear : ¬ ParityReach f (fun _ => false) (fun _ => true))
    (positive : ∀ X ∈ P, ¬ ParityReach f X (fun _ => true))
    (negative : ∀ Y ∈ Q, ¬ ParityReach f (fun _ => false) Y)
    (layer : ∀ X ∈ P, ∀ Y ∈ Q, hammingWeight X = hammingWeight Y)
    (distinct : ∀ X ∈ P, X ∉ Q) :
    ∃ c, CriticalCut f c ∧ (∀ X ∈ P, c X = true) ∧ (∀ Y ∈ Q, c Y = false) := by
  apply (criticalCut_extends_marks_iff f P Q).mpr
  rintro ⟨X,markX,Y,markY,path⟩
  rcases markX with p | bot <;> rcases markY with q | top
  · have same := eq_of_parityReach_of_weight_eq path (layer X p Y q)
    exact distinct X p (by rwa [same])
  · rw [Set.mem_singleton_iff.mp top] at path
    exact positive X p path
  · rw [Set.mem_singleton_iff.mp bot] at path
    exact negative Y q path
  · rw [Set.mem_singleton_iff.mp bot,Set.mem_singleton_iff.mp top] at path
    exact clear path

end PEqualNP.ResolutionCover.SliceComparator
