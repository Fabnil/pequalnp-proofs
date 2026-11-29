import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60329_aux

noncomputable section Calibration
open Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private abbrev Sample (n : Nat) := Finset (Fin n)
private abbrev Signal (n : Nat) := Sample n → Bool
private abbrev FunctionOnBits (n : Nat) := (Fin n → Bool) → Bool

private def bit (i : Fin n) (x : Sample n) : Bool := decide (i ∈ x)

private def evaluate (f : FunctionOnBits n) (x : Sample n) : Bool := f (fun i => bit i x)

private def complementFn (i : Fin n) (x : Fin n → Bool) : Bool := !(x i)

private def coordinateFn (i : Fin n) (x : Fin n → Bool) : Bool := x i

private def inputFns (n : Nat) : Finset (FunctionOnBits n) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image coordinateFn

private def targetFns (n : Nat) : Finset (FunctionOnBits n) :=
  Finset.univ.image complementFn

private def rawSignals (n : Nat) : Finset (Signal n) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image bit

private def requested (n : Nat) : Finset (Signal n) :=
  Finset.univ.image (fun i x => !(bit i x))

private def bank (S : Sample n) : List (Signal n) :=
  (rawSignals n ∪ S.image (fun i x => !(bit i x))).toList

private def circuitKeeps (A : Finset (Sample n)) : Prop :=
  ∀ (S : Sample n) (p : Nat),
    (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (bank S).length C ∧
      C.output < (bank S).length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ requested n,
      ∃ j < (bank S).length+C.size,
        ∀ x ∈ A, (C.wires ((bank S).map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p

private def afterLoss (A : Finset (Sample n)) (w : Sample n → Nat) (d : Nat) : Prop :=
  ∀ lost : Sample n → Nat, A.sum lost ≤ d →
    circuitKeeps (A.filter (fun x => lost x < w x))

private def robust (w : Sample n → Nat) (D : Nat) : Prop :=
  ∀ lost : Sample n → Nat, (∑ x, lost x) < D →
    circuitKeeps (Finset.univ.filter (fun x => lost x < w x))

private def positiveSet (w : Sample n → Nat) : Finset (Sample n) :=
  Finset.univ.filter (fun x => 0 < w x)

private def distance (A : Finset (Sample n)) (w : Sample n → Nat) (f g : FunctionOnBits n) :=
  (A.filter (fun x => evaluate f x ≠ evaluate g x)).sum w

private theorem erase_only_positive (w : Sample n → Nat) (D : Nat) (dpos : 0 < D) :
    robust w D ↔ afterLoss (positiveSet w) w (D - 1) := by
  constructor
  · intro keeps lost count
    let clipped : Sample n → Nat := fun x => if x ∈ positiveSet w then lost x else 0
    have total : (∑ x, clipped x) = (positiveSet w).sum lost := by
      rw [← Finset.sum_filter]
      simp
    have rows : (Finset.univ.filter fun x => clipped x < w x) =
        (positiveSet w).filter (fun x => lost x < w x) := by
      ext x
      by_cases h : x ∈ positiveSet w
      · simp [clipped, h]
      · have zero : w x = 0 := by simp [positiveSet] at h; omega
        simp [clipped, h, zero]
    rw [← rows]
    exact keeps clipped (by rw [total]; omega)
  · intro keeps lost count
    have lostOnSupport : (positiveSet w).sum lost ≤ ∑ x, lost x :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have rows : (positiveSet w).filter (fun x => lost x < w x) =
        Finset.univ.filter (fun x => lost x < w x) := by
      ext x
      simp only [positiveSet, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [← rows]
    exact keeps lost (by omega)

private theorem union_bit (x : Sample n) (i : Fin n) : x ∪ {i} = insert i x := by
  ext j
  simp

private theorem color_block (j : Fin n) :
    (Finset.univ.filter fun i : Fin n => i=j) = {j} := by
  ext i
  simp

private theorem color_cover (S : Sample n) :
    (∀ j : Fin n, ∃ i∈S, i=j) ↔ (∀ j : Fin n, j ∈ S) := by
  simp

private theorem calibration (A : Finset (Sample n)) (w : Sample n → Nat) (d : Nat)
    (positive : ∀ x ∈ A, 0<w x) :
    afterLoss A w d ↔
      (∀ i, d < (A.filter fun x => i ∉ x ∧ insert i x ∈ A).sum
        (fun x => min (w x) (w (insert i x)))) ∧
      (∀ f∈targetFns n, ∀ g∈targetFns n, f≠g → d < distance A w f g) ∧
      ∀ f∈targetFns n, ∀ g∈inputFns n, d < distance A w f g := by
  have color : Function.Surjective (fun i : Fin n => i) := fun i => ⟨i,rfl⟩
  have ordered : ∀ e ∈ (∅ : Finset (Fin n × Fin n)), e.1 < e.2 := by simp
  have classes (V : Sample n) : (∀ e ∈ (∅ : Finset (Fin n × Fin n)), e.1 ∈ V ↔ e.2 ∈ V) ↔
      ∀ i k : Fin n, i = k → (i∈V ↔ k∈V) := by simp
  have result := PEqualNP.GraphSampleDistance.criterion n n ∅ (fun i => i) color ordered classes A w d positive
  have bitDef : @bit n = (fun i (x : Sample n) => decide (i ∈ x)) := rfl
  have negDef : @complementFn n = (fun i (x : Fin n → Bool) => !(x i)) := rfl
  simpa [afterLoss, circuitKeeps, bank, rawSignals, requested, inputFns, targetFns, distance,
    evaluate, bitDef, negDef, coordinateFn, Finset.image_image, Function.comp_def,
    color_block, color_cover, union_bit, Finset.disjoint_singleton_right] using result

private theorem overlap_restrict_positive (w : Sample n → Nat) (i : Fin n) :
    ((positiveSet w).filter fun x => i ∉ x ∧ insert i x ∈ positiveSet w).sum
          (fun x => min (w x) (w (insert i x))) = overlap w i := by
  unfold overlap
  apply Finset.sum_subset
  · intro x hx
    exact mem_lows.mpr (Finset.mem_filter.mp hx).2.1
  · intro x low removed
    have absent := mem_lows.mp low
    by_cases l : 0 < w x
    · by_cases h : 0 < w (insert i x)
      · exact (removed (by simp [positiveSet, l, h, absent])).elim
      · have zero : w (insert i x) = 0 := by omega
        simp [zero]
    · have zero : w x = 0 := by omega
      simp [zero]

private theorem stable_hit (i : Fin n) (x : Sample n) (low : i ∉ x) (g : Signal n)
    (stable : g (insert i x) = g x) :
    evaluate (complementFn i) x ≠ g x ∨
      evaluate (complementFn i) (insert i x) ≠ g (insert i x) := by
  cases h : g x <;> simp [evaluate, complementFn, bit, low, stable, h]

private theorem distinct_target_distance (w : Sample n → Nat) (D : Nat)
    (overlaps : ∀ i : Fin n, D ≤ overlap w i) :
    ∀ f∈targetFns n, ∀ g∈targetFns n, f≠g → D ≤ distance (positiveSet w) w f g := by
  intro f fMem g gMem different
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp fMem
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp gMem
  have ne : j ≠ i := fun h => different (congrArg complementFn h.symm)
  have margin := overlap_le_margin w i (fun x => evaluate (complementFn i) x ≠ evaluate (complementFn j) x) (by
    intro x low
    exact stable_hit i x low _ (by simp [evaluate, complementFn, bit, Finset.mem_insert, ne]))
  exact (overlaps i).trans (by simpa [overlap, lows, positiveSet, distance] using margin)

private theorem target_input_distance (w : Sample n → Nat) (D : Nat)
    (overlaps : ∀ i : Fin n, D ≤ overlap w i) :
    ∀ f∈targetFns n, ∀ g∈inputFns n, D ≤ distance (positiveSet w) w f g := by
  intro f fMem g gMem
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp fMem
  have captured : ∀ x, i ∉ x →
      evaluate (complementFn i) x ≠ evaluate g x ∨
       evaluate (complementFn i) (insert i x) ≠ evaluate g (insert i x) := by
    intro x low
    rcases Finset.mem_union.mp gMem with const | coords
    · simp only [Finset.mem_insert, Finset.mem_singleton] at const
      rcases const with rfl | rfl <;> exact stable_hit i x low _ rfl
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp coords
      by_cases same : j=i
      · subst j
        left
        simp [evaluate, complementFn, coordinateFn, bit, low]
      · exact stable_hit i x low _ (by simp [evaluate, coordinateFn, bit, Finset.mem_insert, same])
  have margin := overlap_le_margin w i _ captured
  exact (overlaps i).trans (by simpa [overlap, lows, positiveSet, distance] using margin)

private theorem robust_overlaps (w : Sample n → Nat) (D : Nat) :
    robust w D ↔ ∀ i : Fin n, D ≤ overlap w i := by
  by_cases zero : D = 0
  · subst D
    simp [robust]
  · have pos : 0 < D := by omega
    rw [erase_only_positive w D pos, calibration _ _ _ (by simp [positiveSet])]
    simp only [overlap_restrict_positive]
    constructor
    · intro cover i
      have low := cover.1 i
      omega
    · intro cover
      refine ⟨fun i => ?_, fun f hf g hg ne => ?_, fun f hf g hg => ?_⟩
      · have low := cover i
        omega
      · have apart := distinct_target_distance w D cover f hf g hg ne
        omega
      · have apart := target_input_distance w D cover f hf g hg
        omega

theorem result (w : Sample n → Nat) (b : Fin n) (K : Nat)
    (constant : ∀ x ∈ lows b, w x + w (insert b x) = K) :
    (∀ D, robust w D ↔ D ≤ overlap w b) ∧
      ∀ j : Fin n, j ≠ b →
        overlap w j = overlap w b ↔ ∀ x ∈ lows b, j ∉ x →
          (2*w x ≤ K ∧ K ≤ 2*w (insert j x)) ∨ (2*w (insert j x) ≤ K ∧ K ≤ 2*w x) := by
  constructor
  · intro D
    rw [robust_overlaps]
    constructor
    · intro all
      exact all b
    · intro minimum j
      by_cases h : j = b
      · simpa [h] using minimum
      · exact minimum.trans (overlap_le_of_constant w (Ne.symm h) constant)
  · intro j
    constructor
    · intro tied x low absent
      by_cases h : j = b
      · subst j
        have weights := constant x low
        omega
      · exact (overlap_eq_iff_of_constant w (Ne.symm h) constant).mp (tied h) x low absent
    · intro straddle h
      exact (overlap_eq_iff_of_constant w (Ne.symm h) constant).mpr straddle

private theorem decide_agrees (p : Prop) [d : Decidable p] :
    @decide p (Classical.propDecidable p) = @decide p d :=
  congrArg (fun choice : Decidable p => @decide p choice) (Subsingleton.elim _ _)

private theorem filter_agrees {α : Type*} (p : α → Prop) [d : DecidablePred p]
    (A : Finset α) :
    @Finset.filter α p (fun x => Classical.propDecidable (p x)) A = @Finset.filter α p d A :=
  congrArg (fun choice : DecidablePred p => @Finset.filter α p choice A) (Subsingleton.elim _ _)

private theorem image_agrees {α β : Type*} [d : DecidableEq β] (f : α → β) (A : Finset α) :
    @Finset.image α β (fun x y => Classical.propDecidable (x = y)) f A =
      @Finset.image α β d f A :=
  congrArg (fun choice : DecidableEq β => @Finset.image α β choice f A) (Subsingleton.elim _ _)

private theorem insert_agrees {α : Type*} [d : DecidableEq α] (a : α) (A : Finset α) :
    @insert α (Finset α) (@Finset.instInsert α (fun x y => Classical.propDecidable (x = y))) a A =
      @insert α (Finset α) (@Finset.instInsert α d) a A :=
  congrArg (fun choice : DecidableEq α => @insert α (Finset α) (@Finset.instInsert α choice) a A)
    (Subsingleton.elim _ _)

private theorem union_agrees {α : Type*} [d : DecidableEq α] (A B : Finset α) :
    @Max.max (Finset α) (@Finset.instMax α (fun x y => Classical.propDecidable (x = y))) A B =
      @Max.max (Finset α) (@Finset.instMax α d) A B :=
  congrArg (fun choice : DecidableEq α => @Max.max (Finset α) (@Finset.instMax α choice) A B)
    (Subsingleton.elim _ _)

private theorem bit_eta (n : Nat) :
    @bit n = (fun i (x : Sample n) => decide (i ∈ x)) := rfl


end Calibration

end PEqualNP.Outside.L_meta_60329_aux
