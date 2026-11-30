import CheckpointWitnessChain

namespace PEqualNP.ResolutionCover.SliceComparator.CriticalPair

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open scoped BigOperators

variable {m p M K : ℕ} {V W : PairVerifier m}

private abbrev Cube (m p : ℕ) := Fin (6*m+p) → Bool

namespace CheckpointWitnessPairs

variable (C : CheckpointWitnessPairs p V W M)

abbrev Intact (F : Cube m p → Bool) (i : Fin (M-1)) : Prop :=
  F (C.left i) = true ∧ F (C.right i) = false

def intactPairs (F : Cube m p → Bool) : Finset (Fin (M-1)) :=
  Finset.univ.filter (C.Intact F)

@[simp] theorem mem_intactPairs (F : Cube m p → Bool) (i : Fin (M-1)) :
    i ∈ C.intactPairs F ↔ C.Intact F i := by simp [intactPairs]

def BothErrors (F : Cube m p → Bool) (i : Fin (M-1)) : Prop :=
  F (C.left i) = false ∧ F (C.right i) = true

structure SampleSaturation (F : Cube m p → Bool) (rank : Cube m p → ℕ) (K : ℕ) : Prop where
  intact_card : (C.intactPairs F).card = K
  no_double_error : ∀ i, ¬ C.BothErrors F i
  rank_image : (C.intactPairs F).image (rank ∘ C.left) = Finset.range K
  left_rank : ∀ i, rank (C.left i) = ((C.intactPairs F).filter (· < i)).card
  right_rank : ∀ i, rank (C.right i) = ((C.intactPairs F).filter (· ≤ i)).card

variable {I : Type*} [Fintype I]

structure Saturation (F : I → Cube m p → Bool) (rank : I → Cube m p → ℕ)
    (K : ℕ) (mass : I → ℝ) : Prop where
  mass_nonneg : ∀ j, 0 ≤ mass j
  total_error_eq :
    (∑ i, checkpointPointError V W F mass (C.left i)) +
      ∑ i, checkpointPointError V W F mass (C.right i) = ((M-1 : ℕ) : ℝ)-(K : ℝ)
  intact_mass : ∀ i, (∑ j, if C.Intact (F j) i then mass j else 0) =
    1-checkpointPointError V W F mass (C.left i)-checkpointPointError V W F mass (C.right i)
  sample : ∀ ⦃j : I⦄, 0 < mass j → C.SampleSaturation (F j) (rank j) K

private theorem left_mono : Monotone C.left := by
  intro i j le
  rcases lt_or_eq_of_le le with before | rfl
  · exact (C.up i).trans (C.ordered before)
  · exact le_rfl

private theorem right_mono : Monotone C.right := by
  intro i j le
  rcases lt_or_eq_of_le le with before | rfl
  · exact (C.ordered before).trans (C.up j)
  · exact le_rfl

private theorem intact_rank_image_properties (F : Cube m p → Bool) (rank : Cube m p → ℕ)
    (K : ℕ) (mono : Monotone rank)
    (rises : ∀ ⦃A B⦄, A ≤ B → F A = true → F B = false → rank A < rank B)
    (bounded : ∀ X, rank X ≤ K) :
    Set.InjOn (rank ∘ C.left) (↑(C.intactPairs F) : Set (Fin (M-1))) ∧
      (C.intactPairs F).image (rank ∘ C.left) ⊆ Finset.range K := by
  have rise (i : Fin (M-1)) (mem : i ∈ C.intactPairs F) : rank (C.left i) < rank (C.right i) := by
    have bits := (C.mem_intactPairs F i).mp mem
    exact rises (C.up i) bits.1 bits.2
  constructor
  · intro i hi j hj same
    change rank (C.left i) = rank (C.left j) at same
    rcases lt_trichotomy i j with early | equal | late
    · exact False.elim (((rise i hi).trans_le (mono (C.ordered early))).ne same)
    · exact equal
    · exact False.elim (((rise j hj).trans_le (mono (C.ordered late))).ne same.symm)
  · intro k mem
    obtain ⟨i,live,rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_range.mpr ((rise i live).trans_le (bounded _))

private theorem sample_saturation_of_card (F : Cube m p → Bool) (rank : Cube m p → ℕ)
    (K : ℕ) (mono : Monotone rank)
    (rises : ∀ ⦃A B⦄, A ≤ B → F A = true → F B = false → rank A < rank B)
    (bounded : ∀ X, rank X ≤ K) (card : (C.intactPairs F).card = K)
    (noDouble : ∀ i, ¬ C.BothErrors F i) : C.SampleSaturation F rank K := by
  obtain ⟨distinct,fit⟩ := C.intact_rank_image_properties F rank K mono rises bounded
  have whole : (C.intactPairs F).image (rank ∘ C.left) = Finset.range K :=
    Finset.eq_of_subset_of_card_le fit (by rw [Finset.card_image_of_injOn distinct,Finset.card_range,card])
  have rise (i : Fin (M-1)) (mem : i ∈ C.intactPairs F) : rank (C.left i) < rank (C.right i) := by
    have bits := (C.mem_intactPairs F i).mp mem
    exact rises (C.up i) bits.1 bits.2
  have prefix_count (X : Cube m p) (prior : Fin (M-1) → Prop) [DecidablePred prior]
      (key : ∀ i ∈ C.intactPairs F, prior i ↔ rank (C.left i) < rank X) :
      ((C.intactPairs F).filter prior).card = rank X := by
    have slice : ((C.intactPairs F).filter prior).image (rank ∘ C.left) = Finset.range (rank X) := by
      ext k
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_range]
      constructor
      · rintro ⟨i,⟨kept,side⟩,rfl⟩
        exact (key i kept).mp side
      · intro small
        have inWhole : k ∈ (C.intactPairs F).image (rank ∘ C.left) := by
          rw [whole]
          exact Finset.mem_range.mpr (small.trans_le (bounded X))
        obtain ⟨i,kept,rfl⟩ := Finset.mem_image.mp inWhole
        exact ⟨i,⟨kept,(key i kept).mpr small⟩,rfl⟩
    have restrict : Set.InjOn (rank ∘ C.left)
        (↑((C.intactPairs F).filter prior) : Set (Fin (M-1))) := by
      intro i hi j hj same
      exact distinct (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 same
    rw [← Finset.card_image_of_injOn restrict,slice,Finset.card_range]
  refine ⟨card,noDouble,whole,?_,?_⟩
  · intro i
    apply (prefix_count (C.left i) (· < i) ?_).symm
    intro j kept
    constructor
    · intro early
      exact (rise j kept).trans_le (mono (C.ordered early))
    · intro small
      by_contra! late
      exact (not_lt_of_ge (mono (C.left_mono late))) small
  · intro i
    apply (prefix_count (C.right i) (· ≤ i) ?_).symm
    intro j kept
    constructor
    · intro early
      exact (rise j kept).trans_le (mono (C.right_mono early))
    · intro small
      by_contra! late
      exact (not_lt_of_ge (mono (C.ordered late))) small

private theorem sum_nonneg_eq_zero_at {J : Type*} [Fintype J] {f : J → ℝ}
    (nonneg : ∀ j, 0 ≤ f j) (zero : ∑ j, f j = 0) (j : J) : f j = 0 := by
  have single := Finset.single_le_sum
    (fun k (_ : k ∈ Finset.univ) => nonneg k) (Finset.mem_univ j)
  exact le_antisymm (single.trans_eq zero) (nonneg j)

/-- Equality in the sum of checkpoint errors forces both the rank budget
and the disjointness of the two error events to be tight on every live sample. -/
theorem saturation_of_summed_errors_le (F : I → Cube m p → Bool)
    (rank : I → Cube m p → ℕ) (K : ℕ) (mono : ∀ j, Monotone (rank j))
    (rises : ∀ j ⦃A B⦄, A ≤ B → F j A = true → F j B = false → rank j A < rank j B)
    (bounded : ∀ j X, rank j X ≤ K)
    (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (tight : (∑ i, checkpointPointError V W F mass (C.left i)) +
        ∑ i, checkpointPointError V W F mass (C.right i) ≤ ((M-1 : ℕ) : ℝ)-(K : ℝ)) :
    C.Saturation F rank K mass := by
  classical
  let goodMass (i : Fin (M-1)) := ∑ j, if C.Intact (F j) i then mass j else 0
  let bothMass (i : Fin (M-1)) := ∑ j, if C.BothErrors (F j) i then mass j else 0
  let spare (j : I) := mass j*((K : ℝ)-((C.intactPairs (F j)).card : ℝ))
  have perPair (i : Fin (M-1)) : goodMass i + checkpointPointError V W F mass (C.left i) +
      checkpointPointError V W F mass (C.right i) = 1+bothMass i := by
    simp only [goodMass,bothMass,checkpointPointError,C.left_true,C.right_false,← total,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases yes : F j (C.left i) = true <;> by_cases no : F j (C.right i) = false <;>
      simp [BothErrors,yes,no]
  have counted : (∑ i, goodMass i) =
      ∑ j, mass j*((C.intactPairs (F j)).card : ℝ) := by
    simp only [goodMass]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter]
    simp [intactPairs,nsmul_eq_mul,mul_comm]
  have spare_sum : (∑ j, spare j) = (K : ℝ)-∑ i, goodMass i := by
    simp only [spare,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total,one_mul,counted]
  have pair_sum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => perPair i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at pair_sum
  have spare_nonneg (j : I) : 0 ≤ spare j := by
    obtain ⟨distinct,cap⟩ := C.intact_rank_image_properties (F j) (rank j) K
      (mono j) (rises j) (bounded j)
    have cardCap : (C.intactPairs (F j)).card ≤ K := by
      simpa only [Finset.card_image_of_injOn distinct,Finset.card_range] using Finset.card_le_card cap
    exact mul_nonneg (nonneg j) (sub_nonneg.mpr (by exact_mod_cast cardCap))
  have both_nonneg (i : Fin (M-1)) : 0 ≤ bothMass i :=
    Finset.sum_nonneg fun j _ => by split <;> simp [nonneg j]
  have spareSum : 0 ≤ ∑ j, spare j := Finset.sum_nonneg (fun j _ => spare_nonneg j)
  have doubleSum : 0 ≤ ∑ i, bothMass i := Finset.sum_nonneg (fun i _ => both_nonneg i)
  have spareZero : (∑ j, spare j) = 0 := by linarith
  have bothZero : (∑ i, bothMass i) = 0 := by linarith
  have zeroAt (i : Fin (M-1)) : bothMass i = 0 := sum_nonneg_eq_zero_at both_nonneg bothZero i
  refine ⟨nonneg,by linarith,?_,?_⟩
  · intro i
    change goodMass i = _
    linarith [perPair i,zeroAt i]
  · intro j live
    have zero := sum_nonneg_eq_zero_at spare_nonneg spareZero j
    have room : ((K : ℝ)-((C.intactPairs (F j)).card : ℝ)) = 0 :=
      (mul_eq_zero.mp zero).resolve_left (ne_of_gt live)
    have card : (C.intactPairs (F j)).card = K := by
      exact_mod_cast (sub_eq_zero.mp room).symm
    have noDouble (i : Fin (M-1)) : ¬ C.BothErrors (F j) i := by
      intro clash
      have errorZero : (if C.BothErrors (F j) i then mass j else 0) = 0 :=
        sum_nonneg_eq_zero_at (fun k => by split <;> simp [nonneg k]) (zeroAt i) j
      simp only [ite_eq_left clash] at errorZero
      exact (ne_of_gt live) errorZero
    exact C.sample_saturation_of_card (F j) (rank j) K (mono j) (rises j) (bounded j) card noDouble

private theorem mean_rank_eq_filtered_intact
    (F : I → Cube m p → Bool) (mass : I → ℝ) (nonneg : ∀ j, 0 ≤ mass j)
    (prior : Fin (M-1) → Prop) [DecidablePred prior] (R : I → ℕ)
    (value : ∀ j, 0 < mass j → R j = ((C.intactPairs (F j)).filter prior).card) :
    (∑ j, mass j*(R j : ℝ)) =
      ∑ i ∈ Finset.univ.filter prior, ∑ j, if C.Intact (F j) i then mass j else 0 := by
  calc
    _ = ∑ j, ∑ i ∈ Finset.univ.filter prior, if C.Intact (F j) i then mass j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases live : 0 < mass j
      · rw [value j live,← Finset.sum_filter]
        have filters : ((Finset.univ.filter prior).filter (C.Intact (F j))) =
            (C.intactPairs (F j)).filter prior := by
          ext i
          simp [and_comm]
        rw [filters,Finset.sum_const,nsmul_eq_mul,mul_comm]
      · have zero := (not_lt.mp live).antisymm (nonneg j)
        simp [zero]
    _ = _ := Finset.sum_comm

variable {C}

theorem Saturation.mean_left_rank_eq_sum_intact_lt {F : I → Cube m p → Bool}
    {rank : I → Cube m p → ℕ} {mass : I → ℝ} (sat : C.Saturation F rank K mass) (i : Fin (M-1)) :
    (∑ j, mass j*(rank j (C.left i) : ℝ)) =
      ∑ u ∈ Finset.univ.filter (· < i), ∑ j, if C.Intact (F j) u then mass j else 0 :=
  C.mean_rank_eq_filtered_intact F mass sat.mass_nonneg (· < i) (fun j => rank j (C.left i))
    (fun _ live => (sat.sample live).left_rank i)

theorem Saturation.mean_right_rank_eq_sum_intact_le {F : I → Cube m p → Bool}
    {rank : I → Cube m p → ℕ} {mass : I → ℝ} (sat : C.Saturation F rank K mass) (i : Fin (M-1)) :
    (∑ j, mass j*(rank j (C.right i) : ℝ)) =
      ∑ u ∈ Finset.univ.filter (· ≤ i), ∑ j, if C.Intact (F j) u then mass j else 0 :=
  C.mean_rank_eq_filtered_intact F mass sat.mass_nonneg (· ≤ i) (fun j => rank j (C.right i))
    (fun _ live => (sat.sample live).right_rank i)

theorem SampleSaturation.endpoint_ranks {F : Cube m p → Bool} {rank : Cube m p → ℕ}
    (sat : C.SampleSaturation F rank K) (large : 2 ≤ M) :
    rank (fun _ => false) = 0 ∧ rank (fun _ => true) = K := by
  let first : Fin (M-1) := ⟨0,by omega⟩
  let last : Fin (M-1) := ⟨M-2,by omega⟩
  have left := sat.left_rank first
  have right := sat.right_rank last
  rw [C.first first rfl] at left
  rw [C.last last (by dsimp [last]; omega)] at right
  have no : ((C.intactPairs F).filter (· < first)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have impossible : i.val < 0 := (Finset.mem_filter.mp hi).2
    omega
  have all : ((C.intactPairs F).filter (· ≤ last)) = C.intactPairs F := by
    apply Finset.filter_true_of_mem
    intro i _
    change i.val ≤ M-2
    have := i.isLt
    omega
  exact ⟨by simpa [no] using left,by simpa [all,sat.intact_card] using right⟩

theorem SampleSaturation.between_adjacent {F : Cube m p → Bool} {rank : Cube m p → ℕ}
    (sat : C.SampleSaturation F rank K) {i j : Fin (M-1)} (adjacent : j.val = i.val+1) :
    rank (C.right i) = rank (C.left j) := by
  rw [sat.right_rank,sat.left_rank]
  have same : ((C.intactPairs F).filter (· ≤ i)) = (C.intactPairs F).filter (· < j) := by
    ext k
    have order : k ≤ i ↔ k < j := by
      change k.val ≤ i.val ↔ k.val < j.val
      rw [adjacent,Nat.lt_succ_iff]
    simp [order]
  rw [same]

private theorem card_filter_le_next {J : Type*} [LinearOrder J] (S : Finset J) (i : J) :
    (S.filter (· ≤ i)).card = (S.filter (· < i)).card+(if i ∈ S then 1 else 0) := by
  classical
  let pre := S.filter (· < i)
  have lower : (S.filter (· ≤ i)).filter (· < i) = pre := by
    ext j
    simp only [pre,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
  have onlyEq : (S.filter (· ≤ i)).filter (fun j => ¬ j < i) = S.filter (· = i) := by
    ext j
    simp only [Finset.mem_filter,not_lt]
    exact ⟨fun h => ⟨h.1.1,h.1.2.antisymm h.2⟩,fun ⟨h,same⟩ => by subst j; simp [h]⟩
  have parts := Finset.card_filter_add_card_filter_not (s := S.filter (· ≤ i)) (· < i)
  rw [lower,onlyEq] at parts
  have single : (S.filter (· = i)).card = if i ∈ S then 1 else 0 := by
    by_cases live : i ∈ S
    · have eq : S.filter (· = i) = {i} := by ext j; by_cases hit : j=i <;> simp_all
      simp [eq,live]
    · have eq : S.filter (· = i) = ∅ := by ext j; by_cases hit : j=i <;> simp_all
      simp [eq,live]
  exact parts.symm.trans (congrArg (pre.card+·) single)

theorem SampleSaturation.within_pair {F : Cube m p → Bool} {rank : Cube m p → ℕ}
    (sat : C.SampleSaturation F rank K) (i : Fin (M-1)) :
    rank (C.right i) = rank (C.left i)+(if C.Intact F i then 1 else 0) := by
  rw [sat.right_rank,sat.left_rank,card_filter_le_next]
  simp

theorem SampleSaturation.between_adjacent_outputs {F : Cube m p → Bool} {rank : Cube m p → ℕ}
    (sat : C.SampleSaturation F rank K)
    (rises : ∀ ⦃A B⦄, A ≤ B → F A = true → F B = false → rank A < rank B)
    {i j : Fin (M-1)} (adjacent : j.val = i.val+1) :
    F (C.right i) ≤ F (C.left j) := by
  apply Bool.le_iff_imp.mpr
  intro hi
  cases out : F (C.left j)
  · have iBeforeJ : i < j := by change i.val < j.val; omega
    have rise := rises (C.ordered iBeforeJ) hi out
    exact False.elim (rise.ne (sat.between_adjacent adjacent))
  · rfl

/-- The rank of the actual NOT transcript supplies the same saturation
certificate directly from admissible circuit descriptions. -/
theorem saturation_of_circuit_transcripts (C : CheckpointWitnessPairs p V W M)
    {s t : ℕ} (D : I → Circuit) (fit : ∀ j, Admissible (6*m+p) s (D j))
    (limit : ∀ j, notCount (D j) ≤ t) (mass : I → ℝ)
    (nonneg : ∀ j, 0 ≤ mass j) (total : ∑ j, mass j = 1)
    (tight : (∑ i, checkpointPointError V W (fun j X => (D j).eval (input X)) mass (C.left i)) +
      ∑ i, checkpointPointError V W (fun j X => (D j).eval (input X)) mass (C.right i) ≤
        ((M-1 : ℕ) : ℝ)-((2^t-1 : ℕ) : ℝ)) :
    C.Saturation (fun j X => (D j).eval (input X))
      (fun j => notTranscriptRank (6*m+p) (D j)) (2^t-1) mass := by
  apply C.saturation_of_summed_errors_le _ _ _ (fun j => (notTranscriptRank_order (D j) (fit j)).1)
    (fun j => (notTranscriptRank_order (D j) (fit j)).2) _ mass nonneg total tight
  intro j X
  have up := (notTranscriptRank_lt (D j) X).trans_le (Nat.pow_le_pow_right (by decide) (limit j))
  omega

theorem Saturation.live_notCount_eq {t : ℕ} {D : I → Circuit} {mass : I → ℝ}
    (sat : C.Saturation (fun j X => (D j).eval (input X))
      (fun j => notTranscriptRank (6*m+p) (D j)) (2^t-1) mass)
    (large : 2 ≤ M) (limit : ∀ j, notCount (D j) ≤ t) {j : I} (live : 0 < mass j) :
    notCount (D j) = t := by
  apply le_antisymm (limit j)
  by_contra! short
  have lowerPower : (2 : ℕ)^notCount (D j) < 2^t := Nat.pow_lt_pow_right (by decide) short
  have top := ((sat.sample live).endpoint_ranks large).2
  have cap := notTranscriptRank_lt (D j) (fun _ : Fin (6*m+p) => true)
  change notTranscriptRank (6*m+p) (D j) (fun _ => true) = 2^t-1 at top
  omega

end CheckpointWitnessPairs

end PEqualNP.ResolutionCover.SliceComparator.CriticalPair
