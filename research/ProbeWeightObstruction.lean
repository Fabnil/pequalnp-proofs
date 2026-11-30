import PerTargetBridge
import ParityReachInterval

namespace PEqualNP.ResolutionCover.SliceComparator

open scoped BigOperators

variable {N q : ℕ} {f : (Fin N → Bool) → Bool} {A B : Fin N → Bool}

private theorem weight_lt_of_label_ne (order : A ≤ B) (different : f A ≠ f B) :
    hammingWeight A < hammingWeight B :=
  lt_of_le_of_ne (hammingWeight_mono order)
    (fun equal => different (congrArg f (eq_of_le_of_hammingWeight_eq order equal)))

/-- Each of the q drops costs one strict ascent, and the q−1 changes from
the end of one drop to the start of the next cost another. -/
theorem HasRankDropPairs.weight_add_le (pairs : HasRankDropPairs f q A B)
    (positive : 0 < q) : hammingWeight A + (2*q-1) ≤ hammingWeight B := by
  obtain ⟨_,left,right,inside,ordered⟩ := pairs
  have across (i : Fin q) : hammingWeight (left i) < hammingWeight (right i) := by
    apply weight_lt_of_label_ne (inside i).2.1 (f:=f)
    simp [(inside i).2.2.2.1,(inside i).2.2.2.2]
  have between {i j : Fin q} (later : i < j) :
      hammingWeight (right i) < hammingWeight (left j) := by
    apply weight_lt_of_label_ne (ordered later) (f:=f)
    simp [(inside i).2.2.2.2,(inside j).2.2.2.1]
  have reaches (j : ℕ) (room : j < q) :
      hammingWeight A + 2*j+1 ≤ hammingWeight (right ⟨j,room⟩) := by
    induction j with
    | zero =>
      have start := hammingWeight_mono (inside (⟨0,room⟩ : Fin q)).1
      have first := across ⟨0,room⟩
      omega
    | succ j ih =>
      have oldRoom : j < q := by omega
      let old : Fin q := ⟨j,oldRoom⟩
      let next : Fin q := ⟨j+1,room⟩
      have earlier : old < next := Nat.lt_succ_self j
      have through := ih oldRoom
      have joins := between earlier
      have step := across next
      change hammingWeight A + 2*j+1 ≤ hammingWeight (right old) at through
      change hammingWeight A + 2*(j+1)+1 ≤ hammingWeight (right next)
      omega
  have lastRoom : q-1 < q := by omega
  have traveled := reaches (q-1) lastRoom
  have endWeight := hammingWeight_mono (inside (⟨q-1,lastRoom⟩ : Fin q)).2.2.1
  omega

theorem HasRankDropPairs.weight_diff_ge (pairs : HasRankDropPairs f q A B)
    (positive : 0 < q) : 2*q-1 ≤ hammingWeight B-hammingWeight A := by
  have bound := pairs.weight_add_le positive
  omega

/-- The widths of the two witnessed intervals give a constraint between
the weights of any positive and any negative pivot. -/
theorem pivot_weight_budget_of_pairs {qL qR : ℕ} {X Y : Fin N → Bool}
    (leftPos : 0 < qL) (rightPos : 0 < qR)
    (left : HasRankDropPairs f qL (fun _ => false) X)
    (right : HasRankDropPairs f qR Y (fun _ => true)) :
    hammingWeight Y+2*(qL+qR) ≤ hammingWeight X+N+2 := by
  have lower := left.weight_add_le leftPos
  have upper := right.weight_add_le rightPos
  have low : hammingWeight (fun _ : Fin N => false) = 0 := by simp [hammingWeight]
  have high : hammingWeight (fun _ : Fin N => true) = N := by simp [hammingWeight]
  rw [low] at lower
  rw [high] at upper
  omega

theorem pivot_weight_le_of_saturated_pairs {M qL qR : ℕ} {X Y : Fin N → Bool}
    (width : N = 2*M-1) (saturated : M ≤ qL+qR)
    (leftPos : 0 < qL) (rightPos : 0 < qR)
    (left : HasRankDropPairs f qL (fun _ => false) X)
    (right : HasRankDropPairs f qR Y (fun _ => true)) :
    hammingWeight Y ≤ hammingWeight X+1 := by
  have bound := pivot_weight_budget_of_pairs leftPos rightPos left right
  omega

section Averages

variable {I : Type*} [Fintype I] {m : ℕ}

/-- The numerator of a coordinate marginal under the uniform distribution
on the sample indices. -/
def coordinateOnCount (samples : I → Fin m → Bool) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun i => samples i j = true).card

private theorem count_true_sum {J : Type*} [Fintype J] (bit : J → Bool) :
    (Finset.univ.filter fun i => bit i = true).card = ∑ i, if bit i = true then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem weight_sum_by_coordinate (samples : I → Fin m → Bool) :
    (∑ i, hammingWeight (samples i)) = ∑ j, coordinateOnCount samples j := by
  simp only [hammingWeight,coordinateOnCount,count_true_sum]
  exact Finset.sum_comm

/-- Constant ports cancel between the two sample families. If every raw
coordinate appears and each one has count advantage d in the second
family, a one-unit bound on all the projected weight gaps forces m*d
to be at most the sample count. -/
theorem projection_count_gap_le {d : ℕ} (ports : Fin N → Bool ⊕ Fin m)
    (positive negative : I → Fin m → Bool)
    (covered : ∀ i, ∃ j, ports j = .inr i)
    (advantage : ∀ i, d+coordinateOnCount positive i ≤ coordinateOnCount negative i)
    (pointwise : ∀ i, hammingWeight (rankProbePivot ports (negative i)) ≤
      hammingWeight (rankProbePivot ports (positive i))+1) :
    m*d ≤ Fintype.card I := by
  classical
  let raw := (Finset.univ : Finset (Fin N)).filter fun j => ∃ i, ports j = .inr i
  choose tap port using covered
  have injective : Function.Injective tap := by
    intro i j same
    have eq : ports (tap i) = ports (tap j) := congrArg ports same
    rw [port,port] at eq
    exact Sum.inr.inj eq
  have included : (Finset.univ.image tap) ⊆ raw := by
    intro j member
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,port i⟩
  have enough : m ≤ raw.card := by
    have bound := Finset.card_le_card included
    simpa [Finset.card_image_of_injective _ injective] using bound
  let P (i : I) := rankProbePivot ports (positive i)
  let Q (i : I) := rankProbePivot ports (negative i)
  have perPort (j : Fin N) :
      (if j ∈ raw then d else 0)+coordinateOnCount P j ≤ coordinateOnCount Q j := by
    cases wiring : ports j with
    | inl bit =>
      have fixed : j ∉ raw := by simp [raw,wiring]
      simp [fixed,P,Q,coordinateOnCount,rankProbePivot,wiring]
    | inr i =>
      have isRaw : j ∈ raw := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,wiring⟩
      simpa [isRaw,P,Q,coordinateOnCount,rankProbePivot,wiring] using advantage i
  have charge : (∑ j : Fin N, if j ∈ raw then d else 0) = raw.card*d := by
    rw [← Finset.sum_filter]
    simp
  have countBound := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => perPort j)
  rw [Finset.sum_add_distrib,charge,← weight_sum_by_coordinate P,← weight_sum_by_coordinate Q]
    at countBound
  have weightBound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pointwise i)
  change (∑ i, hammingWeight (Q i)) ≤ ∑ i, (hammingWeight (P i)+1) at weightBound
  have ones : (∑ _ : I, (1 : ℕ)) = Fintype.card I := by simp
  rw [Finset.sum_add_distrib,ones] at weightBound
  have minimum := Nat.mul_le_mul_right d enough
  omega

theorem exists_projected_weight_gap {d : ℕ} (ports : Fin N → Bool ⊕ Fin m)
    (positive negative : I → Fin m → Bool)
    (covered : ∀ i, ∃ j, ports j = .inr i)
    (advantage : ∀ i, d+coordinateOnCount positive i ≤ coordinateOnCount negative i)
    (large : Fintype.card I < m*d) :
    ∃ i, hammingWeight (rankProbePivot ports (positive i))+1 <
      hammingWeight (rankProbePivot ports (negative i)) := by
  by_contra! capped
  exact (not_le_of_gt large) (projection_count_gap_le ports positive negative covered advantage capped)

end Averages

end PEqualNP.ResolutionCover.SliceComparator
