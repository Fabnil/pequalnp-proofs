import RankBarrierDescents
import RankBarrierCompiler
import PerTargetRank
import PerTargetBridge

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (FanInTwo Monotone2)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_lib_823 (Cb)
open MinPlus (MonotoneDecides monotone_decides_count_ge monotone_decides_exists
  monotone_decides_forall)

abbrev PhaseWord (n p : ℕ) := Fin ((3*n+1+4*1)+(2*p+1)) → Bool

variable {n p g a b : ℕ} {h : (Fin n → Bool) → Bool}

def phasePack (X : Word n 1) (phase : Bool) (clock : Fin (2*p) → Bool) : PhaseWord n p :=
  Fin.append X (Fin.cons phase clock)

def phaseBase (X : PhaseWord n p) : Word n 1 :=
  fun i => X (i.castAdd (2*p+1))

def phaseIndex (n p : ℕ) : Fin ((3*n+1+4*1)+(2*p+1)) :=
  (0 : Fin (2*p+1)).natAdd (3*n+1+4*1)

def clockIndex (n p : ℕ) (i : Fin (2*p)) : Fin ((3*n+1+4*1)+(2*p+1)) :=
  i.succ.natAdd (3*n+1+4*1)

def phaseBit (X : PhaseWord n p) : Bool := X (phaseIndex n p)

def phaseClock (X : PhaseWord n p) : Fin (2*p) → Bool :=
  fun i => X (clockIndex n p i)

@[simp] theorem phaseBase_pack (X : Word n 1) (phase : Bool) (clock : Fin (2*p) → Bool) :
    phaseBase (phasePack X phase clock) = X := by
  funext i
  simp [phaseBase,phasePack]

@[simp] theorem phaseBit_pack (X : Word n 1) (phase : Bool) (clock : Fin (2*p) → Bool) :
    phaseBit (phasePack X phase clock) = phase := by
  simp [phaseBit,phaseIndex,phasePack]

@[simp] theorem phaseClock_pack (X : Word n 1) (phase : Bool) (clock : Fin (2*p) → Bool) :
    phaseClock (phasePack X phase clock) = clock := by
  funext i
  simp [phaseClock,clockIndex,phasePack]

theorem phasePack_mono {X Y : Word n 1} {u v : Fin (2*p) → Bool} {b c : Bool}
    (base : X ≤ Y) (phase : b ≤ c) (clock : u ≤ v) :
    phasePack X b u ≤ phasePack Y c v := by
  intro i
  refine Fin.addCases (motive := fun j => phasePack X b u j ≤ phasePack Y c v j) ?_ ?_ i
  · intro j
    simpa only [phasePack,Fin.append_left] using base j
  · intro j
    refine Fin.cases (motive := fun k : Fin (2*p+1) =>
      phasePack X b u (k.natAdd (3*n+1+4*1)) ≤ phasePack Y c v (k.natAdd (3*n+1+4*1))) ?_ ?_ j
    · simpa only [phasePack,Fin.append_right,Fin.cons_zero] using phase
    · intro k
      simpa only [phasePack,Fin.append_right,Fin.cons_succ] using clock k

def phaseTarget (h : (Fin n → Bool) → Bool) (X : PhaseWord n p) : Bool :=
  if phaseBit X then target h (phaseBase X) else decide (hammingWeight (phaseClock X) % 2 = 1)

def phasePivot (p : ℕ) (z : Fin n → Bool) : PhaseWord n p :=
  phasePack (pivot 1 z) true (fun _ => true)

def phasePivotSource (n p : ℕ) : Fin ((3*n+1+4*1)+(2*p+1)) → Bool ⊕ Fin n :=
  Fin.addCases (pivotSource n 1) (fun _ => .inl true)

theorem phasePivot_eq_probe (z : Fin n → Bool) :
    rankProbePivot (phasePivotSource n p) z = phasePivot p z := by
  funext i
  refine Fin.addCases (motive := fun j =>
    rankProbePivot (phasePivotSource n p) z j = phasePivot p z j) ?_ ?_ i
  · intro j
    simpa only [rankProbePivot,phasePivotSource,Fin.addCases_left,phasePivot,phasePack,Fin.append_left]
      using (pivot_eq_project (q:=1) z j).symm
  · intro j
    refine Fin.cases (motive := fun k : Fin (2*p+1) =>
      rankProbePivot (phasePivotSource n p) z (k.natAdd (3*n+1+4*1)) =
        phasePivot p z (k.natAdd (3*n+1+4*1))) ?_ ?_ j
    · simp only [rankProbePivot,phasePivotSource,Fin.addCases_right,Sum.elim_inl,phasePivot,
        phasePack,Fin.append_right,Fin.cons_zero,id_eq]
    · intro k
      simp only [rankProbePivot,phasePivotSource,Fin.addCases_right,Sum.elim_inl,phasePivot,
        phasePack,Fin.append_right,Fin.cons_succ,id_eq]

private theorem clock_cap (X : PhaseWord n p) : hammingWeight (phaseClock X) ≤ 2*p :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- The clock runs to completion before the score of the active phase. -/
def phaseScore (S : Word n 1 → ℕ) (X : PhaseWord n p) : ℕ :=
  if phaseBit X then 2*p+S (phaseBase X) else hammingWeight (phaseClock X)

private theorem phaseScore_mono {S : Word n 1 → ℕ} (mono : Monotone S) :
    Monotone (phaseScore (p:=p) S) := by
  intro X Y order
  have phaseOrder := order (phaseIndex n p)
  change phaseBit X ≤ phaseBit Y at phaseOrder
  cases bx : phaseBit X <;> cases byy : phaseBit Y
  · have clocks : phaseClock X ≤ phaseClock Y := fun i => order (clockIndex n p i)
    simpa [phaseScore,bx,byy] using hammingWeight_mono clocks
  · simpa [phaseScore,bx,byy] using (clock_cap X).trans (Nat.le_add_right _ _)
  · rw [bx,byy] at phaseOrder
    exact False.elim ((by decide : ¬ ((true : Bool) ≤ false)) phaseOrder)
  · have bases : phaseBase X ≤ phaseBase Y := fun i => order (i.castAdd (2*p+1))
    simpa [phaseScore,bx,byy] using Nat.add_le_add_left (mono bases) (2*p)

private theorem phaseScore_parity {S : Word n 1 → ℕ}
    (parity : ∀ X, S X % 2 = (target h X).toNat) (X : PhaseWord n p) :
    phaseScore S X % 2 = (phaseTarget h X).toNat := by
  cases bit : phaseBit X
  · rcases Nat.mod_two_eq_zero_or_one (hammingWeight (phaseClock X)) with even | odd
    · simp [phaseScore,phaseTarget,bit,even]
    · simp [phaseScore,phaseTarget,bit,odd]
  · simp [phaseScore,phaseTarget,bit]
    have value := parity (phaseBase X)
    omega

private theorem phaseScore_cap {S : Word n 1 → ℕ} {k : ℕ}
    (cap : ∀ X, S X ≤ k) (X : PhaseWord n p) : phaseScore S X ≤ 2*p+k := by
  cases bit : phaseBit X
  · simpa [phaseScore,bit] using (clock_cap X).trans (Nat.le_add_right _ _)
  · simpa [phaseScore,bit] using Nat.add_le_add_left (cap (phaseBase X)) (2*p)

private theorem phase_drop_le_rank (X : PhaseWord n p) :
    dropCount (phaseTarget h) X ≤ phaseScore (dropScore (target h)) X/2 := by
  have mono : Monotone (phaseScore (p:=p) (dropScore (target h))) :=
    phaseScore_mono (dropScore_mono _)
  apply dropCount_le_rank _ (fun _ _ order => Nat.div_le_div_right (mono order)) ?_ X
  intro A B order yes no
  have aParity := phaseScore_parity (dropScore_parity (target h)) A
  have bParity := phaseScore_parity (dropScore_parity (target h)) B
  simp only [yes,no,Bool.toNat_true,Bool.toNat_false] at aParity bParity
  have grows := mono order
  omega

private theorem phase_drop_le (mono : Monotone h) (X : PhaseWord n p) :
    dropCount (phaseTarget h) X ≤ p+1 := by
  have baseCap (Y : Word n 1) : dropScore (target h) Y ≤ 3 := by
    simpa [maximumDrops,target_dropCount (q:=1) mono] using dropScore_le (target h) Y
  have cap := phaseScore_cap baseCap X
  have bound := phase_drop_le_rank (h:=h) X
  omega

private def clockPrefix (p k : ℕ) : Fin (2*p) → Bool := fun i => decide (i.val < k)

private theorem clockPrefix_mono (p : ℕ) : Monotone (clockPrefix p) := by
  intro j k order i
  exact Bool.le_iff_imp.mpr fun bit => decide_eq_true ((of_decide_eq_true bit).trans_le order)

private theorem clockPrefix_weight {k : ℕ} (room : k ≤ 2*p) :
    hammingWeight (clockPrefix p k) = k := by
  unfold hammingWeight
  rw [show Finset.univ.filter (fun i => clockPrefix p k i = true) =
      (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb room) from ?_]
  · simp
  · apply Finset.ext
    intro i
    rw [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨_,small⟩
      exact ⟨⟨i.val,of_decide_eq_true small⟩,Finset.mem_univ _,Fin.ext rfl⟩
    · rintro ⟨j,_,rfl⟩
      exact ⟨Finset.mem_univ _,decide_eq_true j.isLt⟩

private def fillerPath (n p : ℕ) (j : Fin (2*p)) : PhaseWord n p :=
  phasePack (fun _ => false) false (clockPrefix p (j.val+1))

private def activeWord (p : ℕ) (X : Word n 1) : PhaseWord n p :=
  phasePack X true (fun _ => true)

private theorem filler_mono : Monotone (fillerPath n p) :=
  fun _ _ order => phasePack_mono le_rfl le_rfl (clockPrefix_mono p (Nat.succ_le_succ order))

private theorem active_mono : Monotone (activeWord p (n:=n)) :=
  fun _ _ order => phasePack_mono order le_rfl le_rfl

private theorem filler_le_active (j : Fin (2*p)) (X : Word n 1) :
    fillerPath n p j ≤ activeWord p X :=
  phasePack_mono (fun _ => Bool.false_le _) (by decide) (fun _ => Bool.le_true _)

private theorem target_filler (j : Fin (2*p)) :
    phaseTarget h (fillerPath n p j) = decide (j.val % 2 = 0) := by
  simp only [phaseTarget,fillerPath,phaseClock_pack,phaseBit_pack,ite_false,
    Bool.false_eq_true,clockPrefix_weight (Nat.succ_le_of_lt j.isLt)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem target_active (X : Word n 1) : phaseTarget h (activeWord p X) = target h X := by
  simp [phaseTarget,activeWord]

private def combinedPath (p : ℕ) (tail : Fin 2 → Word n 1) (j : Fin (2*(p+1))) :
    PhaseWord n p :=
  if head : j.val < 2*p then fillerPath n p ⟨j.val,head⟩
  else activeWord p (tail ⟨j.val-2*p,by have := j.isLt; omega⟩)

private theorem combined_mono {tail : Fin 2 → Word n 1} (grows : Monotone tail) :
    Monotone (combinedPath p tail) := by
  intro j k order
  change j.val ≤ k.val at order
  by_cases laterHead : k.val < 2*p
  · have earlierHead := order.trans_lt laterHead
    simp only [combinedPath,dite_eq_left laterHead,dite_eq_left earlierHead]
    exact filler_mono order
  · by_cases earlierHead : j.val < 2*p
    · simp only [combinedPath,dite_eq_left earlierHead,dite_eq_right laterHead]
      exact filler_le_active _ _
    · simp only [combinedPath,dite_eq_right earlierHead,dite_eq_right laterHead]
      exact active_mono (grows (Nat.sub_le_sub_right order _))

private theorem combined_le {tail : Fin 2 → Word n 1} {X : Word n 1}
    (upper : ∀ i, tail i ≤ X) (j : Fin (2*(p+1))) :
    combinedPath p tail j ≤ activeWord p X := by
  unfold combinedPath
  split
  · exact filler_le_active _ _
  · exact active_mono (upper _)

private theorem combined_parity {tail : Fin 2 → Word n 1}
    (parity : ∀ i, target h (tail i) = decide (i.val % 2 = 0)) (j : Fin (2*(p+1))) :
    phaseTarget h (combinedPath p tail j) = decide (j.val % 2 = 0) := by
  unfold combinedPath
  split
  · exact target_filler _
  next tailIndex =>
    have sameMod : (j.val-2*p)%2 = j.val%2 := by omega
    simp only [target_active,parity,sameMod]

private theorem pairs_of_path {r : ℕ} {f : PhaseWord n p → Bool} {A B : PhaseWord n p}
    (ends : A ≤ B) (path : Fin (2*r) → PhaseWord n p) (grows : Monotone path)
    (lower : ∀ j, A ≤ path j) (upper : ∀ j, path j ≤ B)
    (parity : ∀ j, f (path j) = decide (j.val % 2 = 0)) :
    HasRankDropPairs f r A B := by
  refine ⟨ends,path ∘ dropBefore,path ∘ dropAfter,?_,?_⟩
  · intro i
    refine ⟨lower _,grows (by change 2*i.val ≤ 2*i.val+1; omega),upper _,?_,?_⟩
    · change f (path (dropBefore i)) = true
      rw [parity,dropBefore_val]
      exact decide_eq_true (by omega)
    · change f (path (dropAfter i)) = false
      rw [parity,dropAfter_val]
      exact decide_eq_false (by omega)
  · intro i j earlier
    apply grows
    change 2*i.val+1 ≤ 2*j.val
    change i.val < j.val at earlier
    omega

theorem phase_target_positive_pairs (z : Fin n → Bool) (yes : h z = true) :
    HasRankDropPairs (phaseTarget (p:=p) h) (p+1) (fun _ => false)
      (rankProbePivot (phasePivotSource n p) z) := by
  rw [phasePivot_eq_probe]
  exact pairs_of_path (fun _ => Bool.false_le _) (combinedPath p (leftPath 1 z))
    (combined_mono (leftPath_mono z)) (fun _ _ => Bool.false_le _)
    (combined_le (leftPath_le_pivot (q:=1) z)) (combined_parity (target_leftPath (q:=1) yes))

theorem phase_target_negative_pairs (z : Fin n → Bool) (no : h z = false) :
    HasRankDropPairs (phaseTarget (p:=p) h) 1 (rankProbePivot (phasePivotSource n p) z)
      (fun _ => true) := by
  rw [phasePivot_eq_probe]
  exact pairs_of_path (fun _ => Bool.le_true _) (fun j => activeWord p (rightPath 1 z j))
    (active_mono.comp (rightPath_mono z)) (fun j => active_mono (pivot_le_rightPath z j))
    (fun _ _ => Bool.le_true _) (fun j => (target_active _).trans (target_rightPath no j))

private theorem certificate_of_path {r : ℕ} {f : PhaseWord n p → Bool} {X : PhaseWord n p}
    (path : Fin (2*r) → PhaseWord n p) (grows : Monotone path) (upper : ∀ j, path j ≤ X)
    (parity : ∀ j, f (path j) = decide (j.val % 2 = 0)) : DropCertificate f X path := by
  refine ⟨grows,upper,fun i => ?_⟩
  rw [parity,parity,dropBefore_val,dropAfter_val]
  exact ⟨decide_eq_true (by omega),decide_eq_false (by omega)⟩

/-- The filler adds exactly p descents to the single-descent target. -/
theorem phase_target_dropCount (mono : Monotone h) :
    dropCount (phaseTarget (p:=p) h) (fun _ => true) = p+1 := by
  apply le_antisymm (phase_drop_le mono _)
  apply (exists_dropCertificate_iff_le_dropCount _ _ _).mp
  let z : Fin n → Bool := fun _ => false
  cases bit : h z
  · exact ⟨_,certificate_of_path (combinedPath p (rightPath 1 z))
      (combined_mono (rightPath_mono z)) (fun _ _ => Bool.le_true _)
      (combined_parity (target_rightPath (q:=1) bit))⟩
  · exact ⟨_,certificate_of_path (combinedPath p (leftPath 1 z))
      (combined_mono (leftPath_mono z)) (fun _ _ => Bool.le_true _)
      (combined_parity (target_leftPath (q:=1) bit))⟩

theorem phase_target_dropCount_pivot (mono : Monotone h) (z : Fin n → Bool) :
    dropCount (phaseTarget h) (phasePivot p z) = p+(h z).toNat := by
  cases bit : h z
  · simp only [Bool.toNat_false,Nat.add_zero]
    apply le_antisymm
    · have bound := phase_drop_le_rank (h:=h) (phasePivot p z)
      have base : dropCount (target h) (pivot 1 z) = 0 := by
        simpa [bit] using target_dropCount_pivot (q:=1) mono z
      have score : phaseScore (dropScore (target h)) (phasePivot p z) =
          2*p+(target h (pivot 1 z)).toNat := by
        simp [phaseScore,phasePivot,dropScore,base]
      rw [score] at bound
      have cap : (target h (pivot 1 z)).toNat ≤ 1 := by cases target h (pivot 1 z) <;> decide
      omega
    · apply (exists_dropCertificate_iff_le_dropCount _ _ _).mp
      exact ⟨_,certificate_of_path (fillerPath n p) filler_mono
        (fun j => filler_le_active j (pivot 1 z)) target_filler⟩
  · simp only [Bool.toNat_true]
    apply le_antisymm (phase_drop_le mono _)
    apply (exists_dropCertificate_iff_le_dropCount _ _ _).mp
    exact ⟨_,certificate_of_path (combinedPath p (leftPath 1 z))
      (combined_mono (leftPath_mono z)) (combined_le (leftPath_le_pivot (q:=1) z))
      (combined_parity (target_leftPath (q:=1) bit))⟩

private theorem fits_same {m : ℕ} {P Q : (Fin m → Bool) → Prop}
    (fits : MonotoneDecides a P) (equiv : ∀ X, P X ↔ Q X) : MonotoneDecides a Q := by
  obtain ⟨C,admit,mono,value⟩ := fits
  exact ⟨C,admit,mono,fun X => (value X).trans (equiv X)⟩

private theorem fits_larger {m : ℕ} {P : (Fin m → Bool) → Prop}
    (fits : MonotoneDecides a P) (cap : a ≤ b) : MonotoneDecides b P := by
  obtain ⟨C,admit,mono,value⟩ := fits
  exact ⟨C,⟨admit.1,admit.2.1,admit.2.2.1,admit.2.2.2.trans cap⟩,mono,value⟩

private theorem fits_var {m : ℕ} (i : Fin m) :
    MonotoneDecides 0 (fun X : Fin m → Bool => X i = true) := by
  let C : Circuit := ⟨[],i.val⟩
  refine ⟨C,⟨by simp [C,FanInTwo],by simp [C,PEqualNP.MetaComplexity.NestedCover.ReadsBack],
    ?_,by simp [C,Circuit.size]⟩,by simp [C,Monotone2],?_⟩
  · have := i.isLt
    change i.val < m+2+0
    omega
  · intro X
    change (input X).getD i.val false = true ↔ X i = true
    rw [input,List.getD_append _ _ _ _ (by simp)]
    simp

private theorem fits_binary {m : ℕ} (any : Bool) {P Q : (Fin m → Bool) → Prop}
    (left : MonotoneDecides a P) (right : MonotoneDecides a Q) :
    MonotoneDecides (2*(a+1)) (fun X => if any then P X ∨ Q X else P X ∧ Q X) := by
  classical
  let test (i : Fin 2) (X : Fin m → Bool) := if i = 0 then P X else Q X
  have each (i : Fin 2) : MonotoneDecides a (test i) := by
    fin_cases i
    · exact fits_same left (fun X => by simp [test])
    · exact fits_same right (fun X => by simp [test])
  cases any
  · have built := monotone_decides_forall test each
    rw [Fintype.card_fin] at built
    refine fits_same built (fun X => ?_)
    change (∀ i, test i X) ↔ P X ∧ Q X
    constructor
    · exact fun yes => ⟨by simpa [test] using yes 0,by simpa [test] using yes 1⟩
    · rintro ⟨yes,no⟩ i
      fin_cases i <;> simp [test,yes,no]
  · have built := monotone_decides_exists test each
    rw [Fintype.card_fin] at built
    refine fits_same built (fun X => ?_)
    change (∃ i, test i X) ↔ P X ∨ Q X
    constructor
    · rintro ⟨i,yes⟩
      fin_cases i
      · exact Or.inl (by simpa [test] using yes)
      · exact Or.inr (by simpa [test] using yes)
    · rintro (yes | no)
      · exact ⟨0,by simpa [test] using yes⟩
      · exact ⟨1,by simpa [test] using no⟩

private def clockBudget (p : ℕ) : ℕ := (2*p)*(2*p-1)

private theorem clock_threshold (k : ℕ) :
    MonotoneDecides (clockBudget p) (fun X : PhaseWord n p => k ≤ hammingWeight (phaseClock X)) := by
  change MonotoneDecides (clockBudget p) (fun X : PhaseWord n p =>
    k ≤ (Finset.univ.filter fun i : Fin (2*p) => X (clockIndex n p i) = true).card)
  simpa only [clockBudget,Nat.mul_zero,Nat.zero_add] using monotone_decides_count_ge
    (fun (i : Fin (2*p)) (X : PhaseWord n p) => X (clockIndex n p i))
    (fun i => fits_var (clockIndex n p i)) k

private def subBudget (n p g : ℕ) : ℕ := scoreThresholdBudget n 1 g+clockBudget p

def phaseThresholdBudget (n p g : ℕ) : ℕ := 2*(subBudget n p g+1)

private theorem phase_thresholds (S : Word n 1 → ℕ)
    (base : ∀ k, MonotoneComputes (scoreThresholdBudget n 1 g) (fun X => decide (k ≤ S X)))
    (k : ℕ) : MonotoneComputes (phaseThresholdBudget n p g)
      (fun X : PhaseWord n p => decide (k ≤ phaseScore S X)) := by
  classical
  have active : MonotoneDecides (subBudget n p g) (fun X : PhaseWord n p => phaseBit X = true) :=
    fits_larger (fits_var (phaseIndex n p)) (Nat.zero_le _)
  by_cases inClock : k ≤ 2*p
  · have pass := fits_larger (clock_threshold (n:=n) (p:=p) k)
      (Nat.le_add_left (clockBudget p) (scoreThresholdBudget n 1 g))
    have built := fits_binary true active pass
    refine fits_same built (fun X => ?_)
    have enough : k ≤ 2*p+S (phaseBase X) := inClock.trans (Nat.le_add_right _ _)
    cases phase : phaseBit X <;> simp [phaseScore,phase,enough]
  · let ports (i : Fin (3*n+1+4*1)) : Bool ⊕ Fin ((3*n+1+4*1)+(2*p+1)) :=
      .inr (i.castAdd (2*p+1))
    have evaluated := (base (k-2*p)).rankProbe ports
    have pass : MonotoneDecides (subBudget n p g)
        (fun X : PhaseWord n p => k-2*p ≤ S (phaseBase X)) := by
      refine fits_larger (fits_same evaluated ?_) (Nat.le_add_right _ _)
      intro X
      have sameBase : rankProbePivot ports X = phaseBase X := rfl
      simp only [sameBase,decide_eq_true_eq]
    have built := fits_binary false active pass
    refine fits_same built (fun X => ?_)
    cases phase : phaseBit X
    · have notEnough : ¬ k ≤ hammingWeight (phaseClock X) :=
        fun enough => inClock (enough.trans (clock_cap X))
      simp [phaseScore,phase,notEnough]
    · simp [phaseScore,phase]
      omega

theorem phase_exists_cheap_score (source : Cb (Fin n) g h) :
    ∃ S : PhaseWord n p → ℕ, (∀ X, S X ≤ 2*(p+2)) ∧
      (∀ X, S X % 2 = (phaseTarget h X).toNat) ∧
      ∀ k, MonotoneComputes (phaseThresholdBudget n p g) (fun X => decide (k ≤ S X)) := by
  obtain ⟨S,range,parity,thresholds⟩ := exists_cheap_score (q:=1) source
  refine ⟨phaseScore S,?_,phaseScore_parity parity,phase_thresholds S thresholds⟩
  intro X
  have := phaseScore_cap range X
  omega

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
