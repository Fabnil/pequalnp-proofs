import ExactClockTarget
import ParityLayerCut

namespace PEqualNP.ResolutionCover.SliceComparator.ExactClock

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {n L K t g : ℕ} {h : (Fin n → Bool) → Bool}

/-- Round the data weight down to the preceding even integer before adding
the clock and the data predicate. -/
def calibratedScore (h : (Fin n → Bool) → Bool) (X : Word n L) : ℕ :=
  hammingWeight (clock X) + 2*((hammingWeight (data X)-1)/2) + 1 + (h (data X)).toNat

theorem calibratedScore_mono (mono : Monotone h) :
    Monotone (calibratedScore (L:=L) h) := by
  intro X Y order
  have dataOrder : data X ≤ data Y := fun i => order _
  have clockOrder : clock X ≤ clock Y := fun i => order _
  have dataWeight := hammingWeight_mono dataOrder
  have clockWeight := hammingWeight_mono clockOrder
  have labels := mono dataOrder
  have last : (h (data X)).toNat ≤ (h (data Y)).toNat := by
    cases first : h (data X) <;> cases second : h (data Y) <;> simp_all [Bool.le_iff_imp]
  unfold calibratedScore
  omega

theorem calibratedScore_parity (h : (Fin n → Bool) → Bool) (X : Word n L) :
    calibratedScore h X % 2 = (target h X).toNat := by
  rcases Nat.mod_two_eq_zero_or_one (hammingWeight (clock X)) with even | odd
  · cases value : h (data X) <;>
      simp [calibratedScore, target, value, even] <;> omega
  · cases value : h (data X) <;>
      simp [calibratedScore, target, value, odd] <;> omega

private theorem dataZero_of_weightZero (X : Word n L) (empty : hammingWeight (data X) = 0) :
    data X = fun _ => false := by
  symm
  apply eq_of_le_of_hammingWeight_eq (fun i => Bool.false_le (data X i))
  simp [hammingWeight, ← empty]

private theorem label_false_of_weightZero (bottom : h (fun _ => false) = false)
    (X : Word n L) (empty : hammingWeight (data X) = 0) : h (data X) = false := by
  rw [dataZero_of_weightZero X empty, bottom]

theorem calibratedScore_bottom (bottom : h (fun _ => false) = false) :
    calibratedScore (L:=L) h (fun _ => false) = 1 := by
  unfold calibratedScore
  rw [show h (data (fun _ : Fin (n+L) => false)) = false from bottom]
  simp [data, clock, hammingWeight]

theorem calibratedScore_top (positive : 0 < n) (even : n%2 = 0)
    (top : h (fun _ => true) = true) : calibratedScore (L:=L) h (fun _ => true) = n+L := by
  unfold calibratedScore
  rw [show h (data (fun _ : Fin (n+L) => true)) = true from top]
  simp [data, clock, hammingWeight]
  omega

theorem calibratedScore_bounds (bottom : h (fun _ => false) = false) (X : Word n L) :
    hammingWeight X-1 ≤ calibratedScore h X ∧ calibratedScore h X ≤ hammingWeight X+1 := by
  rw [weight_split X]
  unfold calibratedScore
  by_cases empty : hammingWeight (data X) = 0
  · rw [label_false_of_weightZero bottom X empty]
    simp [empty]
    omega
  · cases value : h (data X) <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

def calibratedCut (h : (Fin n → Bool) → Bool) (X : Word n L) : Bool :=
  decide (hammingWeight X+1 ≤ calibratedScore h X)

theorem calibratedCut_true_iff (bottom : h (fun _ => false) = false) (X : Word n L) :
    calibratedCut h X = true ↔
      hammingWeight (data X) = 0 ∨ hammingWeight (data X)%2 = 1 ∧ h (data X) = true := by
  unfold calibratedCut
  rw [decide_eq_true_eq, weight_split X]
  unfold calibratedScore
  by_cases empty : hammingWeight (data X) = 0
  · simp [empty, label_false_of_weightZero bottom X empty]
  · cases h (data X) <;> simp [empty] <;> omega

theorem calibratedCut_valid (positive : 0 < n) (even : n%2 = 0)
    (bottom : h (fun _ => false) = false) (top : h (fun _ => true) = true)
    (mono : Monotone h) : CriticalCut (target (L:=L) h) (calibratedCut h) := by
  constructor
  · unfold calibratedCut
    rw [calibratedScore_bottom bottom]
    simp [hammingWeight]
  · unfold calibratedCut
    rw [calibratedScore_top positive even top]
    simp [hammingWeight]
  · intro X Y order next onX onY
    apply Bool.le_iff_imp.mpr
    unfold calibratedCut
    simp only [decide_eq_true_eq]
    intro chosen
    have follow := calibratedScore_mono mono order
    have pX := calibratedScore_parity h X
    have pY := calibratedScore_parity h Y
    unfold OnParity at onX onY
    rw [onX] at pX
    rw [onY] at pY
    rcases Nat.mod_two_eq_zero_or_one (hammingWeight X) with low | low
    · have high : hammingWeight Y%2 = 1 := by omega
      simp [low] at pX
      simp [high] at pY
      omega
    · have high : hammingWeight Y%2 = 0 := by omega
      simp [low] at pX
      simp [high] at pY
      omega

private theorem cb_dataWeight_zero (n L : ℕ) :
    Cb (Fin (n+L)) (n+2) (fun X => decide (hammingWeight (data X) = 0)) := by
  have any := Cb.bigOr (fun i : Fin n => Cb.var (i.castAdd L))
  rw [Fintype.card_fin] at any
  apply (any.not.mono (S':=n+2) (by omega)).congr
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, hammingWeight,
    Finset.card_eq_zero, not_exists]
  change (∀ i : Fin n, ¬ data X i = true) ↔
    (Finset.univ.filter (fun i : Fin n => data X i = true)) = ∅
  rw [Finset.filter_eq_empty_iff]
  exact ⟨fun empty i _ => empty i, fun empty i => empty (Finset.mem_univ i)⟩

def calibratedCutBudget (n g : ℕ) : ℕ := g+5*n+5

/-- Only the data bits are read by this cut. -/
theorem cb_calibratedCut (bottom : h (fun _ => false) = false) (source : Cb (Fin n) g h) :
    Cb (Fin (n+L)) (calibratedCutBudget n g) (calibratedCut (L:=L) h) := by
  have odd := Cb.bigXor (s:=0) (φ:=fun (i : Fin n) (X : Word n L) => X (i.castAdd L))
    (fun i => Cb.var (i.castAdd L))
  rw [Fintype.card_fin] at odd
  have lifted := Cmp.sel (fun (i : Fin n) => i.castAdd L) source
  have built := (cb_dataWeight_zero n L).or (odd.and lifted)
  apply (built.mono (S':=calibratedCutBudget n g) (by unfold calibratedCutBudget; omega)).congr
  intro X
  apply Bool.eq_iff_iff.mpr
  rw [calibratedCut_true_iff bottom]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rfl

def calibratedTripleBudget (n L K g : ℕ) : ℕ :=
  criticalCutThirdBudget (n+L) K (g+4*L+6) (calibratedCutBudget n g)

theorem target_has_calibrated_triple (positive : 0 < K) (limit : K+1 ≤ 2^t)
    (shape : n+L+1 = 6*K) (dataPos : 0 < n) (dataEven : n%2 = 0)
    (bottom : h (fun _ => false) = false) (top : h (fun _ => true) = true)
    (mono : Monotone h) (source : Cb (Fin n) g h) :
    PromisedThirdTriple (fun _ => True) (target (L:=L) h) (calibratedTripleBudget n L K g) t := by
  have start : target (L:=L) h (fun _ => false) = true := by
    unfold target
    rw [show h (data (fun _ : Fin (n+L) => false)) = false from bottom]
    simp [clock, hammingWeight]
  exact promisedThirdTriple_of_criticalCut positive limit shape start
    (calibratedCut_valid dataPos dataEven bottom top mono) (cb_target source)
    (cb_calibratedCut bottom source)

theorem target_has_calibrated_triple_at_budget (large : 2 ≤ K) (limit : K+1 ≤ 2^t)
    {H : (Fin (2*K-2) → Bool) → Bool}
    (bottom : H (fun _ => false) = false) (top : H (fun _ => true) = true)
    (mono : Monotone H) (source : Cb (Fin (2*K-2)) g H) :
    PromisedThirdTriple (fun _ => True) (target (L:=4*K+1) H)
      (calibratedTripleBudget (2*K-2) (4*K+1) K g) t :=
  target_has_calibrated_triple (by omega) limit (by omega) (by omega) (by omega)
    bottom top mono source

end PEqualNP.ResolutionCover.SliceComparator.ExactClock
