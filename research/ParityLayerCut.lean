import CriticalParityPath
import CriticalScoreCompiler
import PromisedThirdCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

variable {n K t g h : ℕ}
variable {f c : (Fin n → Bool) → Bool}

/-- The layer of a word, as an index into the predicates for its weights. -/
def cubeLayer (X : Fin n → Bool) : Fin (n+1) :=
  ⟨hammingWeight X, Nat.lt_succ_of_le (by
    simpa [hammingWeight] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
      (fun i => X i = true))⟩

def parityLayerCut (I : Fin (n+1) → (Fin n → Bool) → Bool) (X : Fin n → Bool) : Bool :=
  I (cubeLayer X) X

/-- Consecutive interpolants of the parity-edge relations give one cut. -/
theorem parityLayerCut_valid (I : Fin (n+1) → (Fin n → Bool) → Bool)
    (start : I 0 (fun _ => false) = true)
    (finish : I (Fin.last n) (fun _ => true) = false)
    (step : ∀ ⦃X Y⦄, ParityStep f X Y → I (cubeLayer X) X ≤ I (cubeLayer Y) Y) :
    CriticalCut f (parityLayerCut I) := by
  have zero : cubeLayer (fun _ : Fin n => false) = 0 := by
    apply Fin.ext
    simp [cubeLayer,hammingWeight]
  have top : cubeLayer (fun _ : Fin n => true) = Fin.last n := by
    apply Fin.ext
    simp [cubeLayer,hammingWeight]
  exact ⟨by simpa only [parityLayerCut,zero] using start,
    by simpa only [parityLayerCut,top] using finish,
    fun _ _ order next lo hi => step ⟨order,next,lo,hi⟩⟩

def parityLayerCutBudget (n h : ℕ) : ℕ :=
  (n+1)*(h+2*hammingWeightThresholdBudget n+3)+(n+1)+1

/-- Assemble the cut by disjoining layer predicates guarded by exact weight. -/
theorem cb_parityLayerCut (I : Fin (n+1) → (Fin n → Bool) → Bool)
    (compiled : ∀ j, Cb (Fin n) h (I j)) :
    Cb (Fin n) (parityLayerCutBudget n h) (parityLayerCut I) := by
  let test (j : Fin (n+1)) (X : Fin n → Bool) : Bool :=
    (decide (j.val ≤ hammingWeight X) && !(decide (j.val+1 ≤ hammingWeight X))) && I j X
  have cases (j : Fin (n+1)) :
      Cb (Fin n) (h+2*hammingWeightThresholdBudget n+3) (test j) := by
    let lower := cb_hammingWeight_threshold n j.val
    let upper := cb_hammingWeight_threshold n (j.val+1)
    exact ((lower.and upper.not).and (compiled j)).mono (by omega)
  have all := Cb.bigOr cases
  rw [Fintype.card_fin] at all
  apply all.congr
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,test,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,parityLayerCut]
  constructor
  · rintro ⟨j,⟨lower,upper⟩,selected⟩
    have index : j = cubeLayer X := Fin.ext (by change j.val = hammingWeight X; omega)
    rwa [← index]
  · intro selected
    exact ⟨cubeLayer X,⟨by simp [cubeLayer],by simp [cubeLayer]⟩,selected⟩

def criticalCutThirdBudget (n K g h : ℕ) : ℕ :=
  tripleRankRoundGateBudget K (bandGateBudget n 1 (criticalCutThresholdBudget n g h))

/-- At the critical arity, an ordinary cut circuit compiles to the
same calibrated one-third profile on the entire cube. -/
theorem promisedThirdTriple_of_criticalCut (positive : 0 < K) (limit : K+1 ≤ 2^t)
    (shape : n+1 = 6*K) (bottom : f (fun _ => false) = true)
    (cut : CriticalCut f c) (source : Cb (Fin n) g f) (classifier : Cb (Fin n) h c) :
    PromisedThirdTriple (fun _ => True) f (criticalCutThirdBudget n K g h) t := by
  let S := criticalScoreOfCut f c
  have cap (X : Fin n → Bool) : S X ≤ 6*K-1 := by
    have rank := criticalRankOfCut_lt f c cut (M:=3*K) (by omega) X
    change S X / 2 < 3*K at rank
    omega
  have parity (X : Fin n → Bool) (_ : True) : S X%2 = (f X).toNat :=
    criticalScoreOfCut_parity f c cut X
  have base : S (fun _ => false)%2=1 := by
    simpa only [bottom,Bool.toNat_true] using parity (fun _ => false) trivial
  have tests (k : ℕ) : MonotoneComputes (bandGateBudget n 1 (criticalCutThresholdBudget n g h))
      (fun X => decide (k ≤ S X)) := by
    by_cases p : 0 < k
    · exact monotone_criticalScore_threshold cut p source classifier
    · have zero : k = 0 := by omega
      subst k
      simpa only [Nat.zero_le,decide_true] using (NotTranscript.monotone_const (n:=n) true).mono
        (Nat.zero_le (bandGateBudget n 1 (criticalCutThresholdBudget n g h)))
  exact promisedThirdTriple_of_score positive limit S cap parity trivial base tests

/-- A coherent sequence with ordinary circuits supplies calibrated lists. -/
theorem promisedThirdTriple_of_parityLayerCircuits (positive : 0 < K) (limit : K+1 ≤ 2^t)
    (shape : n+1 = 6*K) (bottom : f (fun _ => false) = true)
    (source : Cb (Fin n) g f) (I : Fin (n+1) → (Fin n → Bool) → Bool)
    (start : I 0 (fun _ => false) = true)
    (finish : I (Fin.last n) (fun _ => true) = false)
    (step : ∀ ⦃X Y⦄, ParityStep f X Y → I (cubeLayer X) X ≤ I (cubeLayer Y) Y)
    (compiled : ∀ j, Cb (Fin n) h (I j)) :
    PromisedThirdTriple (fun _ => True) f
      (criticalCutThirdBudget n K g (parityLayerCutBudget n h)) t :=
  promisedThirdTriple_of_criticalCut positive limit shape bottom
    (parityLayerCut_valid I start finish step) source (cb_parityLayerCut I compiled)

end PEqualNP.ResolutionCover.SliceComparator
