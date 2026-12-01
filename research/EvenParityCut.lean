import ParityReachInterval
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {n g h : ℕ} {f d : (Fin n → Bool) → Bool}

def clearCoordinate (X : Fin n → Bool) (j : Fin n) : Fin n → Bool :=
  Function.update X j false

theorem clearCoordinate_le (X : Fin n → Bool) (j : Fin n) : clearCoordinate X j ≤ X := by
  intro i
  by_cases atCoordinate : i = j
  · subst i
    simp [clearCoordinate]
  · simp [clearCoordinate,Function.update_of_ne atCoordinate]

theorem clearCoordinate_weight (X : Fin n → Bool) (j : Fin n) (on : X j = true) :
    hammingWeight (clearCoordinate X j)+1 = hammingWeight X := by
  let positive := Finset.univ.filter (fun i : Fin n => X i = true)
  have support : Finset.univ.filter (fun i => clearCoordinate X j i = true) = positive.erase j := by
    ext i
    simp only [positive,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
    by_cases atCoordinate : i = j
    · subst i
      simp [clearCoordinate]
    · simp [clearCoordinate,atCoordinate]
  have hit : j ∈ positive := by simp [positive,on]
  rw [hammingWeight,support]
  exact Finset.card_erase_add_one hit

/-- Recover the lower endpoint of a one-bit ascent by clearing its changed coordinate. -/
theorem exists_clearCoordinate_of_unit {X Y : Fin n → Bool} (ordered : X ≤ Y)
    (next : hammingWeight Y = hammingWeight X+1) :
    ∃ j, Y j = true ∧ clearCoordinate Y j = X := by
  have different : X ≠ Y := by
    intro same
    rw [same] at next
    omega
  obtain ⟨j,unequal⟩ : ∃ j, X j ≠ Y j := by
    by_contra! same
    exact different (funext same)
  have coordinate : X j = false ∧ Y j = true := by
    have comparison := ordered j
    cases lo : X j <;> cases hi : Y j <;> simp_all [Bool.le_iff_imp]
  have subset : X ≤ clearCoordinate Y j := by
    intro i
    by_cases atCoordinate : i = j
    · subst i
      simp [clearCoordinate,coordinate.1]
    · simpa only [clearCoordinate,Function.update_of_ne atCoordinate] using ordered i
  have weight := clearCoordinate_weight Y j coordinate.2
  exact ⟨j,coordinate.2,(eq_of_le_of_hammingWeight_eq subset (by omega)).symm⟩

private def acceptsPredecessor (f d : (Fin n → Bool) → Bool) (X : Fin n → Bool) : Bool :=
  decide (∃ j, X j = true ∧ f (clearCoordinate X j) = true ∧ d (clearCoordinate X j) = true)

/-- Keep the cut on even inputs. An odd input is accepted when it has an
accepted true-labelled immediate predecessor. -/
def evenCutExtension (f d : (Fin n → Bool) → Bool) (X : Fin n → Bool) : Bool :=
  if hammingWeight X%2 = 0 then d X else acceptsPredecessor f d X

theorem evenCutExtension_at_even {X : Fin n → Bool} (even : hammingWeight X%2 = 0) :
    evenCutExtension f d X = d X := by
  simp [evenCutExtension,even]

theorem evenCutExtension_odd_true_iff {X : Fin n → Bool} (odd : hammingWeight X%2 ≠ 0) :
    evenCutExtension f d X = true ↔
      ∃ j, X j = true ∧ f (clearCoordinate X j) = true ∧ d (clearCoordinate X j) = true := by
  simp only [evenCutExtension,ite_eq_right odd,acceptsPredecessor,decide_eq_true_eq]

theorem evenCutExtension_odd_predecessor_iff {X : Fin n → Bool} (odd : hammingWeight X%2 ≠ 0) :
    evenCutExtension f d X = true ↔
      ∃ Y, Y ≤ X ∧ hammingWeight X = hammingWeight Y+1 ∧ f Y = true ∧ d Y = true := by
  rw [evenCutExtension_odd_true_iff odd]
  constructor
  · rintro ⟨j,on,left,right⟩
    exact ⟨clearCoordinate X j,clearCoordinate_le X j,(clearCoordinate_weight X j on).symm,left,right⟩
  · rintro ⟨Y,order,next,left,right⟩
    obtain ⟨j,on,eq⟩ := exists_clearCoordinate_of_unit order next
    exact ⟨j,on,by rwa [eq],by rwa [eq]⟩

theorem evenCutExtension_valid (oddArity : n%2 = 1)
    (bottom : d (fun _ => false) = true)
    (last : ∀ X, hammingWeight X+1 = n → f X = true → d X = false)
    (step : ∀ ⦃X Y⦄, X ≤ Y → hammingWeight Y = hammingWeight X+2 →
      hammingWeight X%2 = 0 → f X = true → f Y = true → d X ≤ d Y) :
    CriticalCut f (evenCutExtension f d) := by
  constructor
  · simpa [evenCutExtension,hammingWeight] using bottom
  · apply Bool.eq_false_of_not_eq_true
    intro accepted
    have topWeight : hammingWeight (fun _ : Fin n => true) = n := by simp [hammingWeight]
    have topOdd : hammingWeight (fun _ : Fin n => true)%2 ≠ 0 := by simp [topWeight,oddArity]
    obtain ⟨j,on,label,claimed⟩ := (evenCutExtension_odd_true_iff topOdd).mp accepted
    have atLast := (clearCoordinate_weight (fun _ : Fin n => true) j on).trans topWeight
    exact Bool.false_ne_true ((last _ atLast label).symm.trans claimed)
  · intro X Y ordered next parityX parityY
    apply Bool.le_iff_imp.mpr
    intro accepted
    by_cases even : hammingWeight X%2 = 0
    · have oddY : hammingWeight Y%2 ≠ 0 := by omega
      have label : f X = true := parityX.trans (decide_eq_true even)
      have inCut : d X = true := by rwa [evenCutExtension_at_even even] at accepted
      obtain ⟨j,on,recovered⟩ := exists_clearCoordinate_of_unit ordered next
      exact (evenCutExtension_odd_true_iff oddY).mpr
        ⟨j,on,by rwa [recovered],by rwa [recovered]⟩
    · have evenY : hammingWeight Y%2 = 0 := by omega
      have labelY : f Y = true := parityY.trans (decide_eq_true evenY)
      obtain ⟨j,on,label,found⟩ := (evenCutExtension_odd_true_iff even).mp accepted
      have preceding := clearCoordinate_weight X j on
      have gap : hammingWeight Y = hammingWeight (clearCoordinate X j)+2 := by omega
      have evenZ : hammingWeight (clearCoordinate X j)%2 = 0 := by omega
      have forwards := step ((clearCoordinate_le X j).trans ordered) gap evenZ label labelY
      rw [evenCutExtension_at_even evenY]
      exact Bool.le_iff_imp.mp forwards found

/-- If every odd input is legal, a comparable pair of legal even inputs
two weights apart is joined by a parity path. -/
theorem parityReach_of_even_gap_two (supported : ∀ X, hammingWeight X%2 = 1 → f X = false)
    {X Y : Fin n → Bool} (ordered : X ≤ Y) (gap : hammingWeight Y = hammingWeight X+2)
    (even : hammingWeight X%2 = 0) (left : f X = true) (right : f Y = true) :
    ParityReach f X Y := by
  apply parityReach_of_interval ordered
  intro Z fromX toY
  have low := hammingWeight_mono fromX
  have high := hammingWeight_mono toY
  by_cases first : hammingWeight Z = hammingWeight X
  · have equal := eq_of_le_of_hammingWeight_eq fromX first.symm
    simp [OnParity,← equal,left,even]
  · by_cases last : hammingWeight Z = hammingWeight Y
    · have equal := eq_of_le_of_hammingWeight_eq toY last
      have evenY : hammingWeight Y%2 = 0 := by omega
      simp [OnParity,equal,right,evenY]
    · have odd : hammingWeight Z%2 = 1 := by omega
      simp [OnParity,odd,supported Z odd]

private theorem cmp_clearCoordinate (j : Fin n) :
    Cmp (Fin n) (Fin n) 1 (fun X => clearCoordinate X j) := by
  let wire (i : Fin n) : Fin n ⊕ Unit := if i = j then .inr () else .inl i
  have checked := (Cmp.keep (Cb.const (ι:=Fin n) false)).comp (Cmp.wire wire)
  rw [Nat.add_zero] at checked
  apply checked.congr
  intro X i
  by_cases atCoordinate : i = j
  · subst i
    simp [wire,clearCoordinate]
  · simp [wire,clearCoordinate,atCoordinate]

private theorem cb_acceptsPredecessor (source : Cb (Fin n) g f) (cut : Cb (Fin n) h d) :
    Cb (Fin n) (n*(g+h+4)+1) (acceptsPredecessor f d) := by
  let branch (j : Fin n) (X : Fin n → Bool) :=
    X j && (f (clearCoordinate X j) && d (clearCoordinate X j))
  have computes (j : Fin n) : Cb (Fin n) (g+h+3) (branch j) := by
    let pinned := Cb.comp (cmp_clearCoordinate j) (source.and cut)
    exact ((Cb.var j).and pinned).mono (by omega)
  have compiled := Cb.bigOr computes
  rw [Fintype.card_fin] at compiled
  apply compiled.congr
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [acceptsPredecessor,decide_eq_true_eq,branch,Bool.and_eq_true]

def evenCutExtensionBudget (n g h : ℕ) : ℕ := (4*n+1)+(n*(g+h+4)+1)+h+4

/-- Ordinary gates implement the extension by one pinned check per coordinate. -/
theorem cb_evenCutExtension (source : Cb (Fin n) g f) (cut : Cb (Fin n) h d) :
    Cb (Fin n) (evenCutExtensionBudget n g h) (evenCutExtension f d) := by
  have parity := Cb.bigXor (ι:=Fin n) (I:=Fin n) (s:=0)
    (φ:=fun j X => X j) (fun j => Cb.var j)
  rw [Fintype.card_fin] at parity
  have odd : Cb (Fin n) (4*n+1) (fun X => decide (hammingWeight X%2=1)) :=
    parity.mono (by omega)
  apply (odd.mux (cb_acceptsPredecessor source cut) cut).congr
  intro X
  rcases Nat.mod_two_eq_zero_or_one (hammingWeight X) with even | odd
  · simp [evenCutExtension,even]
  · simp [evenCutExtension,odd]

end PEqualNP.ResolutionCover.SliceComparator
