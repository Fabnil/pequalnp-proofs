import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic

namespace PEqualNP.ResolutionCover.OrderedCounterExit

/-- Increments -1, 0, 1 give the maps 0013, 0123, 1233 on the four states. -/
def advance (d q : ℤ) : ℤ :=
  if q < 3 then max 0 (min 3 (q + d)) else 3

def follow : List ℤ → ℤ → ℤ
  | [], q => q
  | d :: tail, q => follow tail (advance d q)

private theorem advance_mono (d : ℤ) : Monotone (advance d) := by
  intro a b le
  by_cases small : b < 3
  · have ha : a < 3 := le.trans_lt small
    simpa only [advance, ite_eq_left small, ite_eq_left ha] using
      max_le_max_left 0 (min_le_min_left 3 (show a + d ≤ b + d by omega))
  · simp only [advance, ite_eq_right small]
    split <;> omega

private theorem advance_nonneg (d q : ℤ) : 0 ≤ advance d q := by
  unfold advance
  split <;> omega

private theorem follow_mono (word : List ℤ) : Monotone (follow word) := by
  induction word with
  | nil => exact monotone_id
  | cons d tail ih => exact ih.comp (advance_mono d)

private theorem follow_top (word : List ℤ) : follow word 3 = 3 := by
  induction word with
  | nil => rfl
  | cons d tail ih => simpa [follow, advance] using ih

/-- An exit from height 1 or 2 has score 1 at the top and -1 at the bottom. -/
def signal (height d : ℤ) : ℤ :=
  (height - 1) * (if d = 1 then 1 else 0) +
    (height - 2) * (if d = -1 then 1 else 0)

def signals (height : ℤ) : List ℤ → List ℤ
  | [] => []
  | d :: tail => signal height d :: signals (height + d) tail

def firstSignal : List ℤ → ℤ
  | [] => 0
  | a :: tail => if a = 0 then firstSignal tail else a

private theorem score_interior {height d : ℤ} (interior : 1 ≤ height ∧ height ≤ 2)
    (unit : -1 ≤ d ∧ d ≤ 1) :
    advance d height = height + d ∧
      signal height d = (if height + d = 3 then 1 else if height + d = 0 then -1 else 0) := by
  have heights : height = 1 ∨ height = 2 := by omega
  have steps : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases heights with rfl | rfl <;> rcases steps with rfl | rfl | rfl <;> decide

/-- Given a surviving nonnegative reference trajectory, the first exit
from the interior decides whether an interior start hits the top. -/
theorem top_iff_first_signal (word : List ℤ)
    (unit : ∀ d ∈ word, -1 ≤ d ∧ d ≤ 1) (base q : ℤ)
    (nonneg : 0 ≤ base) (safe : follow word base < 3) (interior : 1 ≤ q ∧ q ≤ 2) :
    follow word q = 3 ↔ 0 < firstSignal (signals q word) := by
  induction word generalizing base q with
  | nil => simp [follow, signals, firstSignal, show q ≠ 3 by omega]
  | cons d tail ih =>
    obtain ⟨lo, hi⟩ := unit d (List.mem_cons_self ..)
    obtain ⟨next, score⟩ := score_interior interior ⟨lo, hi⟩
    have safeTail : follow tail (advance d base) < 3 := safe
    simp only [follow, signals, firstSignal, next]
    by_cases top : q + d = 3
    · simp [top, score, follow_top]
    by_cases bottom : q + d = 0
    · have below : follow tail 0 < 3 :=
        (follow_mono tail (advance_nonneg d base)).trans_lt safeTail
      simp [bottom, score, below.ne]
    · simpa [score, top, bottom] using
        ih (fun v hv => unit v (List.mem_cons_of_mem _ hv)) (advance d base) (q + d)
          (advance_nonneg d base) safeTail (by omega)

def weighted (radix : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: tail => a * radix ^ tail.length + weighted radix tail

private theorem weighted_abs_lt (radix : ℤ) (large : 1 < radix) (values : List ℤ)
    (digits : ∀ a ∈ values, |a| < radix) :
    |weighted radix values| < radix ^ values.length := by
  induction values with
  | nil => simp [weighted]
  | cons a tail ih =>
    have head : |a| ≤ radix - 1 := by
      have h := digits a (List.mem_cons_self ..)
      omega
    have expNonneg : 0 ≤ radix ^ tail.length := pow_nonneg (by omega) _
    have tailBound := ih (fun v hv => digits v (List.mem_cons_of_mem _ hv))
    calc
      |weighted radix (a :: tail)| ≤ |a| * radix ^ tail.length + |weighted radix tail| := by
        rw [weighted]
        simpa [abs_mul, abs_of_nonneg expNonneg] using
          abs_add_le (a * radix ^ tail.length) (weighted radix tail)
      _ < (radix - 1) * radix ^ tail.length + radix ^ tail.length :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right head expNonneg) tailBound
      _ = radix ^ (a :: tail).length := by
        rw [List.length_cons, pow_succ, sub_mul, one_mul, sub_add_cancel]
        exact mul_comm _ _

/-- A sufficiently large radix gives the sign of the first nonzero digit. -/
theorem weighted_positive_iff (radix : ℤ) (large : 1 < radix) (values : List ℤ)
    (digits : ∀ a ∈ values, |a| < radix) :
    0 < weighted radix values ↔ 0 < firstSignal values := by
  induction values with
  | nil => simp [weighted, firstSignal]
  | cons a tail ih =>
    have goodTail : ∀ v ∈ tail, |v| < radix :=
      fun v hv => digits v (List.mem_cons_of_mem _ hv)
    by_cases zero : a = 0
    · simpa [weighted, firstSignal, zero] using ih goodTail
    have bounds := abs_lt.mp (weighted_abs_lt radix large tail goodTail)
    have expNonneg : 0 ≤ radix ^ tail.length := pow_nonneg (by omega) _
    simp only [weighted, firstSignal, ite_eq_right zero]
    constructor
    · intro positive
      by_contra! bad
      have coeff : a ≤ -1 := by omega
      have product := mul_le_mul_of_nonneg_right coeff expNonneg
      simp only [neg_mul, one_mul] at product
      omega
    · intro positive
      have coeff : 1 ≤ a := by omega
      have product := mul_le_mul_of_nonneg_right coeff expNonneg
      simp only [one_mul] at product
      omega

private theorem signals_abs_le (word : List ℤ)
    (unit : ∀ d ∈ word, -1 ≤ d ∧ d ≤ 1) (height digit : ℤ)
    (member : digit ∈ signals height word) : |digit| ≤ |height| + word.length + 2 := by
  induction word generalizing height with
  | nil => simp [signals] at member
  | cons head tail ih =>
    obtain ⟨down, up⟩ := unit head (List.mem_cons_self ..)
    simp only [signals, List.mem_cons] at member
    rw [List.length_cons, Nat.cast_succ]
    rcases member with equal | inside
    · subst digit
      have lower := neg_abs_le height
      have upper := le_abs_self height
      apply abs_le.mpr
      unfold signal
      split <;> split <;> simp only [mul_one, mul_zero] <;> omega
    · have absHead : |head| ≤ 1 := abs_le.mpr ⟨down, up⟩
      have stepBound := abs_add_le height head
      have rest := ih (fun d hd => unit d (List.mem_cons_of_mem _ hd))
        (height + head) inside
      omega

/-- The radix depends only on the word length. Each digit has two products
of a prefix height and a single-step indicator. -/
theorem top_iff_positive_weighted_signals (word : List ℤ)
    (unit : ∀ d ∈ word, -1 ≤ d ∧ d ≤ 1) (base q : ℤ)
    (nonneg : 0 ≤ base) (safe : follow word base < 3) (interior : 1 ≤ q ∧ q ≤ 2) :
    follow word q = 3 ↔ 0 < weighted (word.length + 5) (signals q word) := by
  have qabs := abs_of_nonneg (show 0 ≤ q by omega)
  refine (top_iff_first_signal word unit base q nonneg safe interior).trans
    (weighted_positive_iff _ (by omega) _ ?_).symm
  intro digit member
  have bound := signals_abs_le word unit q digit member
  omega

/-- A closed statement of the signed suffix criterion on four states. -/
theorem four_state_suffix_sign (word : List Int) (base q : Int)
    (unit : ∀ d ∈ word, -1 ≤ d ∧ d ≤ 1) (nonneg : 0 ≤ base)
    (interior : 1 ≤ q ∧ q ≤ 2) :
    let step := fun (d h : Int) => if h < 3 then max 0 (min 3 (h + d)) else 3
    let digit := fun (d h : Int) =>
      (h - 1) * (if d = 1 then 1 else 0) + (h - 2) * (if d = -1 then 1 else 0)
    let run := word.foldr (fun d (rest : Int → Int) h => rest (step d h)) id
    let digits := word.foldr
      (fun d (rest : Int → List Int) h => digit d h :: rest (h + d)) (fun _ => [])
    let total := fun (ds : List Int) =>
      List.rec (motive := fun _ => Int) 0
        (fun a tail rest => a * (Int.ofNat word.length + 5) ^ tail.length + rest) ds
    run base < 3 → (run q = 3 ↔ 0 < total (digits q)) := by
  have run_eq (ds : List Int) (h : Int) :
      ds.foldr (fun d (rest : Int → Int) h => rest (advance d h)) id h = follow ds h := by
    induction ds generalizing h with
    | nil => rfl
    | cons d tail ih => exact ih (advance d h)
  have digits_eq (ds : List Int) (h : Int) :
      ds.foldr (fun d (rest : Int → List Int) h => signal h d :: rest (h + d))
        (fun _ => []) h = signals h ds := by
    induction ds generalizing h with
    | nil => rfl
    | cons d tail ih => simp only [List.foldr_cons, signals, ih]
  have total_eq (radix : Int) (ds : List Int) :
      List.rec (motive := fun _ => Int) 0
          (fun a tail rest => a * radix ^ tail.length + rest) ds = weighted radix ds := by
    induction ds with
    | nil => rfl
    | cons d tail ih =>
      change d * radix ^ tail.length + _ = d * radix ^ tail.length + _
      rw [ih]
  change word.foldr (fun d (rest : Int → Int) h => rest (advance d h)) id base < 3 →
    (_ ↔ 0 < _)
  intro safe
  change word.foldr (fun d (rest : Int → Int) h => rest (advance d h)) id q = 3 ↔
    0 < List.rec (motive := fun _ => Int) 0
        (fun a tail rest => a * (Int.ofNat word.length + 5) ^ tail.length + rest)
        (word.foldr (fun d (rest : Int → List Int) h => signal h d :: rest (h + d))
          (fun _ => []) q)
  rw [run_eq] at safe
  rw [run_eq, digits_eq, total_eq]
  exact top_iff_positive_weighted_signals word unit base q nonneg safe interior

end PEqualNP.ResolutionCover.OrderedCounterExit
