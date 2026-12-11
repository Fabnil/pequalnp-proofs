import AG25SixLineFacts

namespace AG25MaximumOnly

def anchor : List ℕ := [0, 1, 5, 6, 13, 23]

def pencil (p : ℕ) : ℕ := AG25SixLineFacts.masks.getD p 0

def rowBits (rows : List ℕ) : ℕ :=
  rows.foldl (fun bits p => bits ||| (1 <<< p)) 0

def hitBits (rows : List ℕ) : ℕ :=
  rows.foldl (fun bits p => bits ||| pencil p) 0

def admissibleRows (uncovered : ℕ) : List ℕ :=
  (List.range 25).filter (fun p => (pencil p &&& uncovered) == 0)

def residual (p : ℕ) (first second : ℕ) : ℕ :=
  (first &&& second) ^^^ pencil p

def pairs : Fin 6 → List (List ℕ × List ℕ)
  | 0 => [([0,2,10,11,16,17], [0,7,9,15,18,22]), ([0,2,16,19,20,21], [0,4,8,9,15,18])]
  | 1 => [([1,2,7,8,16,18], [1,4,15,17,20,21]), ([1,4,10,11,15,19], [1,7,9,16,18,24])]
  | 2 => [([2,4,5,12,15,18], [5,7,16,17,20,21]), ([3,4,5,9,15,18], [5,7,10,11,16,19])]
  | 3 => [([2,3,6,7,16,18], [6,9,10,11,15,17]), ([2,4,6,14,16,18], [6,9,15,19,20,21])]
  | 4 => [([2,4,10,13,17,20], [7,9,12,13,16,18]), ([2,4,11,13,19,21], [7,9,13,14,15,18])]
  | 5 => [([2,4,15,18,23,24], [7,9,11,19,21,23]), ([2,4,16,18,22,23], [7,9,10,17,20,23])]

def translateLinear (p a b c d r : ℕ) : ℕ :=
  let x := r / 5
  let y := r % 5
  5 * ((p / 5 + a * x + b * y) % 5) + (p % 5 + c * x + d * y) % 5

def partnerCheck (i : Fin 6) (a b c d : Fin 5) : Bool :=
  if (a.val * d.val + 25 - b.val * c.val) % 5 == 0 then true
  else
    let p := anchor.getD i.val 0
    let other := anchor.map (translateLinear p a.val b.val c.val d.val)
    let remaining := admissibleRows (residual p (hitBits anchor) (hitBits other))
    remaining.length < 6 ||
      (remaining.length == 6 && (pairs i).any (fun (left, right) =>
        (rowBits left == rowBits other && rowBits right == rowBits remaining) ||
        (rowBits right == rowBits other && rowBits left == rowBits remaining)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem partner_catalogue :
    ∀ (i : Fin 6) (a b c d : Fin 5), partnerCheck i a b c d = true := by
  decide

def forcedExcess (p : ℕ) (rowAndHitMasks : List (ℕ × ℕ)) : ℕ :=
  match (rowAndHitMasks.filter (fun (rows, _) => rows.testBit p)).map Prod.snd with
  | [first, second] =>
      if (admissibleRows (residual p first second)).length < 6 then 1 else 0
  | [first, second, third] =>
      if first &&& second &&& third == pencil p then 0 else 1
  | incident => incident.length - 3

def partnerChoices : List (Fin 6) → List (List (List ℕ))
  | [] => [[]]
  | i :: is => (pairs i).flatMap (fun (left, right) =>
      (partnerChoices is).map (fun rest => left :: right :: rest))

def completionCheck (partners : List (List ℕ)) : Bool :=
  let masks := (anchor :: partners).map (fun rows => (rowBits rows, hitBits rows))
  (masks.map Prod.fst).eraseDups.length == 9 &&
    10 ≤ ((List.range 25).map (fun p => forcedExcess p masks)).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem four_points_force_excess :
    (((List.finRange 6).sublistsLen 4).flatMap partnerChoices).all completionCheck = true := by
  decide

open scoped BigOperators

def degree (rectangles : Fin 14 → Finset (Fin 25)) (p : Fin 25) : ℕ :=
  (Finset.univ.filter (fun i => p ∈ rectangles i)).card

theorem degree_excess (rectangles : Fin 14 → Finset (Fin 25))
    (size : ∀ i, (rectangles i).card = 6) (covered : ∀ p, 3 ≤ degree rectangles p) :
    ∑ p, (degree rectangles p - 3) = 9 := by
  have count := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Finset.univ) (t := Finset.univ) (fun i p => p ∈ rectangles i)
  have total : ∑ p, degree rectangles p = 84 := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, degree, size] using count.symm
  rw [Finset.sum_tsub_distrib _ (fun p _ => covered p), total]
  decide

theorem some_rectangle_contains_four_low_points (rectangles : Fin 14 → Finset (Fin 25))
    (size : ∀ i, (rectangles i).card = 6) (covered : ∀ p, 3 ≤ degree rectangles p) :
    ∃ i, 4 ≤ ((rectangles i).filter (fun p => degree rectangles p = 3)).card := by
  let low := Finset.univ.filter (fun p => degree rectangles p = 3)
  let high := Finset.univ \ low
  have high_le : high.card ≤ 9 := calc
    high.card = ∑ p : Fin 25, (if p ∈ high then 1 else 0) := by simp
    _ ≤ ∑ p, (degree rectangles p - 3) := Finset.sum_le_sum fun p _ => by
      split_ifs with hp
      · have neq : degree rectangles p ≠ 3 := by simpa [high, low] using hp
        have hge := covered p
        omega
      · exact Nat.zero_le _
    _ = 9 := degree_excess rectangles size covered
  have partition : high.card + low.card = 25 := by
    simpa [high] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ low)
  by_contra! small
  have count := Finset.card_mul_le_card_mul
    (s := low) (t := (Finset.univ : Finset (Fin 14)))
    (m := 3) (n := 3) (fun p i => p ∈ rectangles i)
    (fun p hp => by simpa [low, degree, Finset.bipartiteAbove] using
      (Finset.mem_filter.mp hp).2.ge)
    (fun i _ => by
      have same : low.bipartiteBelow (fun p i => p ∈ rectangles i) i =
          (rectangles i).filter (fun p => degree rectangles p = 3) := by
        ext p
        simp [low, and_comm]
      rw [same]
      have at_most := small i
      omega)
  simp only [Finset.card_univ, Fintype.card_fin] at count
  omega

end AG25MaximumOnly
