import Lean

namespace MarkedBridgeThreshold

/-- A path is read from its far endpoint towards the bridge. -/
structure Half where
  first : Nat
  steps : List (Nat × Bool)
  deriving Inhabited

def Half.omission (h : Half) (i : Nat) : Nat :=
  (h.first :: h.steps.map Prod.fst)[i]!

def centreColour (partition centre : Nat) : Nat :=
  if partition = 0 then centre else if partition = centre + 1 then 1 else 0

def allowed (partition omitted colour : Nat) : Bool :=
  (List.range 3).all (fun centre =>
    centre == omitted || colour != centreColour partition centre)

def Half.endpointColours (h : Half) (partition : Nat) : List Nat :=
  let colours := List.range 3
  let start := colours.filter (allowed partition h.first)
  h.steps.foldl (fun previous (omitted, active) =>
    colours.filter (fun colour => allowed partition omitted colour &&
      previous.any (fun before => !active || before != colour))) start

def mkHalf (omission : Nat → Nat) (active : Nat → Bool) : Half :=
  ⟨omission 0, (List.range 5).map fun i => (omission (i + 1), active i)⟩

def marks (i j x : Nat) : Bool := (x == i) || (x == j)

def triangleStart (i j : Nat) : Option Nat :=
  (List.range 3).find? (fun start =>
    !(decide (start ≤ i ∧ i < start + 4) && decide (start ≤ j ∧ j < start + 4)))

def distinctHalf (i j : Nat) : Half :=
  match triangleStart i j with
  | none => mkHalf (fun x => [1, 2, 0, 0, 1, 2][x]!) (fun e => e != 2)
  | some start =>
    let mark := if start ≤ i ∧ i < start + 4 then i else j
    let offset := (3 - (mark - start) % 3) % 3
    mkHalf (fun x => if start ≤ x ∧ x < start + 4 then (x - start + offset) % 3 else 0)
      (fun e => decide (start ≤ e ∧ e < start + 3))

def repeatedHalf (i j k : Nat) : Half :=
  let freePair := (List.range 4).find? (fun e => !marks i j e && !marks i j (e + 1))
  let pinned := (k + 1) % 3
  let single (start : Nat) := mkHalf
    (fun x => if x == start || x == start + 1 then k else if x == 5 && !marks i j x then pinned else 0)
    (fun e => e == start)
  let chain (start firstOmission : Nat) := mkHalf
    (fun x => if x == start then firstOmission else if start < x then k else 0)
    (fun e => decide (start ≤ e))
  if marks i j 5 && k == 0 then
    chain (if marks i j 3 then 1 else 3) 1
  else match freePair with
  | some start => single start
  | none => if k == 0 then single 0 else chain 3 0

def plannedHalf (i j p : Nat) : Half :=
  if p = 0 then distinctHalf i j else repeatedHalf i j (p - 1)

def goodPlan (i j : Nat) : Bool :=
  (List.range 4).all fun p =>
    let h := plannedHalf i j p
    h.omission i == 0 && h.omission j == 0 &&
    (List.range 4).all fun q =>
      h.endpointColours q ==
        (if p != q then [] else if p == 0 then [h.omission 5] else [2])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem allSixVertexMarkedPlans :
    ((List.range 6).all fun i => (List.range 6).all fun j => i == j || goodPlan i j) = true := by
  decide

/-- The two-edge endpoint effect uses exact colour sets, not only their emptiness. -/
def canJoin (left right : List Nat) (bridge : Bool) : Bool :=
  left.any fun c => right.any fun d => !bridge || c != d

theorem singletonEndpointJoin (c : Nat) (bridge : Bool) :
    canJoin [c] [c] bridge = !bridge := by
  cases bridge <;> simp [canJoin]

def swapZero (d x : Nat) : Nat := if x == d then 0 else if x == 0 then d else x

def Half.rename (h : Half) (f : Nat → Nat) : Half :=
  ⟨f h.first, h.steps.map fun (omitted, active) => (f omitted, active)⟩

def normalizedHalf (i j p : Nat) : Half :=
  let d := (distinctHalf i j).omission 5
  let sourcePartition := if p == 0 then 0 else swapZero d (p - 1) + 1
  (plannedHalf i j sourcePartition).rename (swapZero d)

def normalizedColours (p q : Nat) : List Nat :=
  if p != q then [] else if p == 0 then [0] else [2]

def goodNormalized (i j : Nat) : Bool :=
  let fixedOmission := (distinctHalf i j).omission 5
  (List.range 4).all fun p =>
    let h := normalizedHalf i j p
    h.omission i == fixedOmission && h.omission j == fixedOmission &&
    (List.range 4).all fun q => h.endpointColours q == normalizedColours p q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem allSixVertexNormalizedPlans :
    ((List.range 6).all fun i => (List.range 6).all fun j => i == j || goodNormalized i j) = true := by
  decide

/-- The left witness uses one centre edge. The other centre edges are absent. -/
def centreAllows (p q : Nat) : Bool :=
  let k := p - 1
  centreColour q k != centreColour q ((k + 1) % 3)

/-- The fifth partition has all centres equal and cannot survive the centre edge. -/
theorem allEqualExcluded (p : Nat) (hp : p < 4) : centreAllows p 4 = false := by
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hp' with h | h | h | h <;> subst h <;> decide

theorem designatedPartitionAllowed (p : Nat) (hp : p < 4) : centreAllows p p = true := by
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hp' with h | h | h | h <;> subst h <;> decide

theorem normalizedJoin (p p' q : Nat) (bridge : Bool) :
    canJoin (normalizedColours p q) (normalizedColours p' q) bridge =
      (p == q && p' == q && !bridge) := by
  by_cases hp : p = q <;> by_cases hp' : p' = q <;> by_cases hq : q = 0 <;>
    simp_all [normalizedColours, canJoin]

def canColourJoin (left right : Half) (p : Nat) (bridge : Bool) : Bool :=
  [0, 1, 2, 3, 4].any fun q =>
    centreAllows p q && canJoin (left.endpointColours q) (right.endpointColours q) bridge

theorem joinedSupport (left right : Half) (p p' : Nat) (hp : p < 4)
    (hLeft : ∀ q, q < 4 → left.endpointColours q = normalizedColours p q)
    (hRight : ∀ q, q < 4 → right.endpointColours q = normalizedColours p' q)
    (bridge : Bool) :
    canColourJoin left right p bridge = (p == p' && !bridge) := by
  rw [Bool.eq_iff_iff]
  simp only [canColourJoin, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨q, hq, hc, hjoin⟩
    have hq' : q < 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h | h | h
      all_goals subst h
      all_goals try decide
      simp [allEqualExcluded p hp] at hc
    rw [hLeft q hq', hRight q hq', normalizedJoin] at hjoin
    simp only [Bool.and_eq_true, beq_iff_eq] at hjoin
    exact ⟨hjoin.1.1.trans hjoin.1.2.symm, hjoin.2⟩
  · rintro ⟨rfl, hbridge⟩
    refine ⟨p, ?_, designatedPartitionAllowed p hp, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp [hLeft p hp, hRight p hp, normalizedJoin, hbridge]

theorem normalizedPlanForMarks (i j : Nat) (hi : i < 6) (hj : j < 6) (hij : i ≠ j) :
    goodNormalized i j = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp allSixVertexNormalizedPlans i
    (by simpa using hi)) j (by simpa using hj)
  simpa [hij] using h

theorem normalizedEndpoint (i j p q : Nat) (hi : i < 6) (hj : j < 6) (hij : i ≠ j)
    (hp : p < 4) (hq : q < 4) :
    (normalizedHalf i j p).endpointColours q = normalizedColours p q := by
  have h := List.all_eq_true.mp (normalizedPlanForMarks i j hi hj hij) p (by simpa using hp)
  simp only [Bool.and_eq_true] at h
  have hq' := List.all_eq_true.mp h.2 q (by simpa using hq)
  simpa using hq'

/-- For any pair of distinct marks per half, the explicit witnesses make the acceptance
matrix the identity at bridge value false and zero at bridge value true. -/
theorem sixVertexBridgeSupport (i j i' j' p p' : Nat)
    (hi : i < 6) (hj : j < 6) (hij : i ≠ j)
    (hi' : i' < 6) (hj' : j' < 6) (hij' : i' ≠ j')
    (hp : p < 4) (hp' : p' < 4) (bridge : Bool) :
    canColourJoin (normalizedHalf i j p) (normalizedHalf i' j' p') p bridge =
      (p == p' && !bridge) :=
  joinedSupport _ _ p p' hp (fun q hq => normalizedEndpoint i j p q hi hj hij hp hq)
    (fun q hq => normalizedEndpoint i' j' p' q hi' hj' hij' hp' hq) bridge

def sameSpokesWord : List Nat := [0, 0, 1, 1, 2, 2, 0]

def sameSpokesHalf (p : Nat) : Half :=
  let edges := if p == 0 then [1, 3, 5] else if p == 1 then [0, 5] else if p == 2 then [2] else [4]
  ⟨0, (List.range 6).map fun e => (sameSpokesWord[e + 1]!, edges.contains e)⟩

def goodSameSpokes : Bool :=
  (List.range 4).all fun p =>
    let h := sameSpokesHalf p
    (h.first :: h.steps.map Prod.fst) == sameSpokesWord &&
    (List.range 4).all fun p' =>
      let h' := sameSpokesHalf p'
      (h'.first :: h'.steps.map Prod.fst) == sameSpokesWord &&
      canColourJoin h h' p false == (p == p') && !(canColourJoin h h' p true)

set_option maxRecDepth 10000 in
theorem sevenVertexBridgeSupportFixedSpokes : goodSameSpokes = true := by decide

#print axioms allSixVertexMarkedPlans
#print axioms allSixVertexNormalizedPlans
#print axioms sixVertexBridgeSupport
#print axioms sevenVertexBridgeSupportFixedSpokes

end MarkedBridgeThreshold
