import PureCubicEight

namespace PEqualNP.Research.CubicSecondLevel

open PureCubicEight (upperBit)

def high (x : Fin 16) : Bool := x.val.testBit 3
def low (x : Fin 16) : Fin 8 := Fin.ofNat 8 x.val
def join (g : Bool) (x : Fin 8) : Fin 16 := Fin.ofNat 16 (8 * g.toNat + x.val)

theorem high_join : ∀ (g : Bool) (x : Fin 8), high (join g x) = g := by
  decide

theorem low_join : ∀ (g : Bool) (x : Fin 8), low (join g x) = x := by
  decide

def latch (down final scalar : Bool) (x : Fin 16) : Fin 16 :=
  let next := upperBit (!down) (high x) (x.val.testBit 2)
  join next (Fin.ofNat 8 (4 * down.toNat + 2 * (true ^^ down ^^ final).toNat + scalar.toNat))

def step (latching down final e j : Bool) (x : Fin 16) : Fin 16 :=
  if latching then latch down final j x else
    join (high x) (PureCubicEight.step e j (low x))

theorem step_bits : ∀ (latching down final e j : Bool) (x : Fin 16),
    let g := high x
    let a := x.val.testBit 2
    let b := x.val.testBit 1
    let c := x.val.testBit 0
    (step latching down final e j x).val =
      8 * (if latching then upperBit (!down) g a else g).toNat +
      4 * (if latching then down else upperBit e a b).toNat +
      2 * (if latching then true ^^ down ^^ final else upperBit e a c).toNat + j.toNat := by
  decide +kernel

theorem step_mono : ∀ (latching down final e j : Bool) (x y : Fin 16),
    x ≤ y → step latching down final e j x ≤ step latching down final e j y := by
  decide +kernel

private theorem latch_after_latch : ∀ (down final j k : Bool) (x : Fin 16),
    latch down final k (latch down final j x) = latch down final k x := by
  decide +kernel

def lastScalar (down final : Bool) : Bool :=
  PureCubicEight.offset 3 3 ^^ !down ^^ final

theorem last_scalar : ∀ (down final : Bool), lastScalar down final = (true ^^ down ^^ final) := by
  decide

def latchRun (down final : Bool) (early : List Bool) (x : Fin 16) : Fin 16 :=
  latch down final (lastScalar down final)
    (early.foldl (fun y j => latch down final j y) x)

theorem latchRun_last (down final : Bool) (early : List Bool) (x : Fin 16) :
    latchRun down final early x = latch down final (lastScalar down final) x := by
  induction early generalizing x with
  | nil => rfl
  | cons j tail ih =>
    change latchRun down final tail (latch down final j x) = _
    rw [ih, latch_after_latch]

structure Block where
  first : List Bool
  rest : List (List Bool)
  earlyLatch : List Bool

def badExists (block : Block) : Bool :=
  PureCubicEight.succeeds (block.first :: block.rest)

def scanLow (down : Bool) (block : Block) (x : Fin 8) : Fin 8 :=
  if down then PureCubicEight.scanPass (block.first :: block.rest) x
  else PureCubicEight.reflectedPass (block.first :: block.rest) x

theorem scanLow_boundary (down : Bool) (block : Block) (x : Fin 8) (hx : x = 3 ∨ x = 4) :
    scanLow down block x =
      if down then (if badExists block then 6 else 0) else (if badExists block then 1 else 7) := by
  have source (y : Fin 8) (hy : y = 3 ∨ y = 4) :
      PureCubicEight.scanPass (block.first :: block.rest) y =
        if badExists block then 6 else 0 := by
    rcases hy with rfl | rfl <;> rw [PureCubicEight.full_pass_table] <;> rfl
  cases down
  · change PureCubicEight.reflect
      (PureCubicEight.scanPass (block.first :: block.rest) (PureCubicEight.reflect x)) = _
    have flip : PureCubicEight.reflect x = 3 ∨ PureCubicEight.reflect x = 4 := by
      rcases hx with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    rw [source _ flip]
    cases badExists block <;> rfl
  · exact source x hx

theorem scanLow_bad_any (down : Bool) (block : Block) (hasBad : badExists block = true) (x : Fin 8) :
    scanLow down block x = if down then 6 else 1 := by
  have source (y : Fin 8) : PureCubicEight.scanPass (block.first :: block.rest) y = 6 := by
    rw [PureCubicEight.full_pass_table]
    change (if 5 ≤ y.val then 6 else if badExists block then 6 else 0) = 6
    rw [hasBad]
    by_cases h : 5 ≤ y.val
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      rfl
  cases down
  · change PureCubicEight.reflect
      (PureCubicEight.scanPass (block.first :: block.rest) (PureCubicEight.reflect x)) = _
    rw [source]
    rfl
  · exact source x

def runBlock (down final : Bool) (block : Block) (x : Fin 16) : Fin 16 :=
  latchRun down final block.earlyLatch (join (high x) (scanLow down block (low x)))

def update (down accepts g : Bool) : Bool := if accepts then !down else g
def boundary (down : Bool) : Fin 8 := if down then 4 else 3

private theorem latch_boundary_table : ∀ (down g hasBad : Bool),
    latch down false (lastScalar down false)
      (join g (if down then (if hasBad then 6 else 0) else (if hasBad then 1 else 7))) =
      join (update down (!hasBad) g) (boundary down) := by
  decide

theorem block_update (down g : Bool) (block : Block) (x : Fin 8) (hx : x = 3 ∨ x = 4) :
    runBlock down false block (join g x) =
      join (update down (!badExists block) g) (boundary down) := by
  unfold runBlock
  rw [high_join, low_join, latchRun_last, scanLow_boundary down block x hx]
  exact latch_boundary_table down g (badExists block)

theorem terminal_block (block : Block) (hasBad : badExists block = true) (x : Fin 16) :
    runBlock true true block x = join (high x) 7 := by
  unfold runBlock
  rw [latchRun_last, scanLow_bad_any true block hasBad]
  have table : ∀ g : Bool, latch true true (lastScalar true true) (join g 6) = join g 7 := by
    decide
  exact table (high x)

def runPass (down final : Bool) (blocks : List Block) (x : Fin 16) : Fin 16 :=
  blocks.foldl (fun state block => runBlock down final block state) x

def passes (blocks : List Block) : Bool := blocks.any (fun block => !badExists block)

theorem pass_update (down g : Bool) (blocks : List Block) (x : Fin 8) (hx : x = 3 ∨ x = 4) :
    runPass down false blocks (join g x) =
      join (update down (passes blocks) g) (if blocks.isEmpty then x else boundary down) := by
  induction blocks generalizing g x with
  | nil => rfl
  | cons block rest ih =>
    change runPass down false rest (runBlock down false block (join g x)) = _
    rw [block_update down g block x hx]
    have hboundary : boundary down = 3 ∨ boundary down = 4 := by
      cases down
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [ih _ _ hboundary]
    have combine : ∀ (down a b g : Bool),
        update down b (update down a g) = update down (a || b) g := by
      decide
    rw [combine]
    cases rest <;> rfl

theorem terminal_pass (first : Block) (rest : List Block)
    (valid : ∀ block ∈ first :: rest, badExists block = true) (x : Fin 16) :
    runPass true true (first :: rest) x = join (high x) 7 := by
  induction rest generalizing first x with
  | nil =>
    exact terminal_block first (valid first (by simp)) x
  | cons next tail ih =>
    change runPass true true (next :: tail) (runBlock true true first x) = _
    rw [terminal_block first (valid first (by simp))]
    rw [ih next (fun block h => valid block (List.mem_cons_of_mem _ h)), high_join]

theorem safe_probe (first : Block) (rest : List Block) (lastFirst : Block) (lastRest : List Block)
    (valid : ∀ block ∈ lastFirst :: lastRest, badExists block = true) :
    let scan := first :: rest
    let tail := lastFirst :: lastRest
    runPass false false scan 3 = (if passes scan then 11 else 3) ∧
      runPass true true tail (runPass true false scan (runPass false false scan 3)) = 7 ∧
      runPass true true tail (runPass true false scan 11) = (if passes scan then 7 else 15) := by
  have up : runPass false false (first :: rest) 3 =
      join (passes (first :: rest)) 3 := by
    change runPass false false (first :: rest) (join false 3) = _
    rw [pass_update false false (first :: rest) 3 (Or.inl rfl)]
    cases passes (first :: rest) <;> rfl
  have down (g : Bool) : runPass true false (first :: rest) (join g 3) =
      join (g && !(passes (first :: rest))) 4 := by
    rw [pass_update true g (first :: rest) 3 (Or.inl rfl)]
    cases g <;> cases passes (first :: rest) <;> rfl
  change
    runPass false false (first :: rest) 3 = _ ∧
    runPass true true (lastFirst :: lastRest)
      (runPass true false (first :: rest) (runPass false false (first :: rest) 3)) = 7 ∧
    runPass true true (lastFirst :: lastRest)
      (runPass true false (first :: rest) (join true 3)) = _
  rw [up, down, down, terminal_pass lastFirst lastRest valid,
    terminal_pass lastFirst lastRest valid, high_join, high_join]
  cases passes (first :: rest) <;> exact ⟨rfl, rfl, rfl⟩

end PEqualNP.Research.CubicSecondLevel

#print axioms PEqualNP.Research.CubicSecondLevel.step_bits
#print axioms PEqualNP.Research.CubicSecondLevel.step_mono
#print axioms PEqualNP.Research.CubicSecondLevel.last_scalar
#print axioms PEqualNP.Research.CubicSecondLevel.scanLow_boundary
#print axioms PEqualNP.Research.CubicSecondLevel.block_update
#print axioms PEqualNP.Research.CubicSecondLevel.terminal_pass
#print axioms PEqualNP.Research.CubicSecondLevel.safe_probe
