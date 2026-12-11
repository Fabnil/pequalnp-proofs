import Lean

namespace PEqualNP.Research.CubicFirstSelection

def high (x : Fin 32) : Fin 4 := Fin.ofNat 4 (x.val / 8)
def low (x : Fin 32) : Fin 8 := Fin.ofNat 8 x.val
def join (q : Fin 4) (x : Fin 8) : Fin 32 := Fin.ofNat 32 (8 * q.val + x.val)
def pending (down : Bool) : Fin 4 := if down then 1 else 2
def result (down : Bool) : Fin 4 := if down then 0 else 3
def ready (down : Bool) : Fin 8 := if down then 4 else 3
def rejected (down : Bool) : Fin 8 := if down then 6 else 1
def accepted (down : Bool) : Fin 8 := if down then 0 else 7
def fallback (down : Bool) : Fin 8 := if down then 7 else 0

def localBit (e a b : Bool) : Bool := (a && b) ^^ (e && (a ^^ b))

/-- Four raw high bands, of which two are pending aliases. -/
def step (g s e j : Bool) (x : Fin 32) : Fin 32 :=
  let h := x.val.testBit 4
  let b := x.val.testBit 3
  let a := x.val.testBit 2
  let y := x.val.testBit 1
  let z := x.val.testBit 0
  let m := (h && b) ^^ (a && (h ^^ b))
  let k := true ^^ b ^^ s ^^ g
  let h' := if g then h else (h && b) ^^ (!s && (h ^^ b))
  let b' := if g then m else (h && b) ^^ (s && (h ^^ b))
  let a' := (k && localBit e a y) ^^ (s && (true ^^ b ^^ g))
  let y' := (k && localBit e a z) ^^ (s && !b) ^^
    (g && (true ^^ m ^^ (e && (true ^^ h ^^ s)) ^^ (h && s)))
  Fin.ofNat 32 (16 * h'.toNat + 8 * b'.toNat + 4 * a'.toNat + 2 * y'.toNat + j.toNat)

def lowStep (e j : Bool) (x : Fin 8) : Fin 8 :=
  Fin.ofNat 8 (2 * (if e then min x.val 3 else x.val - 4) + j.toNat)

theorem step_ordered : ∀ (g s e j : Bool) (x y : Fin 32),
    x ≤ y → step g s e j x ≤ step g s e j y := by
  decide +kernel

theorem committed_step : ∀ (g s e j : Bool) (x : Fin 32),
    (high x = 0 ∨ high x = 3) → high (step g s e j x) = high x := by
  decide +kernel

theorem correct_scan_step : ∀ (s e j : Bool) (x : Fin 8),
    step false s e j (join (pending s) x) =
      join (pending s) (lowStep e j x) := by
  decide +kernel

theorem wrong_scan_first : ∀ (s : Bool) (x : Fin 8),
    step false s (!s) s (join (pending (!s)) x) =
      join (pending s) (lowStep (!s) s (fallback s)) := by
  decide +kernel

theorem rejected_latch : ∀ (s e j : Bool) (x : Fin 8),
    x.val.testBit 2 = s →
    step true s e j (join (pending s) x) =
      join (pending s) (Fin.ofNat 8 (4 * s.toNat + 2 * (!s).toNat + j.toNat)) := by
  decide +kernel

theorem accepted_latch : ∀ (s e j : Bool) (x : Fin 8),
    x.val.testBit 2 = !s →
    high (step true s e j (join (pending s) x)) = result s := by
  decide +kernel

theorem down_latch_on_low_band : ∀ (e j : Bool) (x : Fin 8),
    step true true e j (join 0 x) = join 0 (lowStep e j x) := by
  decide +kernel

theorem down_latch_finishes_high_band : ∀ x : Fin 8,
    step true true true false (join 3 x) = join 3 4 := by
  decide +kernel

private theorem lower_is_s : ∀ (s j : Bool),
    (Fin.ofNat 8 (4 * s.toNat + 2 * (!s).toNat + j.toNat)).val.testBit 2 = s := by
  decide

private theorem lower_last : ∀ (s : Bool),
    Fin.ofNat 8 (4 * s.toNat + 2 * (!s).toNat + (!s).toNat) = ready s := by
  decide

private theorem rejected_high : ∀ (s : Bool), (rejected s).val.testBit 2 = s := by
  decide

private theorem accepted_high : ∀ (s : Bool), (accepted s).val.testBit 2 = !s := by
  decide

private theorem high_join : ∀ (q : Fin 4) (x : Fin 8), high (join q x) = q := by
  decide

private theorem result_committed : ∀ (s : Bool), result s = 0 ∨ result s = 3 := by
  decide

abbrev Tape := List (Bool × Bool)

def scanLow (tape : Tape) (x : Fin 8) : Fin 8 :=
  tape.foldl (fun v p => lowStep p.1 p.2 v) x

def scan (g s : Bool) (tape : Tape) (x : Fin 32) : Fin 32 :=
  tape.foldl (fun v p => step g s p.1 p.2 v) x

theorem correct_scan (s : Bool) (tape : Tape) (x : Fin 8) :
    scan false s tape (join (pending s) x) =
      join (pending s) (scanLow tape x) := by
  induction tape generalizing x with
  | nil => rfl
  | cons head tail ih =>
    change scan false s tail (step false s head.1 head.2 (join (pending s) x)) =
      join (pending s) (scanLow tail (lowStep head.1 head.2 x))
    rw [correct_scan_step, ih]

theorem wrong_scan (s : Bool) (tail : Tape) (x : Fin 8) :
    scan false s ((!s, s) :: tail) (join (pending (!s)) x) =
      join (pending s) (scanLow ((!s, s) :: tail) (fallback s)) := by
  change scan false s tail (step false s (!s) s (join (pending (!s)) x)) =
    join (pending s) (scanLow tail (lowStep (!s) s (fallback s)))
  rw [wrong_scan_first, correct_scan]

theorem committed_scan (g s : Bool) (tape : Tape) (x : Fin 32)
    (hx : high x = 0 ∨ high x = 3) : high (scan g s tape x) = high x := by
  induction tape generalizing x with
  | nil => rfl
  | cons head tail ih =>
    change high (scan g s tail (step g s head.1 head.2 x)) = high x
    have h := committed_step g s head.1 head.2 x hx
    rw [ih _ (h.symm ▸ hx), h]

def latch (s finalSign : Bool) (early : Tape) (x : Fin 32) : Fin 32 :=
  step true s finalSign (!s) (scan true s early x)

theorem latch_rejected (s finalSign : Bool) (early : Tape) (x : Fin 8)
    (hx : x.val.testBit 2 = s) :
    latch s finalSign early (join (pending s) x) = join (pending s) (ready s) := by
  induction early generalizing x with
  | nil =>
    unfold latch
    change step true s finalSign (!s) (join (pending s) x) = _
    rw [rejected_latch s finalSign (!s) x hx, lower_last]
  | cons head tail ih =>
    change latch s finalSign tail (step true s head.1 head.2 (join (pending s) x)) = _
    rw [rejected_latch _ _ _ _ hx]
    exact ih _ (lower_is_s s head.2)

theorem latch_accepted (s finalSign : Bool) (early : Tape) (x : Fin 8)
    (hx : x.val.testBit 2 = !s) :
    high (latch s finalSign early (join (pending s) x)) = result s := by
  cases early with
  | nil =>
    exact accepted_latch s finalSign (!s) x hx
  | cons head tail =>
    let y := step true s head.1 head.2 (join (pending s) x)
    have hy : high y = result s := accepted_latch s head.1 head.2 x hx
    have hc : high y = 0 ∨ high y = 3 := by rw [hy]; exact result_committed s
    have hz := committed_scan true s tail y hc
    have hc' : high (scan true s tail y) = 0 ∨ high (scan true s tail y) = 3 :=
      hz.symm ▸ hc
    change high (step true s finalSign (!s) (scan true s tail y)) = result s
    rw [committed_step true s finalSign (!s) _ hc', hz, hy]

structure Block where
  down : Bool
  tail : Tape
  earlyLatch : Tape
  finalSign : Bool
  passes : Bool
  first_ready : ∀ x : Fin 8, (x = 3 ∨ x = 4) →
    scanLow ((!down, down) :: tail) x = if passes then accepted down else rejected down
  first_fallback : scanLow ((!down, down) :: tail) (fallback down) = rejected down
  first_raw : ∀ x : Fin 8,
    scanLow ((!down, down) :: tail) x = rejected down ∨
    (passes = true ∧ scanLow ((!down, down) :: tail) x = accepted down)

def runBlock (b : Block) (x : Fin 32) : Fin 32 :=
  latch b.down b.finalSign b.earlyLatch (scan false b.down ((!b.down, b.down) :: b.tail) x)

theorem block_committed (b : Block) (x : Fin 32) (hx : high x = 0 ∨ high x = 3) :
    high (runBlock b x) = high x := by
  unfold runBlock latch
  have h₁ := committed_scan false b.down ((!b.down, b.down) :: b.tail) x hx
  have h₂ := committed_scan true b.down b.earlyLatch _ (h₁.symm ▸ hx)
  have hy : high (scan true b.down b.earlyLatch
      (scan false b.down ((!b.down, b.down) :: b.tail) x)) = 0 ∨
      high (scan true b.down b.earlyLatch
      (scan false b.down ((!b.down, b.down) :: b.tail) x)) = 3 :=
    (h₂.trans h₁).symm ▸ hx
  rw [committed_step _ _ _ _ _ hy, h₂, h₁]

theorem aligned_block (b : Block) (x : Fin 8) (hx : x = 3 ∨ x = 4) :
    if b.passes then
      high (runBlock b (join (pending b.down) x)) = result b.down
    else runBlock b (join (pending b.down) x) = join (pending b.down) (ready b.down) := by
  unfold runBlock
  rw [correct_scan, b.first_ready _ hx]
  cases h : b.passes
  · simpa [h] using latch_rejected b.down b.finalSign b.earlyLatch
      (rejected b.down) (rejected_high b.down)
  · simpa [h] using latch_accepted b.down b.finalSign b.earlyLatch
      (accepted b.down) (accepted_high b.down)

theorem opposite_block (b : Block) (x : Fin 8) :
    runBlock b (join (pending (!b.down)) x) = join (pending b.down) (ready b.down) := by
  unfold runBlock
  rw [wrong_scan, b.first_fallback]
  exact latch_rejected b.down b.finalSign b.earlyLatch (rejected b.down) (rejected_high b.down)

def doubleBlock (b : Block) (x : Fin 32) : Fin 32 := runBlock b (runBlock b x)

private theorem ready_cases (s : Bool) : ready s = 3 ∨ ready s = 4 := by
  cases s <;> decide

theorem double_aligned (b : Block) (s : Bool) (x : Fin 8) (hx : x = 3 ∨ x = 4) :
    if b.passes then
      high (doubleBlock b (join (pending s) x)) = result b.down
    else doubleBlock b (join (pending s) x) = join (pending b.down) (ready b.down) := by
  unfold doubleBlock
  by_cases same : s = b.down
  · subst s
    cases h : b.passes
    · have first := aligned_block b x hx
      have second := aligned_block b (ready b.down) (ready_cases b.down)
      simp only [h, Bool.false_eq_true, ↓reduceIte] at first second ⊢
      rw [first, second]
    · have first := aligned_block b x hx
      simp only [h, ↓reduceIte] at first ⊢
      have hc : high (runBlock b (join (pending b.down) x)) = 0 ∨
          high (runBlock b (join (pending b.down) x)) = 3 := by
        rw [first]
        exact result_committed b.down
      rw [block_committed _ _ hc, first]
  · have opp : s = !b.down := by
      cases hs : s <;> cases hd : b.down <;> simp_all
    rw [opp, opposite_block]
    exact aligned_block b (ready b.down) (ready_cases b.down)

/-- A nonneutral scratch may reject a qualifying first copy, but a
failing row cannot become a winner. The second copy is neutral. -/
theorem double_raw_pending (b : Block) (s : Bool) (x : Fin 8) :
    if b.passes then
      high (doubleBlock b (join (pending s) x)) = result b.down
    else doubleBlock b (join (pending s) x) = join (pending b.down) (ready b.down) := by
  by_cases same : s = b.down
  · subst s
    rcases b.first_raw x with reject | ⟨yes, accept⟩
    · have first : runBlock b (join (pending b.down) x) = join (pending b.down) (ready b.down) := by
        unfold runBlock
        rw [correct_scan, reject]
        exact latch_rejected _ _ _ _ (rejected_high _)
      unfold doubleBlock
      rw [first]
      exact aligned_block b (ready b.down) (ready_cases _)
    · have first : high (runBlock b (join (pending b.down) x)) = result b.down := by
        unfold runBlock
        rw [correct_scan, accept]
        exact latch_accepted _ _ _ _ (accepted_high _)
      have hc : high (runBlock b (join (pending b.down) x)) = 0 ∨
          high (runBlock b (join (pending b.down) x)) = 3 := by
        rw [first]
        exact result_committed b.down
      simp only [yes, ↓reduceIte, doubleBlock, block_committed _ _ hc, first]
  · have opp : s = !b.down := by
      cases hs : s <;> cases hd : b.down <;> simp_all
    unfold doubleBlock
    rw [opp, opposite_block]
    exact aligned_block b (ready b.down) (ready_cases _)

def select (blocks : List Block) (x : Fin 32) : Fin 32 :=
  blocks.foldl (fun y b => doubleBlock b y) x

def firstWinner : List Block → Option (Fin 4)
  | [] => none
  | block :: rest => if block.passes then some (result block.down) else firstWinner rest

theorem select_committed (blocks : List Block) (x : Fin 32)
    (hx : high x = 0 ∨ high x = 3) : high (select blocks x) = high x := by
  induction blocks generalizing x with
  | nil => rfl
  | cons head tail ih =>
    have h₁ := block_committed head x hx
    have h₂ := block_committed head _ (h₁.symm ▸ hx)
    have h : high (doubleBlock head x) = high x := h₂.trans h₁
    change high (select tail (doubleBlock head x)) = high x
    rw [ih _ (h.symm ▸ hx), h]

/-- A pending input commits to the first successful candidate's terminal
band. With no successful candidate its high band remains a pending alias. -/
theorem select_first (blocks : List Block) (s : Bool) (x : Fin 8) :
    match firstWinner blocks with
    | some q => high (select blocks (join (pending s) x)) = q
    | none => ∃ t : Bool, high (select blocks (join (pending s) x)) = pending t := by
  induction blocks generalizing s x with
  | nil =>
    exact ⟨s, high_join _ _⟩
  | cons b tail ih =>
    change (match (if b.passes then some (result b.down) else firstWinner tail) with
    | some q => high (select tail (doubleBlock b (join (pending s) x))) = q
    | none => ∃ t : Bool, high (select tail (doubleBlock b (join (pending s) x))) = pending t)
    cases h : b.passes
    · have hdouble := double_raw_pending b s x
      simp only [h, Bool.false_eq_true, ↓reduceIte] at hdouble ⊢
      rw [hdouble]
      exact ih b.down _
    · have hdouble := double_raw_pending b s x
      simp only [h, ↓reduceIte] at hdouble ⊢
      have hc : high (doubleBlock b (join (pending s) x)) = 0 ∨
          high (doubleBlock b (join (pending s) x)) = 3 := by
        rw [hdouble]
        exact result_committed b.down
      rw [select_committed _ _ hc, hdouble]

#print axioms step_ordered
#print axioms committed_step
#print axioms correct_scan_step
#print axioms wrong_scan_first
#print axioms rejected_latch
#print axioms accepted_latch
#print axioms down_latch_on_low_band
#print axioms down_latch_finishes_high_band
#print axioms double_aligned
#print axioms double_raw_pending
#print axioms select_first

end PEqualNP.Research.CubicFirstSelection
