import PureCubicEight

namespace PEqualNP.Research.SharedCubicSixteen

private def upper (x : Fin 16) : Bool := x.val.testBit 3
private def localState (x : Fin 16) : Fin 8 := Fin.ofNat 8 x.val
private def joinState (b : Bool) (x : Fin 8) : Fin 16 := Fin.ofNat 16 (8 * b.toNat + x.val)

def finishLetter (j : Bool) (x : Fin 16) : Fin 16 :=
  Fin.ofNat 16 (14 * (upper x || x.val.testBit 2).toNat + j.toNat)

def step (finish e j : Bool) (x : Fin 16) : Fin 16 :=
  if finish then finishLetter j x else
    joinState (upper x) (PureCubicEight.step e j (localState x))

theorem step_bits : ∀ (finish e j : Bool) (x : Fin 16),
    let b := x.val.testBit 3
    let a := x.val.testBit 2
    let u := x.val.testBit 1
    let v := x.val.testBit 0
    let h := b || a
    (step finish e j x).val =
      8 * (if finish then h else b).toNat +
      4 * (if finish then h else PureCubicEight.upperBit e a u).toNat +
      2 * (if finish then h else PureCubicEight.upperBit e a v).toNat + j.toNat := by
  decide +kernel

theorem step_mono : ∀ (finish e j : Bool) (x y : Fin 16),
    x ≤ y → step finish e j x ≤ step finish e j y := by
  decide +kernel

private def liftPass (f : Fin 8 → Fin 8) (x : Fin 16) : Fin 16 :=
  joinState (upper x) (f (localState x))

private theorem liftPass_join (f : Fin 8 → Fin 8) (b : Bool) (x : Fin 8) :
    liftPass f (joinState b x) = joinState b (f x) := by
  have head : ∀ b x, upper (joinState b x) = b := by decide
  have tail : ∀ b x, localState (joinState b x) = x := by decide
  simp [liftPass, head, tail]

theorem last_scalar : (PureCubicEight.offset 3 3 ^^ true) = true := by
  decide

def finishRun (beforeLast : List Bool) (x : Fin 16) : Fin 16 :=
  finishLetter true (beforeLast.foldl (fun y j => finishLetter j y) x)

private theorem class_preserved :
    ∀ (j : Bool) (x : Fin 16),
      (upper (finishLetter j x) || (finishLetter j x).val.testBit 2) =
      (upper x || x.val.testBit 2) := by
  decide

theorem finishRun_table (beforeLast : List Bool) (x : Fin 16) :
    finishRun beforeLast x = if upper x || x.val.testBit 2 then 15 else 1 := by
  induction beforeLast generalizing x with
  | nil =>
    change Fin.ofNat 16 (14 * (upper x || x.val.testBit 2).toNat + 1) = _
    cases (upper x || x.val.testBit 2) <;> rfl
  | cons j tail ih =>
    change finishRun tail (finishLetter j x) = _
    rw [ih, class_preserved]

structure Block where
  first : List Bool
  rest : List (List Bool)
  beforeLast : List Bool

private def answers (block : Block) : Bool :=
  PureCubicEight.succeeds (block.first :: block.rest)

def pre (block : Block) (x : Fin 16) : Fin 16 :=
  liftPass (PureCubicEight.scanPass (block.first :: block.rest)) x

def post (block : Block) (x : Fin 16) : Fin 16 :=
  finishRun block.beforeLast (liftPass (PureCubicEight.reflectedPass (block.first :: block.rest)) x)

def runBlock (block : Block) (x : Fin 16) : Fin 16 :=
  post block (pre block x)

theorem pre_actual (block : Block) :
    pre block 1 = if answers block then 6 else 0 := by
  unfold pre liftPass
  change joinState false (PureCubicEight.scanPass (block.first :: block.rest) 1) = _
  rw [(PureCubicEight.pass_aliases block.first block.rest).1, PureCubicEight.pass_pending]
  cases h : answers block <;> simp only [answers] at h <;> rw [h] <;> rfl

theorem post_probe (block : Block) :
    post block 6 = if answers block then 1 else 15 := by
  unfold post liftPass
  change finishRun _ (joinState false (PureCubicEight.reflectedPass (block.first :: block.rest) 6)) = _
  rw [PureCubicEight.reflected_probe]
  cases h : answers block <;> simp only [answers] at h <;> rw [h, finishRun_table] <;> rfl

theorem block_table (block : Block) (x : Fin 16) :
    runBlock block x =
      if upper x || (decide ((localState x).val ≥ 5) && !answers block) then 15 else 1 := by
  have split : ∀ x, joinState (upper x) (localState x) = x := by decide
  unfold runBlock pre post
  have compose (b : Bool) (y : Fin 8) :
      liftPass (PureCubicEight.reflectedPass (block.first :: block.rest))
        (liftPass (PureCubicEight.scanPass (block.first :: block.rest)) (joinState b y)) =
      joinState b (PureCubicEight.twoPass (block.first :: block.rest) y) := by
    rw [liftPass_join, liftPass_join]
    rfl
  have combined := compose (upper x) (localState x)
  rw [split] at combined
  rw [combined, PureCubicEight.two_pass_table, finishRun_table]
  cases h : answers block <;> simp only [answers] at h <;> rw [h] <;>
    cases upper x <;> by_cases hi : (localState x).val ≥ 5 <;>
    simp [hi, upper, joinState] <;> decide

def runBlocks (blocks : List Block) (x : Fin 16) : Fin 16 :=
  blocks.foldl (fun y block => runBlock block y) x

theorem safe_blocks (blocks : List Block) : runBlocks blocks 1 = 1 := by
  induction blocks with
  | nil => rfl
  | cons block tail ih =>
    change runBlocks tail (runBlock block 1) = 1
    rw [block_table]
    exact ih

theorem persistent_taboo (blocks : List Block) : runBlocks blocks 15 = 15 := by
  induction blocks with
  | nil => rfl
  | cons block tail ih =>
    change runBlocks tail (runBlock block 15) = 15
    rw [block_table]
    exact ih

theorem shared_probe_certificates (before after : List Block) (block : Block) :
    pre block (runBlocks before 1) = (if answers block then 6 else 0) ∧
      runBlocks after (post block 6) = (if answers block then 1 else 15) := by
  rw [safe_blocks, pre_actual, post_probe]
  cases answers block <;> simp [safe_blocks, persistent_taboo]

def rank (f : Fin 16 → Fin 16) : Nat :=
  ((List.finRange 16).map f).eraseDups.length

theorem step_rank : ∀ (finish e j : Bool),
    rank (step finish e j) = if finish then 2 else 8 := by
  decide +kernel

theorem nonempty_blocks_rank (block : Block) (after : List Block) :
    rank (runBlocks (block :: after)) = 2 := by
  have table : runBlocks (block :: after) = fun x =>
      if upper x || (decide ((localState x).val ≥ 5) && !answers block) then 15 else 1 := by
    funext x
    change runBlocks after (runBlock block x) = _
    rw [block_table]
    split <;> simp [safe_blocks, persistent_taboo]
  rw [table]
  cases answers block <;> decide

end PEqualNP.Research.SharedCubicSixteen

#print axioms PEqualNP.Research.SharedCubicSixteen.step_bits
#print axioms PEqualNP.Research.SharedCubicSixteen.step_mono
#print axioms PEqualNP.Research.SharedCubicSixteen.last_scalar
#print axioms PEqualNP.Research.SharedCubicSixteen.finishRun_table
#print axioms PEqualNP.Research.SharedCubicSixteen.block_table
#print axioms PEqualNP.Research.SharedCubicSixteen.safe_blocks
#print axioms PEqualNP.Research.SharedCubicSixteen.shared_probe_certificates
#print axioms PEqualNP.Research.SharedCubicSixteen.step_rank
#print axioms PEqualNP.Research.SharedCubicSixteen.nonempty_blocks_rank
