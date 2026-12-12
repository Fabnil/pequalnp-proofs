import Mathlib
import CubicSecondLevel

namespace PEqualNP.Research.CubicSecondRank

open CubicSecondLevel

private theorem latch_normalizes_up : ∀ x : Fin 16,
    ∃ g, latch false false (lastScalar false false) x = join g 3 := by
  decide

theorem block_normalizes_up (block : Block) (x : Fin 16) :
    ∃ g, runBlock false false block x = join g 3 := by
  unfold runBlock
  rw [latchRun_last]
  exact latch_normalizes_up _

theorem rejecting_block_keeps_high (block : Block) (h : badExists block = true) (x : Fin 16) :
    runBlock false false block x = join (high x) 3 := by
  unfold runBlock
  rw [latchRun_last, scanLow_bad_any false block h]
  exact (show ∀ g : Bool, latch false false (lastScalar false false) (join g 1) = join g 3 by decide)
    (high x)

def twice (block : Block) (x : Fin 16) : Fin 16 :=
  runBlock false false block (runBlock false false block x)

theorem twice_up (block : Block) (x : Fin 16) :
    twice block x = join (!badExists block || high x) 3 := by
  unfold twice
  cases h : badExists block with
  | false =>
    obtain ⟨g, hg⟩ := block_normalizes_up block x
    rw [hg, block_update false g block 3 (Or.inl rfl), h]
    rfl
  | true =>
    simp [rejecting_block_keeps_high block h, high_join]

def doubledScan (blocks : List Block) (x : Fin 16) : Fin 16 :=
  blocks.foldl (fun state block => twice block state) x

private theorem doubled_from_boundary (blocks : List Block) (g : Bool) :
    doubledScan blocks (join g 3) = join (passes blocks || g) 3 := by
  induction blocks generalizing g with
  | nil => rfl
  | cons block rest ih =>
    change doubledScan rest (twice block (join g 3)) = _
    rw [twice_up, high_join, ih]
    simp [passes, Bool.or_assoc, Bool.or_comm]

theorem doubled_scan_all (block : Block) (rest : List Block) (x : Fin 16) :
    doubledScan (block :: rest) x = join (passes (block :: rest) || high x) 3 := by
  change doubledScan rest (twice block x) = _
  rw [twice_up, doubled_from_boundary]
  simp [passes, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

theorem doubled_scan_rank (block : Block) (rest : List Block) :
    (Finset.univ.image (doubledScan (block :: rest))).card =
      if passes (block :: rest) then 1 else 2 := by
  have hpoint : doubledScan (block :: rest) =
      fun x => join (passes (block :: rest) || high x) 3 :=
    funext (doubled_scan_all block rest)
  rw [hpoint]
  generalize passes (block :: rest) = passesSome
  revert passesSome
  decide

#print axioms block_normalizes_up
#print axioms rejecting_block_keeps_high
#print axioms twice_up
#print axioms doubled_scan_all
#print axioms doubled_scan_rank

end PEqualNP.Research.CubicSecondRank
