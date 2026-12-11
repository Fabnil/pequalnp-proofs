import Mathlib

namespace AG25SixLineFacts

def masks : List ℕ :=
  [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852,
   83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192,
   276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098,
   539017476, 541132296, 545392688]

def geometricIncidence (r : Fin 25) (c : Fin 30) : Prop :=
  if c.val < 25 then
    r.val % 5 = (c.val / 5 * (r.val / 5) + c.val % 5) % 5
  else
    r.val / 5 = c.val - 25

instance (r : Fin 25) (c : Fin 30) : Decidable (geometricIncidence r c) :=
  inferInstanceAs (Decidable (if c.val < 25 then
    r.val % 5 = (c.val / 5 * (r.val / 5) + c.val % 5) % 5
  else r.val / 5 = c.val - 25))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem encoding :
    ∀ (r : Fin 25) (c : Fin 30),
      (masks.getD r.val 0).testBit c.val = decide (geometricIncidence r c) := by
  decide

def cols : Finset (Fin 30) := {0, 1, 5, 6, 13, 23}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sharp_witness :
    (Finset.univ.filter (fun r : Fin 25 =>
      ∀ c ∈ cols, (masks.getD r.val 0).testBit c.val = false)) =
      ({2, 4, 8, 9, 14, 17, 22, 23} : Finset (Fin 25)) := by
  decide

end AG25SixLineFacts
