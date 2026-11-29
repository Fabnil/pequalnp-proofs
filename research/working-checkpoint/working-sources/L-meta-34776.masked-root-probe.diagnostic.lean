import PEqualNP.Outside.L_meta_34776
open PEqualNP.Outside.L_meta_34776.L_meta_10648_aux

def binary : ℕ := [60, 150, 38, 58, 194, 32, 52, 30].foldr (fun i m => 2^i + m) 0
def unary : ℕ := [140, 134, 112, 132].foldr (fun i m => 2^i + m) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem masked_root : chk 0 12 0 binary unary = false := by decide +kernel

#print axioms masked_root
