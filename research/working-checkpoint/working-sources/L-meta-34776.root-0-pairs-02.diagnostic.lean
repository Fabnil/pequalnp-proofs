import PEqualNP.Outside.L_meta_34776
open PEqualNP.Outside.L_meta_34776.L_meta_10648_aux
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem oneBranch : chk 0 12 0 (2 ^ 150) 0 = false := by decide +kernel

#print axioms oneBranch
