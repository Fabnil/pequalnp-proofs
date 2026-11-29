import PEqualNP.Outside.L_meta_34776

open PEqualNP.Outside.L_meta_34776.L_meta_10648_aux

noncomputable def checkWith (ps : List (ℕ × ℕ)) (K t H HN : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B =>
    frc (avl P m rawL) (fun v => anySub v (fun r => st l fun l => st m fun m => st g fun g => st B fun B => startv l m g B K t H HN r)))
    (pL (ps.map fun e => 16 + (K - e.2)))) (pL (ps.map fun _ => 16))) (ps.map fun e => mz e.1)) (mz 0)) (lz 0)

def projections : List (ℕ × ℕ) := [(32,11),(1,10),(2,10),(4,10),(8,10),(16,10),(64,9),(33,8),(34,8),(36,8),(40,8),(48,8),(42,7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem twoBranches : checkWith projections 12 0 FF FF = false := by decide +kernel

#print axioms twoBranches
