namespace PEqualNP.Outside.L_meta_59651

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_10788.L11022RestrictSupport
open CircuitHelpers CircuitHelpers.Readers CircuitHelpers.PermInputs

private def pinOne (x : Fin 8 → Bool) : Bool := target (Function.update x 1 false)

private def pinBoth (x : Fin 8 → Bool) : Bool := pinOne (Function.update x 6 false)

private def order : Fin 8 → Fin 6 := ![1, 0, 2, 4, 5, 3, 0, 0]

private def table (x : Fin 6 → Bool) : Bool :=
  (18446461494925130408 : ℕ).testBit (tableIndex x)

set_option maxRecDepth 24000 in
private theorem minor_relabels : (fun x : Fin 6 → Bool => pinBoth (x ∘ order)) = table := by
  funext x
  revert x
  decide +kernel

private theorem pin_one_free (b : Bool) :
    ∃ x y : Fin 8 → Bool, target (Function.update x 1 b) ≠ target (Function.update y 1 b) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  revert b
  decide +kernel

private theorem pin_both_free (b : Bool) :
    ∃ x y : Fin 8 → Bool, pinOne (Function.update x 6 b) ≠ pinOne (Function.update y 6 b) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  revert b
  decide +kernel

private theorem pin_one_dep : Dep pinOne 6 := by
  refine ⟨fun i => decide (i = 0), ?_⟩
  decide +kernel

private theorem cut_one (f : (Fin 8 → Bool) → Bool) (v : Fin 8) (d : Dep f v)
    (nc : ∀ b : Bool, ∃ x y, f (Function.update x v b) ≠ f (Function.update y v b))
    {s : ℕ} (fit : HasCircuitSize 8 f s) :
    ∃ t, t + 1 ≤ s ∧ HasCircuitSize 8 (fun x => f (Function.update x v false)) t := by
  obtain ⟨gs,out,least,bound⟩ := exists_least 8 f s (dep_nc d) fit
  obtain ⟨j, reader⟩ := least.dep_read v d nc
  have drop := least.save v false (nc false) {j} (by
    intro k hk
    obtain rfl : k = j := Finset.mem_singleton.mp hk
    exact rc_input false reader)
  obtain ⟨t, cost, reduced⟩ := drop
  simp at cost
  exact ⟨t, by omega, reduced⟩

theorem lower_thirteen {s : ℕ} (fit : HasCircuitSize 8 target s) : 13 ≤ s := by
  obtain ⟨k, cost1, sub1⟩ := cut_one target 1 (target_essential 1) pin_one_free fit
  obtain ⟨j, cost2, sub2⟩ := cut_one pinOne 6 pin_one_dep pin_both_free sub1
  have minor := relabel_size order pinBoth j sub2
  rw [minor_relabels] at minor
  have bound := PEqualNP.Outside.V_meta_9965__k11.2 j minor
  omega

end PEqualNP.Outside.L_meta_59651
