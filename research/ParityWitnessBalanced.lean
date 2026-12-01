import ParityWitnessGraph
import WeightedThresholdTap

namespace PEqualNP.ResolutionCover.SliceComparator.ParityWitnessGraph

open PEqualNP.Outside.L_lib_823 (cnt)

private def flipLast {k : ℕ} (x : LayeredWord (k + 1)) : LayeredWord (k + 1) :=
  Function.update x (Fin.last k) (!(x (Fin.last k)))

private theorem flipLast_involutive (k : ℕ) :
    Function.Involutive (flipLast (k := k)) := by
  intro x
  funext i
  by_cases same : i = Fin.last k
  · subst i
    simp [flipLast]
  · simp [flipLast, Function.update_of_ne same]

private theorem even_flipLast {k : ℕ} (x : LayeredWord (k + 1)) :
    even (flipLast x) = !(even x) := by
  have count : cnt (flipLast x) k = cnt x k := by
    unfold cnt
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases earlier : i.val < k
    · have neq : i ≠ Fin.last k := by
        intro same
        subst i
        simp at earlier
      simp [earlier, flipLast, Function.update_of_ne neq]
    · simp [earlier]
  have prior :
      prefixParity (flipLast x) (Fin.last k).castSucc = prefixParity x (Fin.last k).castSucc := by
    simpa [prefixParity] using congrArg (fun a : ℕ => decide (a % 2 = 1)) count
  have lastSucc : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
  unfold even
  rw [← lastSucc, prefixParity_step, prefixParity_step, prior]
  simp only [flipLast, Function.update_self]
  cases prefixParity x (Fin.last k).castSucc <;> cases x (Fin.last k) <;> decide

/-- With at least one input bit, the even and odd words contribute opposite signs in pairs. -/
theorem even_balanced {b : ℕ} (positive : 0 < b) :
    ∑ x : LayeredWord b, thresholdLabelSign even x = 0 := by
  cases b with
  | zero => omega
  | succ k =>
    classical
    let e := (flipLast_involutive k).toPerm _
    have reindex :
        (∑ x : LayeredWord (k + 1), thresholdLabelSign even (flipLast x)) =
          ∑ x : LayeredWord (k + 1), thresholdLabelSign even x :=
      Equiv.sum_comp e _
    have negate (x : LayeredWord (k + 1)) :
        thresholdLabelSign even (flipLast x) = -thresholdLabelSign even x := by
      cases h : even x <;> simp [thresholdLabelSign, even_flipLast, h]
    simp only [negate, Finset.sum_neg_distrib] at reindex
    omega

end PEqualNP.ResolutionCover.SliceComparator.ParityWitnessGraph
