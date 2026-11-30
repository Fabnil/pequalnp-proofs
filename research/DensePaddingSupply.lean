import ClosedSwitchReservoir
import DensePaddingGreedy

namespace PEqualNP.ResolutionCover.ConnectedGap

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)

/-- A high-girth board with a known cover and exactly `m` rows in excess of
twice its cover size. Its spare labels allow the board to be connected to
other components. -/
theorem exists_dense_padding_supply (m r : ℕ) (rPos : 0 < r) :
    ∃ (s : ℕ) (D : Finset Triple) (cover : ↥D → Bool),
      2*s+m = D.card ∧ s ≤ 6*m+6*12^r+8*4^r ∧
      (∀ i : Fin 3, (D.image (fun t => t i)).card = s) ∧
      Satisfies cover (perfectCNF D) ∧ HasSpareComponents D ∧ NoShort (2*r) D ∧
      (∀ i j, (degreeFiber D i j).card ≤ 3) := by
  let target := 6*m+6*12^r
  obtain ⟨s,B,flags,enough,cap,cardB,banks,valid,long,degree⟩ :=
    exists_closed_switch_reservoir target (2*r) (by omega)
  have room (i : Fin 3) : 6*m+6*12^r < (B.image (fun t => t i)).card := by
    rw [banks i]
    exact enough
  obtain ⟨D,cover,layout,cardD,girth,labels,fit,_,spare⟩ :=
    exists_sparse_padding_augmentation rPos degree long room valid
  refine ⟨s,D,cover,?_,?_,?_,fit,spare,girth,layout.degree⟩
  · simpa only [cardB] using cardD.symm
  · simpa only [target, pow_mul (2:ℕ) 2 r, show (2:ℕ)^2=4 by decide] using cap
  · intro i
    rw [labels i,banks i]

end PEqualNP.ResolutionCover.ConnectedGap
