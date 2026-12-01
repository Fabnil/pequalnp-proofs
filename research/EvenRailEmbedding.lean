import EvenRailPaths
import EvenRailLifting
import LayeredRailEmbedding
import CalibratedTripleCut

namespace PEqualNP.ResolutionCover.SliceComparator

variable {m L p t s : ℕ} {G : LayeredCutGraph m L}
variable {d : LayerRailWord m L p → Bool}

theorem layeredGraphCut_of_evenRailTarget (positive : 0 < m) (depth : 0 < L)
    (cut : CriticalCut (evenRailTarget G) d) : LayeredGraphCut G (graphCutOfLayerRail G d) :=
  layeredGraphCut_of_parityPaths depth cut
    (fun _ starts => evenRail_prefix G p positive depth starts)
    (fun _ finishes => evenRail_suffix G p positive depth finishes)
    (fun i _ _ edge starts finishes => evenRail_edge G p positive i edge starts finishes)

theorem evenRailTarget_no_path_iff (positive : 0 < m) (even : m%2 = 0) (depth : 0 < L)
    (oddArity : (2*m*(L+1)+p)%2 = 1) :
    (¬ ParityReach (evenRailTarget (p:=p) G) (fun _ => false) (fun _ => true)) ↔ ¬ G.HasFullPath := by
  rw [← exists_criticalCut_iff_no_parity_path, ← layeredGraphCut_exists_iff]
  constructor
  · rintro ⟨d,valid⟩
    exact ⟨_,layeredGraphCut_of_evenRailTarget positive depth valid⟩
  · rintro ⟨c,valid⟩
    exact ⟨_,criticalCut_of_even_layeredGraphCut positive even oddArity
      (fun _ => legal_of_evenRailTarget_true G) valid⟩

end PEqualNP.ResolutionCover.SliceComparator
