import LayeredRailCut
import LayeredRailPaths

namespace PEqualNP.ResolutionCover.SliceComparator

variable {m L p : ℕ} {G : LayeredCutGraph m L}
variable {d : LayerRailWord m L p → Bool}

/-- Read the cut on the canonical state words and clamp states
excluded by the initial and terminal tests. -/
def graphCutOfLayerRail (G : LayeredCutGraph m L) (d : LayerRailWord m L p → Bool)
    (i : Fin (L+1)) (z : LayeredWord m) : Bool :=
  let bit := d (layerRailWord p i z)
  if i = 0 then G.start z && bit else if i = Fin.last L then !G.finish z || bit else bit

/-- Read a critical cut at canonical states whenever the allowed graph
edges and endpoint connections have parity paths. -/
theorem layeredGraphCut_of_parityPaths (depth : 0 < L)
    {f : LayerRailWord m L p → Bool} (cut : CriticalCut f d)
    (initialPath : ∀ ⦃x⦄, G.start x = true →
      ParityReach f (fun _ => false) (layerRailWord p 0 x))
    (suffix : ∀ ⦃x⦄, G.finish x = true →
      ParityReach f (layerRailWord p (Fin.last L) x) (fun _ => true))
    (edgePath : ∀ (i : Fin L) ⦃x y⦄, G.edge i x y = true →
      (i.val = 0 → G.start x = true) → (i.val+1 = L → G.finish y = true) →
      ParityReach f (layerRailWord p i.castSucc x) (layerRailWord p i.succ y)) :
    LayeredGraphCut G (graphCutOfLayerRail G d) := by
  constructor
  · intro x starts
    have yes := cut.true_of_parity_prefix (initialPath starts)
    simp [graphCutOfLayerRail,starts,yes]
  · intro y finishes
    have endDistinct : (Fin.last L : Fin (L+1)) ≠ 0 := by
      intro same
      have impossible : L = 0 := congrArg Fin.val same
      omega
    have no := cut.false_of_parity_suffix (suffix finishes)
    simp [graphCutOfLayerRail,endDistinct,finishes,no]
  · intro i x y edge
    have notEnd : i.castSucc ≠ Fin.last L := by
      intro equal
      have values : i.val = L := congrArg Fin.val equal
      have bound := i.isLt
      omega
    have notStart : i.succ ≠ (0 : Fin (L+1)) := by
      intro equal
      have values : i.val+1 = 0 := congrArg Fin.val equal
      omega
    apply Bool.le_iff_imp.mpr
    intro accepted
    have early : i.val = 0 → G.start x = true := by
      intro zero
      have atStart : i.castSucc = 0 := Fin.ext zero
      simp only [graphCutOfLayerRail,atStart,ite_true,Bool.and_eq_true] at accepted
      exact accepted.1
    have rawYes : d (layerRailWord p i.castSucc x) = true := by
      by_cases atStart : i.castSucc = 0
      · have input : G.start x = true := early (congrArg Fin.val atStart)
        simpa [graphCutOfLayerRail,atStart,input] using accepted
      · simpa [graphCutOfLayerRail,atStart,notEnd] using accepted
    by_cases notChecked : i.succ = Fin.last L ∧ G.finish y = false
    · unfold graphCutOfLayerRail
      rw [ite_eq_right notStart,ite_eq_left notChecked.1,notChecked.2]
      rfl
    · have late : i.val+1 = L → G.finish y = true := by
        intro last
        apply Bool.eq_true_of_not_eq_false
        intro no
        exact notChecked ⟨Fin.ext last,no⟩
      have path := edgePath i edge early late
      have rawTarget := Bool.le_iff_imp.mp (cut.le_of_parityReach path) rawYes
      by_cases atLast : i.succ = Fin.last L
      · unfold graphCutOfLayerRail
        rw [ite_eq_right notStart,ite_eq_left atLast,rawTarget]
        simp
      · simp [graphCutOfLayerRail,notStart,atLast,rawTarget]

theorem layeredGraphCut_of_criticalCut (positive : 0 < m) (depth : 0 < L)
    (cut : CriticalCut (layerRailTarget G) d) : LayeredGraphCut G (graphCutOfLayerRail G d) :=
  layeredGraphCut_of_parityPaths depth cut
    (fun _ starts => layerRail_prefix G p positive depth starts)
    (fun _ finishes => layerRail_suffix G p positive depth finishes)
    (fun i _ _ edge starts finishes => layerRail_edge G p positive i edge starts finishes)

/-- The embedding preserves and reflects existence of a full path. -/
theorem layerRail_no_path_iff (G : LayeredCutGraph m L) (positive : 0 < m) (depth : 0 < L) :
    (¬ ParityReach (layerRailTarget (p:=p) G) (fun _ => false) (fun _ => true)) ↔ ¬ G.HasFullPath := by
  rw [← exists_criticalCut_iff_no_parity_path, ← layeredGraphCut_exists_iff]
  constructor
  · rintro ⟨d,valid⟩
    exact ⟨_,layeredGraphCut_of_criticalCut positive depth valid⟩
  · rintro ⟨c,valid⟩
    exact ⟨_,criticalCut_of_layeredGraphCut (p:=p) positive valid⟩

/-- Critical arity can be reached with fewer than twice the number of
rail coordinates plus six. -/
theorem exists_layerRail_critical_padding (m L : ℕ) :
    ∃ p t, 2*m*(L+1)+p+1 = 6*(2^t-1) ∧ 2*m*(L+1)+p ≤ 4*m*(L+1)+5 := by
  let n := 2*m*(L+1)
  let u := (n+6)/6
  let r := u.log2
  have above : u < 2^(r+1) := by
    simpa only [r,pow_succ,Nat.mul_comm] using (Nat.lt_log2_self (n:=u))
  have below : 2^r ≤ u := Nat.log2_self_le (by dsimp [u]; omega)
  have powerBound : 2^(r+1) ≤ 2*u := by rw [pow_succ]; omega
  let p := 6*(2^(r+1)-1)-(n+1)
  refine ⟨p,r+1,?_,?_⟩
  · change n+p+1 = _
    dsimp only [p,u] at *
    omega
  · rw [show 4*m*(L+1) = 2*n by unfold n; ring]
    change n+p ≤ 2*n+5
    dsimp only [p,u] at *
    omega

end PEqualNP.ResolutionCover.SliceComparator
