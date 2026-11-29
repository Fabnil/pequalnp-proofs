import CycleProjection
import DifferenceGraph
import BipartiteMoore

namespace PEqualNP.GirthDistance

open PEqualNP.Outside.L_meta_61145 (Triple Menu BoardValid NoShort)
open scoped symmDiff ENat

variable {h n q r : Nat} {B W Z : Finset Triple} {x : Menu n}

theorem difference_girth (long : NoShort h B) (subW : W ⊆ B) (subZ : Z ⊆ B)
    (okW : BoardValid q x W) (okZ : BoardValid q x Z) :
    (h : ℕ∞) < (graph W Z).egirth :=
  embedded_girth (graph W Z) (row W Z) long (row_mem subW subZ)
    (fun edge => adj_shared edge)
    (fun edge edge' hit hit' => shared_edge_unique okW okZ edge edge' hit hit')

/-- Distinct covers of the same demand give a simple balanced cubic graph of large girth. -/
theorem exact_cover_distance (long : NoShort h B) (h2 : 2 ≤ h) (radius : 2*r ≤ h)
    (subW : W ⊆ B) (subZ : Z ⊆ B) (okW : BoardValid q x W) (okZ : BoardValid q x Z)
    (distinct : W ≠ Z) :
    2^(r+2) ≤ (W ∆ Z).card+2 := by
  letI : Nonempty (Diff W Z) := (diff_nonempty_iff W Z).mpr distinct
  have lg : ((2*r : Nat) : ℕ∞) < (graph W Z).egirth :=
    (ENat.natCast_le_natCast.mpr radius).trans_lt (difference_girth long subW subZ okW okZ)
  have cardinal := bipartite_moore_bound (graph W Z)
    (neighbor_ncard long h2 subW subZ okW okZ) (color W Z)
    (fun e => adj_color_ne e) (balanced_coloring okW okZ) r lg
  rwa [card_diff] at cardinal

theorem two_covers_board_size (long : NoShort h B) (h2 : 2 ≤ h) (radius : 2*r ≤ h)
    (subW : W ⊆ B) (subZ : Z ⊆ B) (okW : BoardValid q x W) (okZ : BoardValid q x Z)
    (distinct : W ≠ Z) :
    2^(r+2) ≤ B.card+2 := by
  classical
  have sub : W ∆ Z ⊆ B := by
    intro t ht
    rcases Finset.mem_symmDiff.mp ht with ⟨inW,_⟩ | ⟨inZ,_⟩
    · exact subW inW
    · exact subZ inZ
  exact (exact_cover_distance long h2 radius subW subZ okW okZ distinct).trans
    (Nat.add_le_add_right (Finset.card_le_card sub) 2)

private theorem hamming_triangle {α : Type*} [DecidableEq α] (A T C : Finset α) :
    (A ∆ C).card ≤ (A ∆ T).card+(T ∆ C).card :=
  (Finset.card_le_card (symmDiff_triangle A T C)).trans (Finset.card_union_le _ _)

/-- A received set of triples inside this radius has at most one valid correction. -/
theorem unique_cover_near (long : NoShort h B) (h2 : 2 ≤ h) (radius : 2*r ≤ h)
    (subW : W ⊆ B) (subZ : Z ⊆ B) (okW : BoardValid q x W) (okZ : BoardValid q x Z)
    (received : Finset Triple)
    (nearW : (W ∆ received).card ≤ 2^(r+1)-2)
    (nearZ : (Z ∆ received).card ≤ 2^(r+1)-2) :
    W = Z := by
  classical
  by_contra distinct
  have low := exact_cover_distance long h2 radius subW subZ okW okZ distinct
  have high := hamming_triangle W received Z
  rw [symmDiff_comm received Z] at high
  have atleast : 2 ≤ 2^(r+1) := by
    rw [pow_succ]
    have pos : 0 < 2^r := Nat.pow_pos (by decide)
    omega
  rw [show r+2=(r+1)+1 by omega,pow_succ] at low
  omega

end PEqualNP.GirthDistance
