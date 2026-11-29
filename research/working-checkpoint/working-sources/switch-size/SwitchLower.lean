import ClosedGirth
import ClosedModes
import CoverDistance

namespace PEqualNP.SwitchSize

open PEqualNP.Outside.L_meta_61145 (Triple Switch switch_exists CoverTag boardOf board_card encodeEmb)
open scoped symmDiff

variable {h s r : Nat}

private theorem switch_positive (S : Switch h s) : 0 < s := by
  by_contra! zero
  have empty : S.passive = ∅ := Finset.card_eq_zero.mp (S.card_passive.trans (by omega))
  have port := (S.port_counts 0).1
  simp [empty] at port

/-- Every switch with separated ports and no short cycles pays this size cost in each mode. -/
theorem switch_size_lower (S : Switch h s) (h2 : 2 ≤ h) (radius : 2*r ≤ h) :
    2^(r+1) ≤ s+1 := by
  have positive := switch_positive S
  have apart : closedMode S false ≠ closedMode S true := by
    intro eq
    have distance := closed_mode_symmDiff_card h2 S
    rw [eq, symmDiff_self] at distance
    change 0 = 2*s at distance
    omega
  have lower := PEqualNP.GirthDistance.exact_cover_distance (noShort_closed S.long S.far)
    h2 radius (closed_mode_sub S false) (closed_mode_sub S true)
    (closed_mode_valid h2 positive S false) (closed_mode_valid h2 positive S true) apart
  rw [closed_mode_symmDiff_card h2 S, show r+2=(r+1)+1 by omega, pow_succ] at lower
  omega

theorem switch_size_range (h : Nat) (h2 : 2 ≤ h) :
    (∀ s, Nonempty (Switch h s) → 2^(h/2+1) ≤ s+1) ∧
    ∃ s, 2^(h/2+1) ≤ s+1 ∧ s ≤ 8*2^h ∧ Nonempty (Switch h s) := by
  have universal (s : Nat) (witness : Nonempty (Switch h s)) : 2^(h/2+1) ≤ s+1 := by
    obtain ⟨S⟩ := witness
    exact switch_size_lower S h2 (show 2*(h/2) ≤ h by omega)
  refine ⟨universal, ?_⟩
  obtain ⟨s, _, upper, witness⟩ := switch_exists h h2
  exact ⟨s, universal s witness, upper, witness⟩

theorem switch_size_at_four (S : Switch 4 s) : 7 ≤ s := by
  have bound := switch_size_lower S (by decide) (r := 2) (by decide)
  norm_num at bound
  omega

/-- Candidate count for the accepted three-switches-per-row construction. -/
theorem switch_board_size_lower {n m : Nat} {E : Fin m → Fin 3 → Fin n}
    (S : Switch h s) (h2 : 2 ≤ h) (radius : 2*r ≤ h) (emb : CoverTag E S ↪ Triple) :
    (6*(2^(r+1)-1)+1)*m ≤ (boardOf emb).card := by
  have lower := switch_size_lower S h2 radius
  rw [board_card]
  exact Nat.mul_le_mul_right m (by omega)

/-- At this logarithmic girth cutoff the accepted construction has a quadratic size floor. -/
theorem log_girth_board_size {n m : Nat} {E : Fin m → Fin 3 → Fin n}
    (hm : 2 ≤ m) (S : Switch (2*m.log2) s) (hs : 0 < s) :
    (6*m+1)*m ≤ (boardOf (encodeEmb (E := E) hs S)).card := by
  have nonzero : m ≠ 0 := by omega
  have atLeast : 1 ≤ m.log2 := (Nat.le_log2 nonzero).mpr (by simpa using hm)
  have cutoff : m < 2^(m.log2+1) := (Nat.log2_lt nonzero).mp (Nat.lt_succ_self _)
  have lower := switch_size_lower S (show 2 ≤ 2*m.log2 by omega) (r := m.log2) le_rfl
  rw [board_card]
  exact Nat.mul_le_mul_right _ (by omega)

end PEqualNP.SwitchSize
