import CodeCliqueCNF
import OccurrenceModes

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_meta_61145 (SlotIn Switch)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.MonotoneMatching.Cardinality (literalCount)
open PEqualNP.SparseTriples (slots)
open PEqualNP.SparseDegree (count)
open PEqualNP.PaddedClique.CodeCliqueCNF
open PerfectCover

private theorem switch_size_ge_two {h s : ℕ} (hTwo : 2 ≤ h) (hs : 0 < s)
    (K : Switch h s) : 2 ≤ s := by
  by_contra! short
  have one : s = 1 := by omega
  have twoRows : 1 < K.board.card := by rw [K.card_board, one]; decide
  obtain ⟨r, hr, t, ht, distinct⟩ := Finset.one_lt_card.mp twoRows
  have bankOne (u) (hu : u ∈ K.board) : u 1 = 0 := by
    have bound : u 1 < 1 := by simpa [SlotIn, one] using K.in_range u hu 1
    omega
  have bankTwo (u) (hu : u ∈ K.board) : u 2 = 0 := by
    have bound : u 2 < 1 := by simpa [SlotIn, one] using K.in_range u hu 2
    omega
  let rows : Fin (0+2) → (Fin 3 → ℕ) := ![r, t]
  let labels : Fin (0+2) → Fin 3 × ℕ := ![(1, 0), (2, 0)]
  apply K.long 0 hTwo
  refine ⟨rows, labels, ?_, ?_, ?_⟩
  · intro i j equal
    fin_cases i <;> fin_cases j <;> simp_all [rows, Ne.symm distinct]
  · intro i j equal
    fin_cases i <;> fin_cases j <;> simp_all [labels]
  · intro j
    fin_cases j
    · exact ⟨hr, bankOne r hr, bankOne t ht⟩
    · exact ⟨ht, bankTwo t ht, bankTwo r hr⟩

private theorem slots_le_marked_scaled {n c} (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    (cEight : 8 ≤ c) : 16 * slots (vars n c) (lengths k A) ≤
      17 * Fintype.card (Marked k A) := by
  have copiesCap : vars n c + literalCount (baseClauses k A) ≤ copies k A := by
    simp [copies]
  have padded := Nat.mul_le_mul_right (2 * copies k A) cEight
  simp only [slots, occurrences_eq, Marked, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  rw [show c * copies k A * 2 = c * (copies k A * 2) by ring]
  rw [show c * (2 * copies k A) = c * (copies k A * 2) by ring] at padded
  omega

theorem code_occurrence_board_cap {n c h s} (hTwo : 2 ≤ h) (hs : 0 < s) (K : Switch h s)
    (k : Fin (n+1)) (A : Fin c → Edge n → Bool) (cEight : 8 ≤ c) :
    (occurrenceBoard hs K (formula k A)).card ≤ 42 * (s * Fintype.card (Marked k A)) := by
  let F := formula k A
  let M := Fintype.card (Marked k A)
  let S := slots (vars n c) (lengths k A)
  have countCap : count ∅ F ≤ 6 * S := PEqualNP.SparseTriples.board_card ∅ F
  have sizeCap := (occurrence_board_geometry hs K F).2.2
  have scale : 2 * (6*s+1) ≤ 13*s := by
    have large := switch_size_ge_two hTwo hs K
    omega
  have sparse : 16*S ≤ 17*M := slots_le_marked_scaled k A cEight
  have bound : 16 * (occurrenceBoard hs K F).card ≤ 672 * (s*M) := calc
    _ ≤ 16 * ((6*s+1) * (6*S)) :=
      Nat.mul_le_mul_left _ (sizeCap.trans (Nat.mul_le_mul_left _ countCap))
    _ = (2*(6*s+1)) * (3*(16*S)) := by ring
    _ ≤ (13*s) * (3*(17*M)) := Nat.mul_le_mul scale (Nat.mul_le_mul_left _ sparse)
    _ = 663 * (s*M) := by ring
    _ ≤ 672 * (s*M) := by omega
  change (occurrenceBoard hs K F).card ≤ 42 * (s*M)
  omega

end PEqualNP.ResolutionCover.RationalSimulation

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_meta_61145 (Switch)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.MonotoneMatching.Cardinality (literalCount)
open PEqualNP.SparseTriples (slots)
open PEqualNP.SparseDegree (count)
open PEqualNP.PaddedClique.CodeCliqueCNF
open PerfectCover

/-- Longer codes reduce the relative contribution of the unmarked source clauses. -/
theorem code_occurrence_board_cap_forty {n c h s} (hTwo : 2 ≤ h) (hs : 0 < s)
    (K : Switch h s) (k : Fin (n+1)) (A : Fin c → Edge n → Bool) (cTwenty : 20 ≤ c) :
    (occurrenceBoard hs K (formula k A)).card ≤ 40 * (s * Fintype.card (Marked k A)) := by
  let F := formula k A
  let M := Fintype.card (Marked k A)
  let S := slots (vars n c) (lengths k A)
  have countCap : count ∅ F ≤ 6 * S := PEqualNP.SparseTriples.board_card ∅ F
  have sizeCap := (occurrence_board_geometry hs K F).2.2
  have scale : 2 * (6*s+1) ≤ 13*s := by
    have large := switch_size_ge_two hTwo hs K
    omega
  have sparse : 40*S ≤ 41*M := by
    have copiesCap : vars n c + literalCount (baseClauses k A) ≤ copies k A := by simp [copies]
    have padded := Nat.mul_le_mul_right (2*copies k A) cTwenty
    simp only [S, M, slots, occurrences_eq, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    rw [show c*copies k A*2 = c*(copies k A*2) by ring]
    rw [show c*(2*copies k A) = c*(copies k A*2) by ring] at padded
    omega
  have bound : 40 * (occurrenceBoard hs K F).card ≤ 1600 * (s*M) := calc
    _ ≤ 40*((6*s+1)*(6*S)) :=
      Nat.mul_le_mul_left _ (sizeCap.trans (Nat.mul_le_mul_left _ countCap))
    _ = (2*(6*s+1))*(3*(40*S)) := by ring
    _ ≤ (13*s)*(3*(41*M)) := Nat.mul_le_mul scale (Nat.mul_le_mul_left _ sparse)
    _ = 1599*(s*M) := by ring
    _ ≤ _ := by omega
  change (occurrenceBoard hs K F).card ≤ 40 * (s*M)
  omega

end PEqualNP.ResolutionCover.RationalSimulation
