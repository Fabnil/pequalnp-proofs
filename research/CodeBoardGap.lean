import ConstantErrorTransfer
import RepeatedCodeAgreement
import CodeCliqueCNF
import OccurrenceModes
import TightCodeBoardCap

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open PEqualNP.Outside.L_meta_61145 (Switch switch_exists)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.SparseTriples (Slot Occurrence owner slots occurrences)
open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.Library (P NP L032)
open PEqualNP.PaddedClique (ksat3_in_PPoly_of_clique_slices)
open PEqualNP.PaddedClique.RawCliqueGraph (rawEdgeSlice edgeMaskAtWidth_correct)
open PEqualNP.PaddedClique.RawEdgeCompiler (polynomial_rawEdgeSlice)
open PEqualNP.PaddedClique.CodeCliqueCNF
open PEqualNP.PaddedClique.DistanceCode
open PerfectCover BinaryWeights Polytope

private theorem mark_card_le_slots {n c : ℕ} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :
    Fintype.card (Marked k A) ≤ slots (vars n c) (lengths k A) := by
  have cap := Fintype.card_le_of_injective (mark k A) (mark k A).injective
  simpa [Slot, Occurrence, slots, occurrences, Fintype.card_sum, Fintype.card_sigma] using cap

private theorem mark_card_positive {n c : ℕ} (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    (cPos : 0<c) : 0<Fintype.card (Marked k A) := by
  simp only [Marked, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact Nat.mul_pos cPos (Nat.mul_pos (copies_pos k A) (by decide))

private theorem edge_card_succ_le (n : ℕ) : Fintype.card (Edge n)+1 ≤ (n+1)^2 := by
  have raw := Fintype.card_le_of_injective (fun e : Edge n => e.val) Subtype.val_injective
  have card : Fintype.card (Edge n) ≤ n^2 := by simpa [Fintype.card_prod, pow_two] using raw
  calc
    _ ≤ n^2+1 := Nat.add_le_add_right card 1
    _ ≤ (n+1)^2 := by rw [show (n+1)^2 = n^2+2*n+1 by ring]; omega

noncomputable def encodingRows : Polynomial ℕ :=
  Polynomial.C (672*7290)*(Polynomial.X+1)^6

noncomputable def encodingGates : Polynomial ℕ := 56*(Polynomial.X+1)^4

private theorem encoding_code_cap (n : ℕ) :
    codeLength (Fintype.card (Edge n))+1 ≤9*(n+1)^2 := by
  have cap := edge_card_succ_le n
  have pos : 1≤(n+1)^2 := Nat.pow_pos (Nat.succ_pos n)
  unfold codeLength
  omega

private theorem source_model_of_perfect {n c h s : ℕ} (hs : 0<s) (K : Switch h s)
    (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    (flags : ↥(occurrenceBoard hs K (formula k A)) → Bool)
    (valid : Satisfies flags (perfectCNF (occurrenceBoard hs K (formula k A)))) :
    PEqualNP.SparseTriples.Satisfies ∅ (formula k A) (fun _ => false)
      (fun i => flags (tap hs K (formula k A) i)) := by
  have decoded := perfect_reads_source_of_sat hs K (formula k A)
    (source_satisfiable k A) flags valid
  exact ⟨by simp, (source_satisfies _ _).mp decoded⟩

/-- The marked switch phases score the repeated code coordinates of the
accepted input word carried by the perfect cover. -/
private theorem code_score {n c h s : ℕ} (hs : 0<s) (K : Switch h s)
    (k : Fin (n+1)) (A : Fin c → Edge n → Bool) (x : Edge n → Bool)
    (flags : ↥(occurrenceBoard hs K (formula k A)) → Bool)
    (valid : Satisfies flags (perfectCNF (occurrenceBoard hs K (formula k A)))) :
    weightedScore (oneTwoProbe (occurrenceWires hs K (formula k A) (mark k A))
      (fun p : Marked k A × Bool => encodeOn A x p.1.1 == p.2)) (point flags) =
      (occurrenceCoverSize s (formula k A):ℝ) + (s:ℝ)*
        ((Finset.univ.filter (fun i : Marked k A =>
          encodeOn A (raw (fun j => flags (tap hs K (formula k A) j))) i.1 =
            encodeOn A x i.1)).card:ℝ) := by
  let Y := fun j => flags (tap hs K (formula k A) j)
  have model := source_model_of_perfect hs K k A flags valid
  have observed (i : Marked k A) :
      flags (tap hs K (formula k A) (owner (formula k A) (mark k A i))) =
        encodeOn A (raw Y) i.1 := by
    rw [owner_mark k A i]
    exact (model_code k A model i.1).trans (congrFun (code_eq_encoder A (raw Y)) _)
  have score := occurrence_agreement_score hs K (formula k A) (source_satisfiable k A)
    (mark k A) (fun i => encodeOn A x i.1) flags valid
  simpa only [observed, Y] using score

private theorem code_quarter_gap {n c h s : ℕ} (hs : 0<s) (K : Switch h s)
    (k : Fin (n+1)) (A : Fin c → Edge n → Bool) (cPos : 0<c)
    (apart : ∀ x y : Edge n → Bool, x≠y → c≤4*distance (encodeOn A x) (encodeOn A y)) :
    OneTwoQuarterGap (occurrenceBoard hs K (formula k A))
      (occurrenceWires hs K (formula k A) (mark k A))
      (fun x (p : Marked k A × Bool) => encodeOn A x p.1.1 == p.2)
      (cliqueDecision k) (occurrenceCoverSize s (formula k A)) (s*Fintype.card (Marked k A)) := by
  refine ⟨Nat.mul_pos hs (mark_card_positive k A cPos),
    occurrence_cover_le_board hs K _ (source_satisfiable k A),
    occurrence_bonus_le_board hs K _ (mark k A),
    ?_, ?_, ?_⟩
  · simpa only [Nat.mul_assoc] using
      occurrence_board_cap hs K (formula k A) (slots_le_twice_marked k A cPos)
  · intro x yes
    have clique := (cliqueDecision_true k x).mp yes
    obtain ⟨Y, model⟩ := (accepts_iff_clique k A x).mpr clique
    have source := (source_satisfies (formula k A) Y).mpr model.2
    obtain ⟨flags, valid, read⟩ := source_lifts_perfect hs K (formula k A) Y source
    refine ⟨flags, valid, ?_⟩
    have same : (fun j => flags (tap hs K (formula k A) j)) = Y := funext read
    rw [code_score hs K k A x flags valid, same, raw_eq_of_pinned k A model]
    simp [Nat.cast_mul]
  · intro x no flags valid
    let Y := fun j => flags (tap hs K (formula k A) j)
    have model := source_model_of_perfect hs K k A flags valid
    have different : raw Y ≠ x := by
      intro equal
      have accepted : cliqueDecision k x = true := (cliqueDecision_true k x).mpr
        ⟨selection Y, equal ▸ model_clique k A model⟩
      rw [no] at accepted
      contradiction
    let equal := (Finset.univ.filter (fun i : Marked k A =>
      encodeOn A (raw Y) i.1 = encodeOn A x i.1)).card
    have cap : 4*equal≤3*Fintype.card (Marked k A) :=
      repeated_agreement_le (J:=Fin (copies k A) × Bool) (encodeOn A (raw Y)) (encodeOn A x)
        (apart (raw Y) x different)
    have scaled : 4*(s*equal)≤3*(s*Fintype.card (Marked k A)) := calc
      _ = s*(4*equal) := by ring
      _ ≤ s*(3*Fintype.card (Marked k A)) := Nat.mul_le_mul_left s cap
      _ = _ := by ring
    have real : 4*((s:ℝ)*equal)≤3*((s:ℝ)*Fintype.card (Marked k A)) := by exact_mod_cast scaled
    rw [code_score hs K k A x flags valid]
    change (occurrenceCoverSize s (formula k A):ℝ)+(s:ℝ)*equal ≤ _
    push_cast
    linarith only [real]

/-- The fixed-board construction bounds the row count and has constant total probe weight. -/
theorem code_clique_gap_encodings_with_total (boardProperty : Finset Triple → Prop)
    (holds : ∀ {v m h s : ℕ} {len : Fin m → ℕ} (hs : 0<s) (K : Switch h s)
      (F : PEqualNP.SparseTriples.Formula v m len), boardProperty (occurrenceBoard hs K F))
    (n : ℕ) (k : Fin (n+1)) (h : ℕ) (hTwo : 2≤h) :
    ∃ encoding : CliqueGapEncoding k h (2^h*encodingRows.eval n) (encodingGates.eval n),
      boardProperty encoding.board ∧ encoding.board.card ≤ 42*encoding.bonus ∧
      4 ≤ encoding.bonus ∧ ∀ x, (∑ t, oneTwoProbe encoding.wires (encoding.prepare x) t) =
        ((encoding.board.card + encoding.bonus : ℕ) : ℝ) := by
  obtain ⟨A, calculator, distanceProof⟩ := exists_uniform_encoder_on (Edge n)
  let c := codeLength (Fintype.card (Edge n))
  have cEight : 8≤c := by dsimp [c, codeLength]; omega
  have cPos : 0<c := by dsimp [c, codeLength]; positivity
  have apart (x y : Edge n → Bool) (ne : x≠y) :
      c≤4*distance (encodeOn A x) (encodeOn A y) := by
    have strict := distanceProof x y ne
    calc
      c = 4*(2*(Fintype.card (Edge n)+1)) := by dsimp [c, codeLength]; omega
      _ ≤ _ := Nat.mul_le_mul_left 4 strict.le
  obtain ⟨s, hs, switchCap, ⟨K⟩⟩ := switch_exists h hTwo
  let F := formula k A
  let B := occurrenceBoard hs K F
  let M := Fintype.card (Marked k A)
  have markedLarge : 16 ≤ M := by
    have copiesOne : 1 ≤ copies k A := copies_pos k A
    change 16 ≤ Fintype.card (Marked k A)
    simpa only [Marked, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] using
      Nat.mul_le_mul cEight (Nat.mul_le_mul_right 2 copiesOne)
  have bonusLarge : 4 ≤ s*M := calc
    _ ≤ 1*16 := by decide
    _ ≤ _ := Nat.mul_le_mul hs markedLarge
  have geometry := occurrence_board_geometry hs K F
  have gap := code_quarter_gap hs K k A cPos apart
  have markCap : M≤7290*(n+1)^6 := calc
    _ ≤ slots (vars n c) (lengths k A) := mark_card_le_slots k A
    _ ≤ 90*(c+1)^2*(n+1)^2 := slots_polynomial k A
    _ ≤ 90*(9*(n+1)^2)^2*(n+1)^2 := by
      have cap : c+1≤9*(n+1)^2 := encoding_code_cap n
      gcongr
    _ = _ := by ring
  have rowCap : B.card≤2^h*encodingRows.eval n := calc
    _ ≤ 84*(s*M) := gap.input_le
    _ ≤ 84*(8*2^h)*(7290*(n+1)^6) := by
      rw [← Nat.mul_assoc]
      gcongr
    _ = _ := by
      simp [encodingRows, Polynomial.eval_mul, Polynomial.eval_pow]
      ring
  have computation := cmp_polarized_code calculator (fun i : Marked k A => i.1)
  have cost : 40*(Fintype.card (Edge n)+1)^2 + 2*c ≤ encodingGates.eval n := by
    let e := Fintype.card (Edge n)+1
    have eCap : e≤(n+1)^2 := edge_card_succ_le n
    have one : 1≤e := by dsimp [e]; omega
    have self : e≤e^2 := by
      simpa [pow_two] using Nat.mul_le_mul_left e one
    calc
      _ = 40*e^2+16*e := by dsimp [c, codeLength, e]; ring
      _ ≤ 40*e^2+16*e^2 := by gcongr
      _ ≤ 40*((n+1)^2)^2+16*((n+1)^2)^2 := by gcongr
      _ = _ := by simp [encodingGates, Polynomial.eval_mul, Polynomial.eval_pow]; ring
  refine ⟨{
    Ports := Marked k A × Bool
    board := B
    wires := occurrenceWires hs K F (mark k A)
    prepare := fun x p => encodeOn A x p.1.1 == p.2
    q := occurrenceCoverSize s F
    bonus := s*M
    rows := rowCap
    girth := geometry.1
    degree := geometry.2.1
    possible := occurrence_board_satisfiable hs K F (source_satisfiable k A)
    preprocessing := computation.mono cost
    gap := gap }, holds hs K F, code_occurrence_board_cap hTwo hs K k A cEight, bonusLarge, ?_⟩
  intro x
  simpa only [B, M, Nat.cast_add, Nat.cast_mul] using
    occurrence_probe_total hs K F (mark k A) (fun i : Marked k A => encodeOn A x i.1)

/-- Preserve a property of the underlying board and bound its row count by 42 times the bonus. -/
theorem code_clique_gap_encodings_with (boardProperty : Finset Triple → Prop)
    (holds : ∀ {v m h s : ℕ} {len : Fin m → ℕ} (hs : 0<s) (K : Switch h s)
      (F : PEqualNP.SparseTriples.Formula v m len), boardProperty (occurrenceBoard hs K F))
    (n : ℕ) (k : Fin (n+1)) (h : ℕ) (hTwo : 2≤h) :
    ∃ encoding : CliqueGapEncoding k h (2^h*encodingRows.eval n) (encodingGates.eval n),
      boardProperty encoding.board ∧ encoding.board.card ≤ 42*encoding.bonus := by
  obtain ⟨encoding, property, cap, _, _⟩ :=
    code_clique_gap_encodings_with_total boardProperty holds n k h hTwo
  exact ⟨encoding, property, cap⟩

/-- A fixed logarithmic-girth board decides any clique slice with a constant
relative score gap after Boolean preprocessing. -/
theorem code_clique_gap_encodings (n : ℕ) (k : Fin (n+1)) (h : ℕ) (hTwo : 2≤h) :
    Nonempty (CliqueGapEncoding k h (2^h*encodingRows.eval n) (encodingGates.eval n)) := by
  obtain ⟨encoding, _⟩ :=
    code_clique_gap_encodings_with (fun _ => True) (fun _ _ _ => trivial) n k h hTwo
  exact ⟨encoding⟩

/-- Constant-fraction additive approximation on the prescribed boards is
equivalent to polynomial-size Boolean circuits for all languages in NP. -/
theorem np_subset_pPoly_iff_linear_error_optimizers :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, OneTwoLinearErrorOptimizers p := by
  refine ⟨linear_error_optimizers_of_np_subset_pPoly, ?_⟩
  rintro ⟨p, optimizes⟩
  obtain ⟨b, fixed⟩ := clique_fixed_size_of_oneTwo_linear_optimizers optimizes
    encodingRows encodingGates code_clique_gap_encodings
  apply PEqualNP.ResolutionCover.ClassBridge.np_subset_pPoly_of_npHard L032.2
  exact ksat3_in_PPoly_of_clique_slices fixed rawEdgeSlice polynomial_rawEdgeSlice
    (fun n x => edgeMaskAtWidth_correct (List.ofFn x) n List.length_ofFn)

theorem p_ne_np_of_no_linear_error_optimizers
    (absent : ∀ p : Polynomial ℕ, ¬ OneTwoLinearErrorOptimizers p) : P ≠ NP := by
  intro equal
  have inclusion : NP ⊆ PPoly := equal ▸ PEqualNP.CircuitLowerBounds.L006
  obtain ⟨p, opt⟩ := np_subset_pPoly_iff_linear_error_optimizers.mp inclusion
  exact absent p opt

end PEqualNP.ResolutionCover.RationalSimulation
