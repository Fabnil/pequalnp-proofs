import ConstantErrorTransfer
import RepeatedCodeAgreement
import CodeCliqueCNF
import OccurrenceModes
import TightCodeBoardCap
import OccurrenceSparePorts
import MinPlusZeroTest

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

abbrev CodeMark (c R : ℕ) := Fin c × (Fin R × Bool)

noncomputable def codedProbe {V : Type} {c R : ℕ} (wires : V → Bool ⊕ (CodeMark c R × Bool))
    (z : CodeMark c R → Bool) : V → ℝ :=
  oneTwoProbe wires (fun p => z p.1 == p.2)

def codeAgreement {c R : ℕ} (y : Fin c → Bool) (z : CodeMark c R → Bool) : ℕ :=
  (Finset.univ.filter (fun i : CodeMark c R => y i.1 = z i)).card

theorem codeAgreement_self {c R : ℕ} (y : Fin c → Bool) :
    codeAgreement (R := R) y (fun i => y i.1) = Fintype.card (CodeMark c R) := by
  simp [codeAgreement]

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
    (k : Fin (n+1)) (A : Fin c → Edge n → Bool) (z : Marked k A → Bool)
    (flags : ↥(occurrenceBoard hs K (formula k A)) → Bool)
    (valid : Satisfies flags (perfectCNF (occurrenceBoard hs K (formula k A)))) :
    weightedScore (codedProbe (occurrenceWires hs K (formula k A) (mark k A)) z) (point flags) =
      (occurrenceCoverSize s (formula k A):ℝ) + (s:ℝ)*
        (codeAgreement (encodeOn A (raw (fun j => flags (tap hs K (formula k A) j)))) z : ℝ) := by
  let Y := fun j => flags (tap hs K (formula k A) j)
  have model := source_model_of_perfect hs K k A flags valid
  have observed (i : Marked k A) :
      flags (tap hs K (formula k A) (owner (formula k A) (mark k A i))) =
        encodeOn A (raw Y) i.1 := by
    rw [owner_mark k A i]
    exact (model_code k A model i.1).trans (congrFun (code_eq_encoder A (raw Y)) _)
  have score := occurrence_agreement_score hs K (formula k A) (source_satisfiable k A)
    (mark k A) z flags valid
  simpa only [observed, Y, codeAgreement, codedProbe] using score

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
    have score := code_score hs K k A (fun i => encodeOn A x i.1) flags valid
    rw [same, raw_eq_of_pinned k A model, codeAgreement_self] at score
    exact le_of_eq (by simpa only [codedProbe, Nat.cast_mul] using score.symm)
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
    change weightedScore (codedProbe (occurrenceWires hs K (formula k A) (mark k A))
      (fun i => encodeOn A x i.1)) (point flags) ≤ _
    rw [code_score hs K k A (fun i => encodeOn A x i.1) flags valid]
    change (occurrenceCoverSize s (formula k A):ℝ)+(s:ℝ)*equal ≤ _
    push_cast
    linarith only [real]

private abbrev codeWidth (n : ℕ) := codeLength (Fintype.card (Edge n))

private structure CodeBoardData {n : ℕ} (k : Fin (n+1)) (h : ℕ) where
  A : Fin (codeWidth n) → Edge n → Bool
  s : ℕ
  hs : 0 < s
  K : Switch h s
  c_ge : 8 ≤ codeWidth n
  apart : ∀ x y : Edge n → Bool, x ≠ y → codeWidth n ≤ 4*distance (encodeOn A x) (encodeOn A y)
  rows : (occurrenceBoard hs K (formula k A)).card ≤ 2^h*encodingRows.eval n
  row_bonus : (occurrenceBoard hs K (formula k A)).card ≤ 42*(s*Fintype.card (Marked k A))
  bonus_ge : 4 ≤ s*Fintype.card (Marked k A)
  preprocessing : Cmp (Edge n) (Marked k A × Bool) (encodingGates.eval n)
    (fun x p => encodeOn A x p.1.1 == p.2)
  gap : OneTwoQuarterGap (occurrenceBoard hs K (formula k A))
    (occurrenceWires hs K (formula k A) (mark k A))
    (fun x (p : Marked k A × Bool) => encodeOn A x p.1.1 == p.2)
    (cliqueDecision k) (occurrenceCoverSize s (formula k A)) (s*Fintype.card (Marked k A))

private theorem code_board_data (n : ℕ) (k : Fin (n+1)) (h : ℕ) (hTwo : 2≤h) :
    Nonempty (CodeBoardData k h) := by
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
  exact ⟨{
    A := A
    s := s
    hs := hs
    K := K
    c_ge := cEight
    apart := apart
    rows := rowCap
    row_bonus := code_occurrence_board_cap hTwo hs K k A cEight
    bonus_ge := bonusLarge
    preprocessing := computation.mono cost
    gap := gap }⟩

/-- The fixed-board construction bounds the row count and has constant total probe weight. -/
theorem code_clique_gap_encodings_with_total (boardProperty : Finset Triple → Prop)
    (holds : ∀ {v m h s : ℕ} {len : Fin m → ℕ} (hs : 0<s) (K : Switch h s)
      (F : PEqualNP.SparseTriples.Formula v m len), boardProperty (occurrenceBoard hs K F))
    (n : ℕ) (k : Fin (n+1)) (h : ℕ) (hTwo : 2≤h) :
    ∃ encoding : CliqueGapEncoding k h (2^h*encodingRows.eval n) (encodingGates.eval n),
      boardProperty encoding.board ∧ encoding.board.card ≤ 42*encoding.bonus ∧
      4 ≤ encoding.bonus ∧ ∀ x, (∑ t, oneTwoProbe encoding.wires (encoding.prepare x) t) =
        ((encoding.board.card + encoding.bonus : ℕ) : ℝ) := by
  obtain ⟨D⟩ := code_board_data n k h hTwo
  let F := formula k D.A
  let B := occurrenceBoard D.hs D.K F
  let M := Fintype.card (Marked k D.A)
  have geometry := occurrence_board_geometry D.hs D.K F
  refine ⟨{
    Ports := Marked k D.A × Bool
    board := B
    wires := occurrenceWires D.hs D.K F (mark k D.A)
    prepare := fun x p => encodeOn D.A x p.1.1 == p.2
    q := occurrenceCoverSize D.s F
    bonus := D.s*M
    rows := D.rows
    girth := geometry.1
    degree := geometry.2.1
    possible := occurrence_board_satisfiable D.hs D.K F (source_satisfiable k D.A)
    preprocessing := D.preprocessing
    gap := D.gap }, holds D.hs D.K F, D.row_bonus, D.bonus_ge, ?_⟩
  intro x
  simpa only [B, M, Nat.cast_add, Nat.cast_mul] using
    occurrence_probe_total D.hs D.K F (mark k D.A) (fun i : Marked k D.A => encodeOn D.A x i.1)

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

/-- A fixed board in which every graph word can be read from a perfect cover. -/
structure SingletonCodeBoard (n h : ℕ) where
  c : ℕ
  R : ℕ
  s : ℕ
  q : ℕ
  bonus : ℕ
  enc : (Edge n → Bool) → Fin c → Bool
  board : Finset Triple
  wires : ↥board → Bool ⊕ (CodeMark c R × Bool)
  rows : board.card ≤ 2^h*encodingRows.eval n
  row_bonus : board.card ≤ 42*bonus
  girth : PEqualNP.Outside.L_meta_61145.NoShort h board
  degree : ∀ i j, (degreeFiber board i j).card ≤ 3
  possible : Satisfiable (perfectCNF board)
  c_ge : 8 ≤ c
  copies_ge : n ≤ R
  switch_pos : 0 < s
  base_le : q ≤ board.card
  bonus_le : bonus ≤ board.card
  bonus_ge : 4 ≤ bonus
  bonus_eq : bonus = s*Fintype.card (CodeMark c R)
  apart : ∀ x y, x ≠ y → c ≤ 4*distance (enc x) (enc y)
  probe_total : ∀ z, (∑ t, codedProbe wires z t) = ((board.card + bonus : ℕ) : ℝ)
  diagonal : ∀ x, ∃ flags, Satisfies flags (perfectCNF board) ∧
    weightedScore (codedProbe wires (fun i => enc x i.1)) (point flags) = (q:ℝ) + bonus
  score_of_cover : ∀ flags, Satisfies flags (perfectCNF board) → ∃ y : Edge n → Bool,
    ∀ z, weightedScore (codedProbe wires z) (point flags) = (q:ℝ) + (s:ℝ)*codeAgreement (enc y) z

private theorem exists_one_clique (n : ℕ) (nPos : 0<n) (x : Edge n → Bool) :
    ∃ S : Fin n → Bool, PEqualNP.MonotoneMatching.IsClique (⟨1, by omega⟩ : Fin (n+1)) x S := by
  let v : Fin n := ⟨0,nPos⟩
  let S (i : Fin n) : Bool := decide (i=v)
  have hit (i : Fin n) : S i = true ↔ i=v := by simp [S]
  have selected : PEqualNP.MonotoneMatching.Selected S = {v} := by
    ext i
    simp [PEqualNP.MonotoneMatching.Selected, hit]
  refine ⟨S, ⟨?_, ?_⟩⟩
  · simp [selected]
  · intro e h₁ h₂
    exact (ne_of_lt e.property (((hit e.val.1).mp h₁).trans ((hit e.val.2).mp h₂).symm)).elim

private theorem copies_ge_vertices {n c : ℕ} (k : Fin (n+1)) (A : Fin c → Edge n → Bool) :
    n ≤ copies k A := by
  have injective : Function.Injective (selectVar (n:=n) (c:=c)) := by
    intro i j same
    simpa only [selectVar, Sum.inr.injEq, Sum.inl.injEq] using same
  have count : n ≤ vars n c := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ injective
  exact count.trans (by unfold copies; omega)

/-- The singleton-clique specialization supports arbitrary marked probe words. -/
theorem singleton_code_board_with (boardProperty : Finset Triple → Prop)
    (holds : ∀ {v m h s : ℕ} {len : Fin m → ℕ} (hs : 0<s) (K : Switch h s)
      (F : PEqualNP.SparseTriples.Formula v m len), boardProperty (occurrenceBoard hs K F))
    (n h : ℕ) (nPos : 0<n) (hTwo : 2≤h) : ∃ E : SingletonCodeBoard n h, boardProperty E.board := by
  let k : Fin (n+1) := ⟨1,by omega⟩
  obtain ⟨D⟩ := code_board_data n k h hTwo
  let F := formula k D.A
  let B := occurrenceBoard D.hs D.K F
  let M := Fintype.card (Marked k D.A)
  have geometry := occurrence_board_geometry D.hs D.K F
  refine ⟨{
    c := codeWidth n
    R := copies k D.A
    s := D.s
    q := occurrenceCoverSize D.s F
    bonus := D.s*M
    enc := encodeOn D.A
    board := B
    wires := occurrenceWires D.hs D.K F (mark k D.A)
    rows := D.rows
    row_bonus := D.row_bonus
    girth := geometry.1
    degree := geometry.2.1
    possible := occurrence_board_satisfiable D.hs D.K F (source_satisfiable k D.A)
    c_ge := D.c_ge
    copies_ge := copies_ge_vertices k D.A
    switch_pos := D.hs
    base_le := D.gap.base_le
    bonus_le := D.gap.bonus_le
    bonus_ge := D.bonus_ge
    bonus_eq := rfl
    apart := D.apart
    probe_total := ?_
    diagonal := ?_
    score_of_cover := ?_ }, holds D.hs D.K F⟩
  · intro z
    simpa only [B, M, Nat.cast_add, Nat.cast_mul, codedProbe] using
      occurrence_probe_total D.hs D.K F (mark k D.A) z
  · intro x
    obtain ⟨Y, model⟩ := (accepts_iff_clique k D.A x).mpr (exists_one_clique n nPos x)
    have source := (source_satisfies F Y).mpr model.2
    obtain ⟨flags, valid, read⟩ := source_lifts_perfect D.hs D.K F Y source
    refine ⟨flags, valid, ?_⟩
    have same : (fun j => flags (tap D.hs D.K F j)) = Y := funext read
    have score := code_score D.hs D.K k D.A (fun i => encodeOn D.A x i.1) flags valid
    change (fun j => flags (tap D.hs D.K (formula k D.A) j)) = Y at same
    rw [same, raw_eq_of_pinned k D.A model, codeAgreement_self] at score
    simpa only [M, Nat.cast_mul] using score
  · intro flags valid
    refine ⟨raw (fun j => flags (tap D.hs D.K F j)), ?_⟩
    intro z
    exact code_score D.hs D.K k D.A z flags valid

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

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open PEqualNP.Outside.L_meta_61145 (Switch switch_exists)
open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.PaddedClique.CodeCliqueCNF
open PEqualNP.PaddedClique.DistanceCode
open PEqualNP.SparseTriples (slots)
open PerfectCover BinaryWeights Polytope
open scoped BigOperators

noncomputable def strongEncodingRows : Polynomial ℕ :=
  Polynomial.C (320 * 90 * 2049^2) * (Polynomial.X + 1)^6

noncomputable def strongEncodingGates : Polynomial ℕ := 14336 * (Polynomial.X + 1)^4

private theorem strong_repeated_agreement_le {m : ℕ} {J : Type} [Fintype J]
    (x y : Fin m → Bool) (apart : 31 * m < 64 * distance x y) :
    64 * (Finset.univ.filter (fun i : Fin m × J => x i.1 = y i.1)).card ≤
      33 * Fintype.card (Fin m × J) := by
  classical
  let agreement := (Finset.univ : Finset (Fin m)).filter (fun i => x i = y i)
  have partition : agreement.card + distance x y = m := by
    simpa [agreement, distance] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun i => x i = y i)
  have fraction : 64 * agreement.card ≤ 33 * m := by omega
  have mask : Finset.univ.filter (fun i : Fin m × J => x i.1 = y i.1) =
      agreement.product Finset.univ := by
    ext i
    simp [agreement]
  have count : (agreement.product (Finset.univ : Finset J)).card =
      agreement.card * (Finset.univ : Finset J).card := Finset.card_product _ _
  rw [mask, count, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (Fintype.card J) fraction

private theorem strong_code_gap_no {n c h s : ℕ} (hs : 0 < s) (K : Switch h s)
    (k : Fin (n+1)) (A : Fin c → Edge n → Bool)
    (apart : ∀ x y : Edge n → Bool, x ≠ y → 31 * c < 64 * distance (encodeOn A x) (encodeOn A y))
    (x : Edge n → Bool) (no : cliqueDecision k x = false)
    (flags : ↥(occurrenceBoard hs K (formula k A)) → Bool)
    (valid : Satisfies flags (perfectCNF (occurrenceBoard hs K (formula k A)))) :
    weightedScore (codedProbe (occurrenceWires hs K (formula k A) (mark k A))
      (fun i => encodeOn A x i.1)) (point flags) ≤
      (occurrenceCoverSize s (formula k A) : ℝ) + 33 * ((s * Fintype.card (Marked k A) : ℕ) : ℝ) / 64 := by
  let Y := fun j => flags (tap hs K (formula k A) j)
  have model := source_model_of_perfect hs K k A flags valid
  have different : raw Y ≠ x := by
    intro equal
    have accepted : cliqueDecision k x = true := (cliqueDecision_true k x).mpr
      ⟨selection Y, equal ▸ model_clique k A model⟩
    rw [no] at accepted
    contradiction
  let hits := (Finset.univ.filter (fun i : Marked k A =>
    encodeOn A (raw Y) i.1 = encodeOn A x i.1)).card
  have fraction : 64 * hits ≤ 33 * Fintype.card (Marked k A) :=
    strong_repeated_agreement_le (J := Fin (copies k A) × Bool)
      (encodeOn A (raw Y)) (encodeOn A x) (apart _ _ different)
  have bounded : (64 : ℝ) * (hits : ℝ) ≤ 33 * (Fintype.card (Marked k A) : ℝ) := by
    exact_mod_cast fraction
  have scaled := mul_le_mul_of_nonneg_left bounded (Nat.cast_nonneg (α := ℝ) s)
  rw [code_score hs K k A (fun i => encodeOn A x i.1) flags valid]
  change (occurrenceCoverSize s (formula k A) : ℝ) + (s : ℝ) * (hits : ℝ) ≤ _
  push_cast
  linarith only [scaled]

end PEqualNP.ResolutionCover.RationalSimulation

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_meta_61145 (Switch switch_exists)
open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.PaddedClique.CodeCliqueCNF
open PEqualNP.PaddedClique.DistanceCode
open PEqualNP.SparseTriples (slots)
open PerfectCover BinaryWeights Polytope
open scoped BigOperators

/-- A longer binary code improves the missed bonus to `31/64` while the
    original board still has at most forty rows per unit of bonus. -/
theorem strong_code_clique_gap_encodings_with_total (boardProperty : Finset Triple → Prop)
    (holds : ∀ {v m h s : ℕ} {len : Fin m → ℕ} (hs : 0<s) (K : Switch h s)
      (F : PEqualNP.SparseTriples.Formula v m len), boardProperty (occurrenceBoard hs K F))
    (n : ℕ) (k : Fin (n+1)) (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ E : CliqueGapEncoding k h (2^h * strongEncodingRows.eval n) (strongEncodingGates.eval n),
      boardProperty E.board ∧ E.board.card ≤ 40 * E.bonus ∧ 4 ≤ E.bonus ∧
      (∀ x, (∑ t, oneTwoProbe E.wires (E.prepare x) t) = ((E.board.card + E.bonus : ℕ) : ℝ)) ∧
      ∀ x, cliqueDecision k x = false → ∀ flags, Satisfies flags (perfectCNF E.board) →
        weightedScore (oneTwoProbe E.wires (E.prepare x)) (point flags) ≤
          (E.q : ℝ) + 33 * (E.bonus : ℝ) / 64 := by
  obtain ⟨A, calculator, apart⟩ := exists_strong_uniform_encoder_on (Edge n)
  obtain ⟨s, hs, switchCap, ⟨K⟩⟩ := switch_exists h hTwo
  let e := Fintype.card (Edge n) + 1
  let c := strongCodeLength (Fintype.card (Edge n))
  let F := formula k A
  let B := occurrenceBoard hs K F
  let M := Fintype.card (Marked k A)
  have cTwenty : 20 ≤ c := by dsimp [c, strongCodeLength]; omega
  have cPos : 0 < c := by omega
  have cCap : c + 1 ≤ 2049 * (n+1)^2 := by
    have cap := edge_card_succ_le n
    have pos : 1 ≤ (n+1)^2 := Nat.pow_pos (Nat.succ_pos n)
    dsimp [c, strongCodeLength]
    omega
  have markCap : M ≤ 90 * 2049^2 * (n+1)^6 := calc
    _ ≤ slots (vars n c) (lengths k A) := mark_card_le_slots k A
    _ ≤ 90 * (c+1)^2 * (n+1)^2 := slots_polynomial k A
    _ ≤ 90 * (2049*(n+1)^2)^2 * (n+1)^2 := by gcongr
    _ = _ := by ring
  have tight : B.card ≤ 40 * (s*M) := code_occurrence_board_cap_forty hTwo hs K k A cTwenty
  have rowCap : B.card ≤ 2^h * strongEncodingRows.eval n := calc
    _ ≤ 40 * (s*M) := tight
    _ ≤ 40 * ((8*2^h) * (90*2049^2*(n+1)^6)) := by gcongr
    _ = _ := by
      simp [strongEncodingRows, Polynomial.eval_mul, Polynomial.eval_pow]
      ring
  have positiveCopies : 1 ≤ copies k A := copies_pos k A
  have markLarge : 20 ≤ M := calc
    _ ≤ c := cTwenty
    _ ≤ c * (copies k A * 2) := by
      simpa only [mul_one] using Nat.mul_le_mul_left c (show 1 ≤ copies k A * 2 by omega)
    _ = _ := by
      simp only [M, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, c]
  have bonusLarge : 4 ≤ s*M := (by decide : 4 ≤ 1*20).trans (Nat.mul_le_mul hs markLarge)
  have weaker (x y : Edge n → Bool) (different : x ≠ y) :
      c ≤ 4 * distance (encodeOn A x) (encodeOn A y) := by
    have h := apart x y different
    change 31*c < 64*distance (encodeOn A x) (encodeOn A y) at h
    omega
  have eCap : e ≤ (n+1)^2 := edge_card_succ_le n
  have ePos : 1 ≤ e := by simp [e]
  have eSq : e ≤ e^2 := by
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left e ePos
  have gateCap : 10240 * e^2 + 2*c ≤ strongEncodingGates.eval n := calc
    _ = 10240 * e^2 + 4096*e := by dsimp [c, e, strongCodeLength]; ring
    _ ≤ 10240 * e^2 + 4096*e^2 := by gcongr
    _ ≤ 10240 * ((n+1)^2)^2 + 4096*((n+1)^2)^2 := by gcongr
    _ = _ := by
      simp [strongEncodingGates, Polynomial.eval_mul, Polynomial.eval_pow]
      ring
  let E : CliqueGapEncoding k h (2^h*strongEncodingRows.eval n) (strongEncodingGates.eval n) := {
    Ports := Marked k A × Bool
    board := B
    wires := occurrenceWires hs K F (mark k A)
    prepare := fun x p => encodeOn A x p.1.1 == p.2
    q := occurrenceCoverSize s F
    bonus := s*M
    rows := rowCap
    girth := (occurrence_board_geometry hs K F).1
    degree := (occurrence_board_geometry hs K F).2.1
    possible := occurrence_board_satisfiable hs K F (source_satisfiable k A)
    preprocessing := (cmp_polarized_code calculator (fun i : Marked k A => i.1)).mono gateCap
    gap := code_quarter_gap hs K k A cPos weaker }
  refine ⟨E, holds hs K F, tight, bonusLarge, ?_, ?_⟩
  · intro x
    simpa only [E, B, M, Nat.cast_add, Nat.cast_mul] using
      occurrence_probe_total hs K F (mark k A) (fun i : Marked k A => encodeOn A x i.1)
  · dsimp only [E]
    exact strong_code_gap_no hs K k A apart

end PEqualNP.ResolutionCover.RationalSimulation

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.Outside.L_lib_823
open PEqualNP.Outside.L_meta_61145 (NoShort Switch)
open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.MonotoneMatching (Edge)
open PEqualNP.SparseTriples (Formula Slot)
open PEqualNP.PaddedClique.CodeCliqueCNF
open PEqualNP.PaddedClique.DistanceCode (encodeOn)
open ConnectedGap (HasSpareComponents occurrence_has_spare_components)
open PerfectCover BinaryWeights Polytope
open scoped BigOperators

private def chargedMask {U V : Type} (wires : V → Bool ⊕ U) (input : U → Bool) (t : V) : Bool :=
  (wires t).elim (fun _ => true) input

private theorem cmp_chargedMask {U V : Type} [Fintype V] (wires : V → Bool ⊕ U) :
    Cmp U V (Fintype.card V) (chargedMask wires) := by
  have localBit (t : V) : Cb U 1 (fun x => chargedMask wires x t) := by
    cases assigned : wires t with
    | inl b => simpa [chargedMask, assigned] using Cb.const (ι := U) true
    | inr u =>
      simpa [chargedMask, assigned] using (Cb.var u).mono (by decide : 0 ≤ 1)
  simpa only [Nat.mul_one] using Cmp.ofBits localBit

private theorem codeAgreement_complement {c R : ℕ} (y : Fin c → Bool) (z : CodeMark c R → Bool) :
    codeAgreement y z + codeAgreement y (fun i => !(z i)) = Fintype.card (CodeMark c R) := by
  classical
  let coords : Finset (CodeMark c R) := Finset.univ
  have opposite : coords.filter (fun i => ¬ y i.1 = z i) =
      coords.filter (fun i => y i.1 = !(z i)) := by
    ext i
    cases a : y i.1 <;> cases b : z i <;> simp [a, b]
  have partition := Finset.card_filter_add_card_filter_not (s := coords) (fun i => y i.1 = z i)
  rw [opposite] at partition
  simpa only [codeAgreement, coords, Finset.card_univ] using partition

private theorem occurrence_wires_ne_true {v m h s : ℕ} {len : Fin m → ℕ} {I : Type} [Fintype I]
    (hs : 0 < s) (K : Switch h s) (F : Formula v m len) (locations : I ↪ Slot v len)
    (t : ↥(occurrenceBoard hs K F)) : occurrenceWires hs K F locations t ≠ .inl true := by
  classical
  unfold occurrenceWires
  split <;> simp

private theorem occurrence_baseline {v m h s : ℕ} {len : Fin m → ℕ}
    (hs : 0 < s) (K : Switch h s) (F : Formula v m len) (possible : Satisfiable (sourceCNF F))
    (flags : ↥(occurrenceBoard hs K F) → Bool) (valid : Satisfies flags (perfectCNF (occurrenceBoard hs K F))) :
    weightedScore (fun _ => 1) (point flags) = (occurrenceCoverSize s F : ℝ) := by
  let empty : Empty ↪ Slot v len := ⟨Empty.elim, fun a => a.elim⟩
  let z : Empty → Bool := Empty.elim
  have unmarked (t : ↥(occurrenceBoard hs K F)) : occurrenceWires hs K F empty t = .inl false := by
    unfold occurrenceWires
    split
    · rename_i has
      obtain ⟨⟨i, _⟩, _⟩ := has
      exact i.elim
    · rfl
  have weights : oneTwoProbe (occurrenceWires hs K F empty) (fun p : Empty × Bool => z p.1 == p.2) =
      fun _ => 1 := by
    funext t
    simp [oneTwoProbe, enabled, unmarked, point]
  have score := occurrence_agreement_score hs K F possible empty z flags valid
  rw [weights] at score
  simpa using score

private theorem code_charged_score {n c h s : ℕ} (hs : 0 < s) (K : Switch h s)
    (k : Fin (n+1)) (A : Fin c → Edge n → Bool) (z : Marked k A → Bool)
    (flags : ↥(occurrenceBoard hs K (formula k A)) → Bool)
    (valid : Satisfies flags (perfectCNF (occurrenceBoard hs K (formula k A)))) :
    let wires := occurrenceWires hs K (formula k A) (mark k A)
    weightedScore (MinPlus.zeroCosts (chargedMask wires (fun p => z p.1 == p.2))) (point flags) =
      (occurrenceCoverSize s (formula k A) : ℝ) + (s * Fintype.card (Marked k A) : ℕ) -
        weightedScore (codedProbe wires z) (point flags) := by
  let F := formula k A
  let wires := occurrenceWires hs K F (mark k A)
  change weightedScore (MinPlus.zeroCosts (chargedMask wires (fun p => z p.1 == p.2))) (point flags) = _
  have costs : MinPlus.zeroCosts (chargedMask wires (fun p => z p.1 == p.2)) =
      fun t => codedProbe wires (fun i => !(z i)) t - 1 := by
    funext t
    cases form : wires t with
    | inl b =>
      cases b
      · simp [MinPlus.zeroCosts, chargedMask, codedProbe, oneTwoProbe, enabled, form, point]
      · exact (occurrence_wires_ne_true hs K F (mark k A) t form).elim
    | inr p =>
      rcases p with ⟨i, b⟩
      cases hb : z i <;> cases b <;>
        norm_num [MinPlus.zeroCosts, chargedMask, codedProbe, oneTwoProbe, enabled, form, point, hb]
  have scoreDiff : weightedScore (MinPlus.zeroCosts (chargedMask wires (fun p => z p.1 == p.2))) (point flags) =
      weightedScore (codedProbe wires (fun i => !(z i))) (point flags) - weightedScore (fun _ => 1) (point flags) := by
    rw [costs]
    simp only [weightedScore, sub_mul, Finset.sum_sub_distrib, one_mul]
    rfl
  rw [scoreDiff, occurrence_baseline hs K F (source_satisfiable k A) flags valid]
  change weightedScore (codedProbe (occurrenceWires hs K F (mark k A)) (fun i => !(z i))) (point flags) -
      (occurrenceCoverSize s F : ℝ) =
    (occurrenceCoverSize s F : ℝ) + (s * Fintype.card (Marked k A) : ℕ) -
      weightedScore (codedProbe (occurrenceWires hs K F (mark k A)) z) (point flags)
  rw [code_score hs K k A (fun i => !(z i)) flags valid, code_score hs K k A z flags valid]
  let y := encodeOn A (raw (fun j => flags (tap hs K F j)))
  have counts : (codeAgreement y z : ℝ) + (codeAgreement y (fun i => !(z i)) : ℝ) =
      (Fintype.card (Marked k A) : ℝ) := by
    exact_mod_cast codeAgreement_complement y z
  have scaled := congrArg (fun t : ℝ => (s : ℝ) * t) counts
  rw [mul_add] at scaled
  push_cast
  dsimp [y] at scaled
  linarith only [scaled]

/-- Charge only marked switch rows. A positive graph has a zero-cost cover,
and a negative graph pays for a constant fraction of the source board. -/
theorem exists_clique_charged_code_core (n : ℕ) (k : Fin (n+1)) (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (allow : (Edge n → Bool) → ↥B → Bool),
      0 < B.card ∧ B.card ≤ 2^h * encodingRows.eval n ∧ NoShort h B ∧ HasSpareComponents B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Cmp (Edge n) ↥B (encodingGates.eval n + B.card) allow ∧
      (∀ X, cliqueDecision k X = true → ∃ flags, Satisfies flags (perfectCNF B) ∧
        weightedScore (MinPlus.zeroCosts (allow X)) (point flags) = 0) ∧
      ∀ X, cliqueDecision k X = false → ∀ flags, Satisfies flags (perfectCNF B) →
        (B.card : ℝ) / 168 ≤ weightedScore (MinPlus.zeroCosts (allow X)) (point flags) := by
  obtain ⟨D⟩ := code_board_data n k h hTwo
  let F := formula k D.A
  let B := occurrenceBoard D.hs D.K F
  let wires := occurrenceWires D.hs D.K F (mark k D.A)
  let prepare (X : Edge n → Bool) (p : Marked k D.A × Bool) := encodeOn D.A X p.1.1 == p.2
  let allow (X : Edge n → Bool) := chargedMask wires (prepare X)
  have geometry := occurrence_board_geometry D.hs D.K F
  have compiled : Cmp (Edge n) ↥B (encodingGates.eval n + B.card) allow := by
    simpa only [Fintype.card_coe] using Cmp.comp D.preprocessing (cmp_chargedMask wires)
  have score (X : Edge n → Bool) (flags : ↥B → Bool) (valid : Satisfies flags (perfectCNF B)) :
      weightedScore (MinPlus.zeroCosts (allow X)) (point flags) =
        (occurrenceCoverSize D.s F : ℝ) + (D.s * Fintype.card (Marked k D.A) : ℕ) -
          weightedScore (oneTwoProbe wires (prepare X)) (point flags) :=
    code_charged_score D.hs D.K k D.A (fun i => encodeOn D.A X i.1) flags valid
  refine ⟨B, allow, D.gap.nonzero.trans_le D.gap.bonus_le, D.rows, geometry.1,
    occurrence_has_spare_components D.hs D.K F, geometry.2.1,
    occurrence_board_satisfiable D.hs D.K F (source_satisfiable k D.A), compiled, ?_, ?_⟩
  · intro X yes
    obtain ⟨flags, valid, lower⟩ := D.gap.yes X yes
    refine ⟨flags, valid, le_antisymm ?_ ?_⟩
    · rw [score X flags valid]
      exact sub_nonpos.mpr lower
    · unfold weightedScore
      apply Finset.sum_nonneg
      intro t _
      apply mul_nonneg
      · cases bit : allow X t <;> simp [MinPlus.zeroCosts, bit]
      · cases bit : flags t <;> simp [point, bit]
  · intro X no flags valid
    have upper := D.gap.no X no flags valid
    change weightedScore (oneTwoProbe wires (prepare X)) (point flags) ≤
      (occurrenceCoverSize D.s F : ℝ) + 3 * ((D.s * Fintype.card (Marked k D.A) : ℕ) : ℝ) / 4 at upper
    have rowCap : (B.card : ℝ) ≤ 42 * ((D.s * Fintype.card (Marked k D.A) : ℕ) : ℝ) := by
      exact_mod_cast D.row_bonus
    rw [score X flags valid]
    linarith only [upper, rowCap]

end PEqualNP.ResolutionCover.RationalSimulation
