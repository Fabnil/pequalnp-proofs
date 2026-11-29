import ApproximateScaledMaxPlusMatching

/-!
# Additive approximation on binary perfect 3DM costs

The existing sparse cover has two distinct rows for the two modes of each
variable. Every perfect cover selects exactly one row in each such pair. Reading
the true modes of the correlation variables recovers the correlation polytope.
The complementary modes allow each shifted correlation inequality to be tested
using a binary objective.

For a circuit with a flow attaining each perfect matching mask at intercept at
least −γ, a binary additive error ε gives a relaxation with 2a+4n²+2 inequalities
and correlation slack at least −(9ε+3γ). Nonnegative constant gates suffice for
γ = 0. The shifted correlation formulation lower bound is an explicit hypothesis
of the Lean transfer and is supplied by Braun, Fiorini, Pokutta and Steurer,
Approximation Limits of Linear Programs, Theorem 6.
-/
namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.Outside.L_meta_61145
  (Switch BoardValid all_covers concreteCover diagonal readBoard IsActive)
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand)
open PEqualNP.SparseTriples (Formula cycleTrip)
open PEqualNP.SparseDegree (count width enum E menu fromIndex old_iff mem_fromIndex)

variable {v m h s : Nat} {len : Fin m → Nat}

private noncomputable def modeIndex (F : Formula v m len) (p : Fin v × Bool) :
    Fin (count ∅ F) :=
  (enum ∅ F).symm ⟨cycleTrip F (.inl p.1) p.2,
    PEqualNP.SparseTriples.mem_board.mpr (Or.inl ⟨.inl p.1, p.2, rfl⟩)⟩

private theorem modeIndex_value (F : Formula v m len) (p : Fin v × Bool) :
    (enum ∅ F (modeIndex F p)).val = cycleTrip F (.inl p.1) p.2 := by
  simp [modeIndex]

private noncomputable def modeDiagonal (F : Formula v m len) (p : Fin v × Bool) : Triple :=
  diagonal (width v len) (modeIndex F p)

private theorem modeDiagonal_kept (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (p : Fin v × Bool) : modeDiagonal F p ∈ trimBoard (coverBoard hs S F) (coverDemand s F) := by
  refine mem_trimBoard.mpr ⟨?_, fun i => Or.inr ?_⟩
  · exact Finset.mem_map.mpr ⟨Sum.inr (modeIndex F p), Finset.mem_univ _, rfl⟩
  · change width v len ≤ width v len + (modeIndex F p).val ∧
      width v len + (modeIndex F p).val < width v len + 3*s*count ∅ F
    have cap : count ∅ F ≤ 3*s*count ∅ F := by
      simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right (count ∅ F) (show 1 ≤ 3*s by omega)
    have valid := (modeIndex F p).isLt
    omega

/-- The two diagonal coordinates recording the alternative modes of each variable. -/
noncomputable def modeTap (hs : 0 < s) (S : Switch h s) (F : Formula v m len) :
    (Fin v × Bool) ↪ ↥(trimBoard (coverBoard hs S F) (coverDemand s F)) where
  toFun p := ⟨modeDiagonal F p, modeDiagonal_kept hs S F p⟩
  inj' := by
    intro p q same
    have eq : modeDiagonal F p = modeDiagonal F q := congrArg Subtype.val same
    have label := congrFun eq (0 : Fin 3)
    change width v len + (modeIndex F p).val = width v len + (modeIndex F q).val at label
    have indices : modeIndex F p = modeIndex F q := Fin.ext (Nat.add_left_cancel label)
    have rows := congrArg (fun r => (enum ∅ F r).val) indices
    rw [modeIndex_value, modeIndex_value] at rows
    have slots : p.1 = q.1 := by
      simpa [cycleTrip] using
        congrArg (fun t : PEqualNP.SparseTriples.Triple v len => t.1) rows
    have modes : (!p.2) = (!q.2) :=
      congrArg (fun t : PEqualNP.SparseTriples.Triple v len => t.2.2.2) rows
    exact Prod.ext slots (by simpa using congrArg Bool.not modes)

theorem modeTap_true (hs : 0 < s) (S : Switch h s) (F : Formula v m len) (i : Fin v) :
    modeTap hs S F (i, true) = tap hs S F i := rfl

private theorem modeDiagonal_read (F : Formula v m len) (W : Finset Triple) (p : Fin v × Bool) :
    modeDiagonal F p ∈ W ↔ cycleTrip F (.inl p.1) p.2 ∈
      fromIndex ∅ F (readBoard (width v len) (count ∅ F) W) := by
  rw [mem_fromIndex]
  constructor
  · intro hit
    exact ⟨modeIndex F p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩, modeIndex_value F p⟩
  · rintro ⟨r, hr, same⟩
    have eq : r = modeIndex F p := (enum ∅ F).injective
      (Subtype.ext (same.trans (modeIndex_value F p).symm))
    subst r
    exact (Finset.mem_filter.mp hr).2

private theorem recover_mode_flags (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (sat : Satisfiable (sourceCNF F))
    (flags : ↥(trimBoard (coverBoard hs S F) (coverDemand s F)) → Bool)
    (valid : Satisfies flags (perfectCNF (trimBoard (coverBoard hs S F) (coverDemand s F)))) :
    ∃ R : Finset (PEqualNP.SparseTriples.Triple v len),
      PEqualNP.SparseTriples.Covers (fun _ : Fin v => false) R ∧
      R ⊆ PEqualNP.SparseTriples.Board ∅ F ∧
      ∀ p : Fin v × Bool, flags (modeTap hs S F p) = true ↔ cycleTrip F (.inl p.1) p.2 ∈ R := by
  classical
  let P := trimBoard (coverBoard hs S F) (coverDemand s F)
  let W : Finset Triple := (Finset.univ.filter (fun t : ↥P => flags t = true)).image Subtype.val
  have belongs (t : ↥P) : t.val ∈ W ↔ flags t = true := by
    constructor
    · intro hit
      obtain ⟨r, hr, eq⟩ := Finset.mem_image.mp hit
      have same : r = t := Subtype.ext eq
      exact same ▸ (Finset.mem_filter.mp hr).2
    · intro active
      exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, active⟩, rfl⟩
  have sub : W ⊆ coverBoard hs S F := by
    intro t hit
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hit
    exact trim_subset _ _ r.property
  have board_valid : BoardValid (3*s*count ∅ F) (menu (len := len) (fun _ : Fin v => false)) W := by
    intro i j
    have exact_count := (satisfies_cover_iff flags (matchingFiber P) (incident P)).mp valid (i, j)
    have compare :
        @Finset.filter Triple (fun t => t i = j) (fun _ => Classical.propDecidable _) W =
          ((matchingFiber P (i, j)).filter (fun t => flags t = true)).image Subtype.val := by
      ext t
      have rawMem : t ∈ @Finset.filter Triple (fun t => t i = j)
          (fun _ => Classical.propDecidable _) W ↔ t ∈ W ∧ t i = j := by
        simp only [Finset.mem_filter]
      refine rawMem.trans ?_
      constructor
      · rintro ⟨hit, label⟩
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hit
        exact Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨mem_matchingFiber.mpr label, (belongs r).mp hit⟩, rfl⟩
      · intro chosenRow
        obtain ⟨r, hit, rfl⟩ := Finset.mem_image.mp chosenRow
        obtain ⟨fiber, chosen⟩ := Finset.mem_filter.mp hit
        exact ⟨(belongs r).mpr chosen, mem_matchingFiber.mp fiber⟩
    rw [compare, Finset.card_image_of_injective _ Subtype.val_injective]
    have full : incident P (i,j) ↔
        IsActive (3*s*count ∅ F) (menu (len := len) (fun _ : Fin v => false)) i j :=
      trim_full_of_source_sat hs S F sat (i,j)
    by_cases active : IsActive (3*s*count ∅ F) (menu (len := len) (fun _ : Fin v => false)) i j
    · rw [ite_eq_left (full.mpr active)] at exact_count
      rwa [ite_eq_left active]
    · have absent : ¬ incident P (i,j) := fun hp => active (full.mp hp)
      rw [ite_eq_right absent] at exact_count
      rwa [ite_eq_right active]
  have old := (all_covers (concreteCover (E := E ∅ F) hs S) hs (fun _ => rfl)
    (menu (len := len) (fun _ : Fin v => false))).2 W sub board_valid
  let R := fromIndex ∅ F (readBoard (width v len) (count ∅ F) W)
  refine ⟨R, (old_iff ∅ F (fun _ => false) _).mp old.1, ?_, fun p => ?_⟩
  · intro t hit
    obtain ⟨r, _, rfl⟩ := (mem_fromIndex ∅ F).mp hit
    exact (enum ∅ F r).property
  · exact (belongs (modeTap hs S F p)).symm.trans (modeDiagonal_read F W p)

/-- Each perfect cover selects exactly one of the two modes of a variable. -/
theorem modeTap_complement (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (sat : Satisfiable (sourceCNF F))
    (flags : ↥(trimBoard (coverBoard hs S F) (coverDemand s F)) → Bool)
    (valid : Satisfies flags (perfectCNF (trimBoard (coverBoard hs S F) (coverDemand s F))))
    (i : Fin v) : flags (modeTap hs S F (i, false)) = !(flags (modeTap hs S F (i, true))) := by
  obtain ⟨R, covered, contained, read⟩ := recover_mode_flags hs S F sat flags valid
  have someMode : ∃ b, cycleTrip F (.inl i) b ∈ R := by
    obtain ⟨t, hit, left⟩ := (covered.2.1 (.inl (.inl i))).mp trivial
    rcases PEqualNP.SparseTriples.mem_board.mp (contained hit) with ⟨r, b, rfl⟩ |
      ⟨p, z, y, _, rfl⟩ | ⟨c, x, a, y, _, rfl⟩
    · have same : r = .inl i := Sum.inl.inj left
      exact ⟨b, same ▸ hit⟩
    · simp [PEqualNP.SparseTriples.pinTrip, PEqualNP.SparseTriples.pinPort] at left
    · simp [PEqualNP.SparseTriples.clauseTrip, PEqualNP.SparseTriples.clausePort] at left
  have atLeast : flags (modeTap hs S F (i, false)) = true ∨
      flags (modeTap hs S F (i, true)) = true := by
    obtain ⟨b, hit⟩ := someMode
    cases b
    · exact Or.inl ((read (i, false)).mpr hit)
    · exact Or.inr ((read (i, true)).mpr hit)
  have atMost : flags (modeTap hs S F (i, false)) = true →
      flags (modeTap hs S F (i, true)) = true → False := by
    intro neg pos
    have same := PEqualNP.SparseTriples.separate_left covered
      ((read (i, false)).mp neg) ((read (i, true)).mp pos) rfl
    have conflict := congrArg (fun t : PEqualNP.SparseTriples.Triple v len => t.2.2.2) same
    simp [cycleTrip] at conflict
  cases neg : flags (modeTap hs S F (i, false)) <;>
    cases pos : flags (modeTap hs S F (i, true)) <;> simp_all

end PEqualNP.ResolutionCover.PerfectCover

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.SparseTriples (occurrences budget slots)
open PEqualNP.SparseDegree (count)
open PEqualNP.ResolutionCover.CorrelationTrace
open PEqualNP.ResolutionCover.PerfectCover
open PEqualNP.ResolutionCover.HighGirth
  (coverBoard coverDemand coverBoard_card coverBoard_degree coverBoard_long)
open scoped BigOperators

private theorem paired_trace_occurrences_le (n : Nat) :
    occurrences (ClauseIndex.lengths (indexed n)) ≤ 9*n*n := by
  calc
    _ ≤ ∑ _ : Fin (indexed n).card, 3 :=
      Finset.sum_le_sum fun j _ => (indexed_small n _ (ClauseIndex.row_mem (indexed n) j)).2
    _ = 3*(indexed n).card := by simp [Nat.mul_comm]
    _ ≤ 3*(3*n*n) := Nat.mul_le_mul_left 3 (indexed_card n)
    _ = _ := by ring

set_option maxHeartbeats 950000 in
/-- The correlation coordinates have disjoint complementary pairs of reads on the same board. -/
theorem correlation_paired_polytope_projection (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : ℕ) (t : Pair n × Bool ↪ ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      (∀ flags, Satisfies flags (perfectCNF B) → ∀ j,
        flags (t (j, false)) = !(flags (t (j, true)))) ∧
      readCoordinates (fun j => t (j, true)) '' matchingPolytope B = correlationPolytope n := by
  let F := ClauseIndex.formula (indexed n)
  have vPos : 0 < n+n*n := nPos.trans_le (Nat.le_add_right _ _)
  have positive (j : Fin (indexed n).card) : 0 < ClauseIndex.lengths (indexed n) j :=
    Finset.card_pos.mpr (indexed_small n _ (ClauseIndex.row_mem (indexed n) j)).1
  have sat : Satisfiable (sourceCNF F) := by
    change Satisfiable (sourceCNF (ClauseIndex.formula (indexed n)))
    rw [sourceCNF_indexed]
    exact ⟨indexedExtend (fun _ => false), indexedExtend_satisfies _⟩
  obtain ⟨s, hs, upper, ⟨switch⟩⟩ := switch_exists h hTwo
  let B := coverBoard hs switch F
  let need := coverDemand s F
  let P := trimBoard B need
  let read := tap hs switch F
  let t : Pair n × Bool ↪ ↥P := ⟨fun p => modeTap hs switch F (indexedOutput p.1, p.2), by
    intro p q same
    have coords := (modeTap hs switch F).injective same
    have modes := congrArg (fun z : Fin (n+n*n) × Bool => z.2) coords
    exact Prod.ext (indexedOutput_injective n (congrArg Prod.fst coords)) modes⟩
  have full : ∀ p, incident P p ↔ need p := trim_full_of_source_sat hs switch F sat
  have projected : readCoordinates read '' matchingPolytope P = satPolytope (sourceCNF F) :=
    satPolytope_reads _ _ read (perfect_reads_source hs switch F full)
      (source_lifts_perfect hs switch F)
  have boardSat : Satisfiable (perfectCNF P) := by
    obtain ⟨a, ha⟩ := sat
    obtain ⟨flags, valid, _⟩ := source_lifts_perfect hs switch F a ha
    exact ⟨flags, valid⟩
  let k := budget (n+n*n) (ClauseIndex.lengths (indexed n)) + 3*s*count ∅ F
  have kpos : 0 < k := by
    unfold k budget slots
    omega
  have balanced (i : Fin 3) : (P.image (fun t => t i)).card = k := by
    have same : P.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F positive i
  have minSize : n+n*n ≤ P.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective read (tap_injective hs switch F)
  have switchSize : 6*s+1 ≤ 49*2^h := by
    have hp : 0 < (2:ℕ)^h := by positivity
    omega
  have variablesAndOccurrences : n+n*n+occurrences (ClauseIndex.lengths (indexed n)) ≤ n+10*n*n := by
    calc
      _ ≤ n+n*n+9*n*n := Nat.add_le_add_left (paired_trace_occurrences_le n) _
      _ = _ := by ring
  have size : P.card ≤ 294*2^h*(n+10*n*n) := by
    have raw : count ∅ F ≤ 6*(n+n*n+occurrences (ClauseIndex.lengths (indexed n))) :=
      PEqualNP.SparseTriples.board_card ∅ F
    calc
      P.card ≤ B.card := Finset.card_le_card (trim_subset B need)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs switch F
      _ ≤ (49*2^h)*(6*(n+10*n*n)) :=
        Nat.mul_le_mul switchSize (raw.trans (Nat.mul_le_mul_left 6 variablesAndOccurrences))
      _ = _ := by ring
  refine ⟨P, k, t, minSize, size, noShort_trim (coverBoard_long hs switch F) need, kpos, balanced,
    degree_trim B need (coverBoard_degree hs switch F), boardSat, ?_, ?_⟩
  · intro flags valid j
    exact modeTap_complement hs switch F sat flags valid (indexedOutput j)
  · have taps : (fun j => t (j, true)) = read ∘ @indexedOutput n :=
      funext (fun j => modeTap_true hs switch F (indexedOutput j))
    have compose : readCoordinates (read ∘ @indexedOutput n) '' matchingPolytope P =
        readCoordinates (@indexedOutput n) '' (readCoordinates read '' matchingPolytope P) := by
      rw [Set.image_image]
      rfl
    rw [taps, compose, projected]
    change readCoordinates (@indexedOutput n) '' satPolytope
      (sourceCNF (ClauseIndex.formula (indexed n))) = _
    rw [sourceCNF_indexed]
    exact trace_correlation_projection n

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open scoped BigOperators

variable {n : Nat} {V : Type}

private def tag (bit : Bool) : Pair n ↪ Pair n × Bool :=
  ⟨fun j => (j, bit), fun _ _ h => congrArg Prod.fst h⟩

private theorem disjoint_tags (D O : Finset (Pair n)) :
    Disjoint (D.map (tag true)) (O.map (tag false)) := by
  apply Finset.disjoint_left.mpr
  intro q hD hO
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hD
  obtain ⟨k, _, same⟩ := Finset.mem_map.mp hO
  have wrong : false = true := congrArg Prod.snd same
  cases wrong

private def railSupport (a : Fin n → Bool) : Finset (Pair n × Bool) :=
  ((selectedCoordinates a).diag.map (tag true)) ∪
    ((selectedCoordinates a).offDiag.map (tag false))

/-- Read the positive rail on the selected diagonal and the negative rail on
the selected off-diagonal; every other weight is zero. -/
noncomputable def binaryRailWeight (a : Fin n → Bool) : Pair n × Bool → ℝ :=
  fun j => if j ∈ railSupport a then 1 else 0

/-- Extend the rail weights by zero to the full board. -/
noncomputable def binaryBoardWeight (tap : Pair n × Bool ↪ V) (a : Fin n → Bool) : V → ℝ := by
  classical
  exact fun v => if v ∈ (railSupport a).map tap then 1 else 0

theorem binaryBoardWeight_values (tap : Pair n × Bool ↪ V) (a : Fin n → Bool) (v : V) :
    binaryBoardWeight tap a v = 0 ∨ binaryBoardWeight tap a v = 1 := by
  classical
  by_cases h : v ∈ (railSupport a).map tap <;> simp [binaryBoardWeight, h]

theorem binaryBoardWeight_score [Fintype V] (tap : Pair n × Bool ↪ V)
    (a : Fin n → Bool) (p : V → ℝ) :
    weightedScore (binaryBoardWeight tap a) p =
      weightedScore (binaryRailWeight a) (readCoordinates tap p) := by
  classical
  simp only [weightedScore, binaryBoardWeight, binaryRailWeight, ite_mul, one_mul,
    zero_mul, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_map]
  rfl

def offDiagonalCount (a : Fin n → Bool) : ℕ := (selectedCoordinates a).offDiag.card

theorem binaryRailWeight_score (a : Fin n → Bool) (X : Pair n × Bool → ℝ)
    (complement : ∀ j, X (j, false) + X (j, true) = 1) :
    weightedScore (binaryRailWeight a) X =
      (offDiagonalCount a : ℝ) + 1 - slack a (fun j => X (j, true)) := by
  let A := selectedCoordinates a
  let D := A.diag
  let O := A.offDiag
  let Y : Pair n → ℝ := fun j => X (j, true)
  have score : weightedScore (binaryRailWeight a) X =
      (∑ j ∈ D, Y j) + ∑ j ∈ O, X (j, false) := by
    simp only [weightedScore, binaryRailWeight, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter, Finset.filter_univ_mem]
    change (∑ j ∈ D.map (tag true) ∪ O.map (tag false), X j) = _
    rw [Finset.sum_union (disjoint_tags D O), Finset.sum_map, Finset.sum_map]
    rfl
  have off : (∑ j ∈ O, X (j, false)) = (O.card : ℝ) - ∑ j ∈ O, Y j := by
    calc
      _ = ∑ j ∈ O, (1 - Y j) := Finset.sum_congr rfl fun j _ => by
        change X (j, false) = 1 - X (j, true)
        linarith [complement j]
      _ = _ := by simp [Finset.sum_sub_distrib]
  have diag : (∑ j ∈ D, Y j) = ∑ i ∈ A, Y (i, i) := by
    change (∑ j ∈ A.diag, Y j) = _
    rw [Finset.sum_diag]
  have square : (∑ j ∈ D, Y j) + (∑ j ∈ O, Y j) = ∑ i ∈ A, ∑ j ∈ A, Y (i, j) := by
    change (∑ j ∈ A.diag, Y j) + (∑ j ∈ A.offDiag, Y j) = _
    rw [← Finset.sum_union (Finset.disjoint_diag_offDiag A), Finset.diag_union_offDiag,
      Finset.sum_product]
  have slack_eq : slack a Y =
      1 - 2 * (∑ i ∈ A, Y (i, i)) + ∑ i ∈ A, ∑ j ∈ A, Y (i, j) := rfl
  change weightedScore (binaryRailWeight a) X = (O.card : ℝ) + 1 - slack a Y
  rw [score, off, slack_eq, ← diag, ← square]
  ring

theorem weightedScore_binary_lipschitz [Fintype V] (w x y : V → ℝ)
    (binary : ∀ i, w i = 0 ∨ w i = 1) :
    weightedScore w x ≤ weightedScore w y + l1Distance x y := by
  unfold weightedScore l1Distance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases binary i with h | h
  · simp [h]
  · simp only [h, one_mul]
    linarith [le_abs_self (x i - y i)]

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)
open Polytope (weightedScore selectedCoordinates point matchingPolytope l1Distance)
open scoped BigOperators

variable {V : Type} {s : ℕ}

/-- Additive approximation to maximum weight perfect matchings on binary costs. -/
def ApproximatesBinaryOptimization (B : Finset Triple) (C : Circuit ↥B s) (ε : ℝ) : Prop :=
  ∀ w, (∀ i, w i = 0 ∨ w i = 1) →
    (∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ eval C w C.output + ε) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ eval C w C.output ≤ weightedScore w (point b) + ε

theorem ApproximatesBinaryOptimization.upper {B : Finset Triple} {C : Circuit ↥B s} {ε : ℝ}
    (approx : ApproximatesBinaryOptimization B C ε) (w : ↥B → ℝ)
    (hw : ∀ i, w i = 0 ∨ w i = 1) (cap : ℝ)
    (upper : ∀ b, Satisfies b (perfectCNF B) → weightedScore w (point b) ≤ cap) :
    eval C w C.output ≤ cap + ε := by
  obtain ⟨b, hb, bound⟩ := (approx w hw).2
  exact bound.trans (add_le_add (upper b hb) le_rfl)

/-- On every perfect matching mask some optimal flow has intercept at least −γ. -/
def BoundedInterceptWitnesses (B : Finset Triple) (C : Circuit ↥B s) (γ : ℝ) : Prop :=
  ∀ b, Satisfies b (perfectCNF B) → ∃ z : Flow s, Feasible C C.output z ∧
    affineEval (point b) (flowPoint C z) = eval C (point b) C.output ∧ -γ ≤ flowPoint C z none

theorem boundedInterceptWitnesses_of_nonneg_constants (B : Finset Triple) (C : Circuit ↥B s)
    (nonneg : ∀ (g : Fin s) (c : ℝ), C.gates g = .constant c → 0 ≤ c) :
    BoundedInterceptWitnesses B C 0 := by
  classical
  intro b _
  obtain ⟨z, hz, value⟩ := flow_attains C C.output (point b)
  refine ⟨z, hz, value, ?_⟩
  simp only [neg_zero, flowPoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_nonneg fun g _ => mul_nonneg (flow_nonneg C C.output z hz g).1 ?_
  cases gate : C.gates g with
  | constant c => simpa [Circuit.leafVector, gate] using nonneg g c gate
  | input i => simp [Circuit.leafVector, gate]
  | maximum l r => simp [Circuit.leafVector, gate]
  | add l r => simp [Circuit.leafVector, gate]
  | scale c hc l => simp [Circuit.leafVector, gate]

private theorem point_isBinary (b : V → Bool) (i : V) : point b i = 0 ∨ point b i = 1 := by
  cases h : b i <;> simp [point, h]

private theorem point_selected_binary [Fintype V] [DecidableEq V] (b : V → Bool) :
    point (fun i => decide (i ∈ selectedCoordinates b)) = point b := by
  funext i
  cases h : b i <;> simp [point, selectedCoordinates, h]

/-- Binary tests suffice to control the whole submask deficit and, with the
intercept bound, the total slope mass of an attaining flow. -/
theorem binary_flow_near_matching (B : Finset Triple) (k : ℕ)
    (bank : (B.image (fun t => t 0)).card = k) (C : Circuit ↥B s) (ε γ : ℝ)
    (errorNonneg : 0 ≤ ε) (interceptNonneg : 0 ≤ γ)
    (approx : ApproximatesBinaryOptimization B C ε) (witnesses : BoundedInterceptWitnesses B C γ)
    (b : ↥B → Bool) (hb : Satisfies b (perfectCNF B)) :
    ∃ z : Flow s, Feasible C C.output z ∧ -γ ≤ flowPoint C z none ∧
      l1Distance (fun i => flowPoint C z (some i)) (point b) ≤ 8*ε+2*γ := by
  classical
  have card : (selectedCoordinates b).card = k :=
    (card_selected_eq_of_perfect B b hb).trans bank
  have selfScore : weightedScore (point b) (point b) = (k : ℝ) := by
    rw [← point_selected_binary b]
    have hits : (selectedCoordinates b) ⊆ selectedCoordinates b := Finset.Subset.rfl
    simpa only [point_selected_binary b, card] using
      Polytope.weightedScore_submask_eq (selectedCoordinates b) b hits
  obtain ⟨z, feasible, attains, bias⟩ := witnesses b hb
  let p := flowPoint C z
  let q : ↥B → ℝ := fun i => p (some i)
  have nonnegative (i : ↥B) : 0 ≤ q i := flow_slopes_nonneg C C.output z feasible i
  have low : (k : ℝ)-ε ≤ p none + weightedScore (point b) q := by
    have witness := (approx (point b) (point_isBinary b)).1 b hb
    rw [selfScore, ← attains] at witness
    change (k : ℝ) ≤ p none + weightedScore (point b) q + ε at witness
    linarith
  have onesUpper : eval C (fun _ => 1) C.output ≤ (k : ℝ)+ε := by
    apply approx.upper _ (fun _ => Or.inr rfl)
    intro d hd
    have matchPoint : point d ∈ matchingPolytope B := subset_convexHull ℝ _ ⟨d, hd, rfl⟩
    rw [Polytope.matching_total B _ matchPoint, bank]
  let δ := ε+γ/4
  have total : (∑ i, q i) ≤ ((selectedCoordinates b).card : ℝ)+4*δ := by
    have value := (flow_sound C C.output z feasible (fun _ => 1)).trans onesUpper
    change p none + weightedScore (fun _ => 1) q ≤ (k : ℝ) + ε at value
    simp only [weightedScore, one_mul] at value
    change -γ ≤ p none at bias
    rw [card]
    dsimp only [δ]
    linarith
  have subsets (R : Finset ↥B) (inside : R ⊆ selectedCoordinates b) :
      (R.card : ℝ)-2*δ ≤ ∑ i ∈ R, q i := by
    let keep := selectedCoordinates b \ R
    let w := point (fun i => decide (i ∈ keep))
    have upper := approx.upper w (point_isBinary _) (keep.card : ℝ)
      (fun d _ => Polytope.weightedScore_submask_le keep d)
    have value := (flow_sound C C.output z feasible w).trans upper
    change p none + weightedScore w q ≤ (keep.card : ℝ) + ε at value
    rw [show w = point (fun i => decide (i ∈ keep)) from rfl, Polytope.weightedScore_submask] at value
    have partition : (∑ i ∈ keep, q i) + (∑ i ∈ R, q i) = ∑ i ∈ selectedCoordinates b, q i :=
      Finset.sum_sdiff inside
    have sizes : (keep.card : ℝ) + (R.card : ℝ) = (k : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card inside).trans card
    rw [weightedScore_mask, Polytope.maskedScore] at low
    dsimp only [δ]
    linarith
  refine ⟨z, feasible, bias, ?_⟩
  have near := Polytope.l1Distance_le_of_submask_bounds q b δ nonnegative total subsets
  change l1Distance q (point b) ≤ 8*ε+2*γ
  dsimp only [δ] at near
  linarith

end PEqualNP.ResolutionCover.ScaledMaxPlus

namespace PEqualNP.ResolutionCover.Polytope

/-- Enforce a finite family of affine equations at no inequality cost. -/
private noncomputable def cutFamily {U I : Type} [Fintype I] {P : Set (U → ℝ)} {r : ℕ}
    (E : LinearFormulation P r) (f : I → (U → ℝ) →ᵃ[ℝ] ℝ) (k : ℝ) :
    LinearFormulation (P ∩ {x | ∀ i, f i x = k}) r := by
  classical
  let level (S : Finset I) : Set (U → ℝ) := P ∩ {x | ∀ i ∈ S, f i x = k}
  have cuts (S : Finset I) : Nonempty (LinearFormulation (level S) r) := by
    induction S using Finset.induction_on with
    | empty =>
      have same : level ∅ = P := by ext x; simp [level]
      rw [same]
      exact ⟨E⟩
    | @insert i S fresh ih =>
      obtain ⟨D⟩ := ih
      have same : level S ∩ {x | f i x = k} = level (insert i S) := by
        ext x
        simp only [level, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_insert]
        tauto
      exact ⟨same ▸ D.cut (f i) k⟩
  let D := Classical.choice (cuts Finset.univ)
  have same : level Finset.univ = P ∩ {x | ∀ i, f i x = k} := by ext x; simp [level]
  exact same ▸ D

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.ScaledMaxPlus

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open PEqualNP.ResolutionCover.PerfectCover (Triple perfectCNF)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open Polytope (LinearFormulation l1Expansion l1Distance readCoordinates correlationPolytope
  matchingPolytope weightedScore binaryBoardWeight binaryRailWeight offDiagonalCount slack point satPoints)

variable {V : Type} {n s : ℕ}

private noncomputable def boundedAffineForms [Fintype V] (C : Circuit V s) (γ : ℝ) :
    Set (Option V → ℝ) := flowPolytope C C.output ∩ {p | -γ ≤ p none}

private theorem boundedAffineForms_formulation [Fintype V] (C : Circuit V s) (γ : ℝ) :
    Nonempty (LinearFormulation (boundedAffineForms C γ) (2*C.maximumGates.card+1)) := by
  obtain ⟨E⟩ := affine_flow_formulation C C.output
  let e : (Option V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj none
  let f : (Option V → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (-γ) - e.toAffineMap
  have same : {p | f p ≤ 0} = {p | -γ ≤ p none} := by
    ext p
    change -γ - p none ≤ 0 ↔ -γ ≤ p none
    exact sub_nonpos
  have cut := E.restrictLE f
  rw [same] at cut
  exact ⟨cut⟩

private theorem pairedMatchingPoint (B : Finset Triple) (tap : Pair n × Bool ↪ ↥B)
    (complement : ∀ b, Satisfies b (perfectCNF B) → ∀ j,
      b (tap (j, false)) = !(b (tap (j, true))))
    (b : ↥B → Bool) (valid : Satisfies b (perfectCNF B)) (j : Pair n) :
    readCoordinates tap (point b) (j, false) + readCoordinates tap (point b) (j, true) = 1 := by
  change point b (tap (j, false)) + point b (tap (j, true)) = 1
  unfold point
  rw [complement b valid j]
  cases bit : b (tap (j, true)) <;> norm_num

private theorem binaryMatchingScore_cap (B : Finset Triple) (tap : Pair n × Bool ↪ ↥B)
    (complement : ∀ b, Satisfies b (perfectCNF B) → ∀ j,
      b (tap (j, false)) = !(b (tap (j, true))))
    (reads : readCoordinates (fun j => tap (j, true)) '' matchingPolytope B = correlationPolytope n)
    (a : Fin n → Bool) (b : ↥B → Bool) (valid : Satisfies b (perfectCNF B)) :
    weightedScore (binaryBoardWeight tap a) (point b) ≤ (offDiagonalCount a : ℝ)+1 := by
  have corr : (fun j => readCoordinates tap (point b) (j, true)) ∈ correlationPolytope n := by
    rw [← reads]
    exact ⟨point b, subset_convexHull ℝ _ ⟨b, valid, rfl⟩, rfl⟩
  have nonneg := Polytope.slack_nonnegative a _ corr
  rw [Polytope.binaryBoardWeight_score, Polytope.binaryRailWeight_score a _
    (pairedMatchingPoint B tap complement b valid)]
  linarith

/-- Recover a shifted correlation relaxation using only binary test weights.
The two rows per coordinate let us replace a negative coefficient by a
positive coefficient on the complementary row. Their equations cost no inequalities. -/
theorem binary_approximate_correlation_formulation (B : Finset Triple) (k : ℕ)
    (tap : Pair n × Bool ↪ ↥B) (bank : (B.image (fun t => t 0)).card = k)
    (complement : ∀ b, Satisfies b (perfectCNF B) → ∀ j,
      b (tap (j, false)) = !(b (tap (j, true))))
    (reads : readCoordinates (fun j => tap (j, true)) '' matchingPolytope B = correlationPolytope n)
    (C : Circuit ↥B s) (ε γ : ℝ) (errorNonneg : 0 ≤ ε) (interceptNonneg : 0 ≤ γ)
    (approx : ApproximatesBinaryOptimization B C ε) (witnesses : BoundedInterceptWitnesses B C γ) :
    ∃ K : Set (Pair n → ℝ),
      Nonempty (LinearFormulation K (2*C.maximumGates.card+4*(n*n)+2)) ∧
      correlationPolytope n ⊆ K ∧ ∀ a x, x ∈ K → -(9*ε+3*γ) ≤ slack a x := by
  let proj := readCoordinates (fun i => some (tap i))
  let R := proj '' boundedAffineForms C γ
  let nearR := l1Expansion R (8*ε+2*γ)
  let fit : Set (Pair n × Bool → ℝ) := {x | ∀ j, x (j, false)+x (j, true)=1}
  let positive := readCoordinates (fun j : Pair n => (j, true))
  let K := positive '' (nearR ∩ fit)
  obtain ⟨G⟩ := boundedAffineForms_formulation C γ
  let F : LinearFormulation R (2*C.maximumGates.card+1) := G.project proj.toAffineMap rfl
  have Fexp := F.l1Expansion (8*ε+2*γ)
  have count : (2*C.maximumGates.card+1)+2*Fintype.card (Pair n × Bool)+1 =
      2*C.maximumGates.card+4*(n*n)+2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have expanded : LinearFormulation nearR (2*C.maximumGates.card+4*(n*n)+2) := count ▸ Fexp
  let f (j : Pair n) : (Pair n × Bool → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (j, false) : (Pair n × Bool → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj (j, true)
  let fitted : LinearFormulation (nearR ∩ fit) (2*C.maximumGates.card+4*(n*n)+2) :=
    Polytope.cutFamily expanded (fun j => (f j).toAffineMap) 1
  refine ⟨K, ⟨fitted.project positive.toAffineMap rfl⟩, ?_, ?_⟩
  · have generators : satPoints (perfectCNF B) ⊆ (readCoordinates tap) ⁻¹' (nearR ∩ fit) := by
      rintro _ ⟨b, valid, rfl⟩
      obtain ⟨z, feasible, bias, near⟩ := binary_flow_near_matching B k bank C ε γ
        errorNonneg interceptNonneg approx witnesses b valid
      have inR : proj (flowPoint C z) ∈ R :=
        ⟨_, ⟨⟨z, feasible, rfl⟩, bias⟩, rfl⟩
      refine ⟨⟨proj (flowPoint C z), inR, ?_⟩, pairedMatchingPoint B tap complement b valid⟩
      change l1Distance (readCoordinates tap (point b))
        (readCoordinates tap (fun i => flowPoint C z (some i))) ≤ 8*ε+2*γ
      rw [Polytope.l1Distance_comm]
      exact (Polytope.l1Distance_readCoordinates_le tap _ _).trans near
    have covered : matchingPolytope B ⊆ (readCoordinates tap) ⁻¹' (nearR ∩ fit) :=
      convexHull_min generators (fitted.convex.linear_preimage (readCoordinates tap))
    rw [← reads]
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨readCoordinates tap p, covered hp, rfl⟩
  · rintro a _ ⟨x, ⟨⟨y, hy, near⟩, paired⟩, rfl⟩
    have lipschitz := Polytope.weightedScore_binary_lipschitz (binaryRailWeight a) x y (by
      intro i
      unfold binaryRailWeight
      split
      · exact Or.inr rfl
      · exact Or.inl rfl)
    obtain ⟨p, ⟨⟨z, feasible, rfl⟩, bias⟩, rfl⟩ := hy
    have cap : eval C (binaryBoardWeight tap a) C.output ≤ (offDiagonalCount a : ℝ)+1+ε :=
      approx.upper _ (Polytope.binaryBoardWeight_values tap a) _
        (binaryMatchingScore_cap B tap complement reads a)
    have bound := (flow_sound C C.output z feasible (binaryBoardWeight tap a)).trans cap
    rw [affineEval, Polytope.binaryBoardWeight_score] at bound
    change flowPoint C z none + weightedScore (binaryRailWeight a) (proj (flowPoint C z)) ≤ _ at bound
    change -γ ≤ flowPoint C z none at bias
    change slack a (fun j => x (j, true)) ≥ _
    rw [Polytope.binaryRailWeight_score a x paired] at lipschitz
    linarith

/-- Transfer the shifted correlation lower bound to binary costs, with a
lower intercept bound on some optimal flow at every matching mask. -/
theorem binary_approximate_matching_maximum_lower_bound (n h : ℕ) (nPos : 0 < n) (hTwo : 2 ≤ h)
    (ε γ L : ℝ) (errorNonneg : 0 ≤ ε) (interceptNonneg : 0 ≤ γ)
    (hard : CorrelationRelaxationBound n (9*ε+3*γ) L) :
    ∃ (B : Finset Triple) (k : ℕ),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), ApproximatesBinaryOptimization B C ε → BoundedInterceptWitnesses B C γ →
        L ≤ ((2*C.maximumGates.card+4*(n*n)+2 : ℕ) : ℝ) := by
  obtain ⟨B, k, tap, lower, upper, girth, kpos, parts, degree, sat, complement, reads⟩ :=
    Polytope.correlation_paired_polytope_projection n h nPos hTwo
  refine ⟨B, k, lower, upper, girth, kpos, parts, degree, sat, ?_⟩
  intro s C approx witnesses
  obtain ⟨K, ⟨E⟩, contains, shifted⟩ := binary_approximate_correlation_formulation B k tap (parts 0)
    complement reads C ε γ errorNonneg interceptNonneg approx witnesses
  exact hard _ K E contains shifted

/-- Take n = 2^(q*h) for any fixed positive q. This gives logarithmic incidence
girth while allowing the exponent q/(2q+1) in the number of triples. -/
theorem binary_approximate_matching_growing_girth (h q : ℕ) (hTwo : 2 ≤ h)
    (ε L : ℝ) (errorNonneg : 0 ≤ ε) (hard : CorrelationRelaxationBound (2^(q*h)) (9*ε) L) :
    let n := 2^(q*h)
    ∃ (B : Finset Triple) (k : ℕ),
      n^2 ≤ B.card ∧ B.card ≤ 3234*2^h*n^2 ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      ∀ s (C : Circuit ↥B s), ApproximatesBinaryOptimization B C ε →
        (∀ (g : Fin s) (c : ℝ), C.gates g = .constant c → 0 ≤ c) →
        L ≤ ((2*C.maximumGates.card+4*(n*n)+2 : ℕ) : ℝ) := by
  intro n
  have npos : 0 < n := by dsimp [n]; positivity
  have hardness : CorrelationRelaxationBound n (9*ε+3*0) L := by simpa [n] using hard
  obtain ⟨B, k, lower, upper, girth, kpos, parts, degree, sat, lowerBound⟩ :=
    binary_approximate_matching_maximum_lower_bound n h npos hTwo ε 0 L errorNonneg le_rfl hardness
  have bound : 294*2^h*(n+10*n*n) ≤ 3234*2^h*n^2 := by
    have le : n ≤ n*n := by nlinarith [Nat.succ_le_of_lt npos]
    calc
      _ ≤ (294*2^h)*(n*n+10*n*n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
      _ = _ := by ring
  refine ⟨B, k, (show n^2 ≤ n+n*n by simp [pow_two]).trans lower,
    upper.trans bound, girth, kpos, parts, degree, sat, ?_⟩
  intro s C approx nonneg
  exact lowerBound s C approx (boundedInterceptWitnesses_of_nonneg_constants B C nonneg)

end PEqualNP.ResolutionCover.ScaledMaxPlus
