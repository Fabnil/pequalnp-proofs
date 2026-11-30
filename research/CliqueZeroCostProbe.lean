import OccurrenceModes
import OccurrenceSparePorts

/-!
# A coordinate projection from CLIQUE to zero-cost 3DM

We use the fixed `CliqueFormula` and the variable read coordinates of its
high-girth board. Only a marked edge row reads an input bit; every other row
is allowed at zero cost.
-/

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.MonotoneMatching (Edge Selected)
open PEqualNP.MonotoneMatching.CliqueFormula
  (Var clauses encode fill formula holds_clauses holds_size lengths selected state used)
open PEqualNP.SparseTriples (slots)
open PEqualNP.SparseDegree (count)
open BinaryWeights (cliqueDecision cliqueDecision_true)
open CliqueValue (firstSelection firstSelection_card)
open ConnectedGap (HasSpareComponents occurrence_has_spare_components)
open PerfectCover (Triple occurrenceBoard occurrence_board_geometry perfectCNF
  source_lifts_perfect perfect_reads_source_of_sat tap tap_injective)

noncomputable def cliqueZeroRows : Polynomial ℕ :=
  5880 * (Polynomial.X + 1)^2

private theorem source_holds_iff {n : ℕ} (k : Fin (n+1)) (Y : Fin (Fintype.card (Var n)) → Bool) :
    Satisfies Y (sourceCNF (formula n k)) ↔
      PEqualNP.MonotoneMatching.Cardinality.Holds (Y ∘ encode n) (clauses n k) := by
  have codec := PEqualNP.MonotoneMatching.CliqueFormula.sat_iff k (fun _ => false) Y
  exact ⟨fun sat => codec.mp ⟨by simp, (source_satisfies _ _).mp sat⟩,
    fun hold => (source_satisfies _ _).mpr (codec.mpr hold).2⟩

private theorem fill_source {n : ℕ} (k : Fin (n+1)) (S : Fin n → Bool)
    (size : (Selected S).card = k.val) :
    Satisfies (fill S ∘ (encode n).symm) (sourceCNF (formula n k)) := by
  apply (source_holds_iff k _).mpr
  have roundTrip : (fill S ∘ (encode n).symm) ∘ encode n = fill S := by
    funext a
    simp
  rw [roundTrip]
  exact PEqualNP.MonotoneMatching.CliqueFormula.fill_holds S size

private noncomputable def edgeWires {U V : Type} (mark : U ↪ V) (t : V) : Bool ⊕ U := by
  classical
  exact if h : ∃ e, mark e = t then .inr (Classical.choose h) else .inl true

private theorem edgeWires_mark {U V : Type} (mark : U ↪ V) (e : U) :
    edgeWires mark (mark e) = .inr e := by
  have hit : ∃ a, mark a = mark e := ⟨e, rfl⟩
  rw [edgeWires, dite_eq_left hit]
  exact congrArg Sum.inr (mark.injective (Classical.choose_spec hit))

private theorem edgeWires_permitted {U V : Type} (mark : U ↪ V) (flags : V → Bool) (x : U → Bool) :
    (∀ t, flags t = true → (edgeWires mark t).elim id x = true) ↔
      ∀ e, flags (mark e) = true → x e = true := by
  constructor
  · intro permit e chosen
    simpa only [edgeWires_mark, Sum.elim_inr] using permit (mark e) chosen
  · intro permit t chosen
    by_cases hit : ∃ e, mark e = t
    · obtain ⟨e, rfl⟩ := hit
      simpa only [edgeWires_mark, Sum.elim_inr] using permit e chosen
    · simp [edgeWires, hit]

/-- An input edge is needed only when the selected vertices contain both of its
endpoints. The resulting occurrence board is fixed for the clique slice. -/
theorem exists_clique_zero_cost_probe (n : ℕ) (k : Fin (n+1)) (h : ℕ) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (σ : ↥B → Bool ⊕ Edge n),
      0 < B.card ∧ B.card ≤ 2^h * cliqueZeroRows.eval n ∧ NoShort h B ∧
      HasSpareComponents B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      Satisfiable (perfectCNF B) ∧
      ∀ X, cliqueDecision k X = true ↔
        ∃ flags, Satisfies flags (perfectCNF B) ∧
          ∀ t, flags t = true → (σ t).elim id X = true := by
  classical
  let F := formula n k
  let α := fill (firstSelection k) ∘ (encode n).symm
  have satα : Satisfies α (sourceCNF F) := fill_source k (firstSelection k) (firstSelection_card k)
  have sourceSat : Satisfiable (sourceCNF F) := ⟨α, satα⟩
  obtain ⟨s, hs, switchBound, ⟨K⟩⟩ := switch_exists h hTwo
  let B := occurrenceBoard hs K F
  let mark : Edge n ↪ ↥B :=
    ⟨fun e => tap hs K F (encode n (used e)), fun e d eq => by
      have same := (encode n).injective (tap_injective hs K F eq)
      simpa [used] using same⟩
  have positive : 0 < B.card :=
    Finset.card_pos.mpr ⟨_, (tap hs K F (encode n (state 0 0))).property⟩
  obtain ⟨girth, degree, geometryCap⟩ := occurrence_board_geometry hs K F
  have slotsBound := PEqualNP.MonotoneMatching.CliqueFormula.slots_le n k
  have rowsBound : count ∅ F ≤ 6 * (20 * (n+1)^2) := by
    have countBound : count ∅ F ≤ 6 * slots (Fintype.card (Var n)) (lengths n k) :=
      PEqualNP.SparseTriples.board_card ∅ F
    exact countBound.trans (Nat.mul_le_mul_left 6 slotsBound)
  have paddingBound : 6*s+1 ≤ 49*2^h := by
    have powerPos : 0 < (2 : ℕ)^h := by positivity
    omega
  have size : B.card ≤ 2^h * cliqueZeroRows.eval n := calc
    _ ≤ (6*s+1) * count ∅ F := geometryCap
    _ ≤ (49*2^h) * (6 * (20 * (n+1)^2)) := Nat.mul_le_mul paddingBound rowsBound
    _ = _ := by
      simp [cliqueZeroRows, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add]
      ring
  obtain ⟨anyFlags, anyCover, _⟩ := source_lifts_perfect hs K F α satα
  refine ⟨B, edgeWires mark, positive, size, girth,
    occurrence_has_spare_components hs K F, degree, ⟨anyFlags, anyCover⟩, ?_⟩
  intro X
  rw [cliqueDecision_true]
  constructor
  · rintro ⟨S, card, clique⟩
    let Y := fill S ∘ (encode n).symm
    obtain ⟨flags, valid, reads⟩ := source_lifts_perfect hs K F Y (fill_source k S card)
    refine ⟨flags, valid, (edgeWires_permitted mark flags X).mpr ?_⟩
    intro e chosen
    have read : flags (mark e) = (S e.val.1 && S e.val.2) := by
      change flags (tap hs K F (encode n (used e))) = _
      simpa only [Y, Function.comp_apply, Equiv.symm_apply_apply, fill, used] using reads (encode n (used e))
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp (read.symm.trans chosen)
    exact clique e left right
  · rintro ⟨flags, valid, permit⟩
    let Y : Fin (Fintype.card (Var n)) → Bool := fun i => flags (tap hs K F i)
    have satY : Satisfies Y (sourceCNF F) := perfect_reads_source_of_sat hs K F sourceSat flags valid
    have holds := (source_holds_iff k Y).mp satY
    let S := (Y ∘ encode n) ∘ selected
    refine ⟨S, holds_size holds, ?_⟩
    intro e left right
    apply (edgeWires_permitted mark flags X).mp permit e
    exact ((holds_clauses k _).mp holds).2.2 e |>.trans (Bool.and_eq_true_iff.mpr ⟨left, right⟩)

end PEqualNP.ResolutionCover.RationalSimulation
