import MarkedSourceBoard
import PowerPartiteFormula
import ScorePower

namespace PEqualNP.SparsePartite.Power

open PEqualNP.ResolutionCover
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (perfectCNF)
open Polytope (point weightedScore)
open MonotoneReal (binary bitValue tupleBits)
open BinaryWeights (MarkedSourceBoard marked_source_board markedZeroProjection projected_zero_marked_score)
open scoped BigOperators

variable {k m r h : ℕ} {U : Type} [Fintype U]

abbrev MarkedPowerBoard (pairs : TestPairs k m U) (r h : ℕ) :=
  MarkedSourceBoard (formula pairs r) (markedVariable k m r U) h

theorem powered_partite_board (pairs : TestPairs k m U) (r h : ℕ)
    (kPos : 0 < k) (mPos : 0 < m) (hTwo : 2 ≤ h) : Nonempty (MarkedPowerBoard pairs r h) := by
  have vPos : 0 < Fintype.card (Var k m r U) := by
    rw [variable_count]
    omega
  let choice : Fin k → Fin m := fun _ => ⟨0,mPos⟩
  have sat : Satisfies (assignment pairs r choice) (sourceCNF (formula pairs r)) :=
    (source_satisfies_iff_fill pairs r _).mpr ⟨choice, rfl⟩
  exact marked_source_board (formula pairs r) (markedVariable k m r U) vPos ⟨_,sat⟩ h hTwo

variable {pairs : TestPairs k m U}

/-- The weighted perfect cover reads the power of its source score. -/
theorem powered_cover_score (M : MarkedPowerBoard pairs r h) (x : U → Bool) (b : ↥M.board → Bool)
    (choice : Fin k → Fin m)
    (used : ∀ t, b (M.mark t) = tupleBits (fun e => SparsePartite.fill pairs choice (signal e)) t) :
    weightedScore (fun i => (markedZeroProjection M.mark i).elim id (binary (tupleBits x))) (point b) =
      (selectedScore x (fun e => SparsePartite.fill pairs choice (signal e)))^r := by
  rw [projected_zero_marked_score]
  change (∑ t : Tuple r U, bitValue (tupleBits x t)*bitValue (b (M.mark t))) = _
  simp only [used]
  exact tuple_score_power x (fun e => SparsePartite.fill pairs choice (signal e))

theorem powered_cover_reads (M : MarkedPowerBoard pairs r h) (x : U → Bool) (b : ↥M.board → Bool)
    (valid : Satisfies b (perfectCNF M.board)) :
    ∃ choice : Fin k → Fin m,
      weightedScore (fun i => (markedZeroProjection M.mark i).elim id (binary (tupleBits x))) (point b) =
        (selectedScore x (fun e => SparsePartite.fill pairs choice (signal e)))^r := by
  obtain ⟨α, sat, reads⟩ := M.reads b valid
  obtain ⟨choice, same⟩ := (source_satisfies_iff_fill pairs r α).mp sat
  refine ⟨choice, powered_cover_score M x b choice ?_⟩
  intro t
  rw [reads t, same, assignment_markedVariable]

theorem powered_cover_lifts (M : MarkedPowerBoard pairs r h) (x : U → Bool) (choice : Fin k → Fin m) :
    ∃ b : ↥M.board → Bool, Satisfies b (perfectCNF M.board) ∧
      weightedScore (fun i => (markedZeroProjection M.mark i).elim id (binary (tupleBits x))) (point b) =
        (selectedScore x (fun e => SparsePartite.fill pairs choice (signal e)))^r := by
  have sat : Satisfies (assignment pairs r choice) (sourceCNF (formula pairs r)) :=
    (source_satisfies_iff_fill pairs r _).mpr ⟨choice, rfl⟩
  obtain ⟨b, valid, reads⟩ := M.lifts (assignment pairs r choice) sat
  refine ⟨b, valid, powered_cover_score M x b choice ?_⟩
  intro t
  rw [reads t, assignment_markedVariable]

end PEqualNP.SparsePartite.Power
