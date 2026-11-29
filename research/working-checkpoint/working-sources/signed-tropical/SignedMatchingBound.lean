import BooleanTop
import MatchingTop
import RealRewire

namespace PEqualNP.SignedTropical

open PEqualNP.MonotoneMatching
open PEqualNP.Outside.L_meta_61145 (Switch NoShort)

variable {n h s gates : ℕ}

private theorem project_all (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) :
    project (cliqueProjection hs K k) (fun _ => true) = fun _ => true := by
  classical
  funext i
  simp only [cliqueProjection, rowProjection, project]
  split <;> rfl

/-- The weight conditions are imposed only at projections of input graphs.
The complete graph projects to the all-one mask. -/
def ProjectedMatchingAccuracy (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) : Prop :=
  eval C (fun _ => 1) C.output ≤ (fullScore hs K k : ℝ) ∧
  ∀ X : Fin (Fintype.card (Edge n)) → Bool,
    let Z := project (cliqueProjection hs K k) X
    (MatchingInput hs K k Z → (fullScore hs K k : ℝ) ≤ eval C (binary Z) C.output) ∧
    (¬ MatchingInput hs K k Z → eval C (binary Z) C.output < (fullScore hs K k : ℝ))

theorem projectedMatchingAccuracy_of_full (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (accurate : MatchingTopAccuracy hs K k C) :
    ProjectedMatchingAccuracy hs K k C :=
  ⟨accurate.1, fun _X => ⟨accurate.2.1 _, accurate.2.2 _⟩⟩

private theorem projected_top_iff (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (accurate : ProjectedMatchingAccuracy hs K k C)
    (X : Fin (Fintype.card (Edge n)) → Bool) :
    C.Top (project (cliqueProjection hs K k) X) C.output ↔ CliqueInput k X := by
  have complete := (accurate.2 (fun _ => true)).1
  rw [project_all hs K k] at complete
  have lower := complete (matchingInput_all hs K k)
  change (fullScore hs K k : ℝ) ≤ eval C (fun _ => 1) C.output at lower
  have top := le_antisymm accurate.1 lower
  rw [← clique_projected_covers hs K k X]
  unfold Circuit.Top
  rw [top]
  constructor
  · intro value
    by_contra noCover
    exact (ne_of_lt ((accurate.2 X).2 noCover)) value
  · intro witness
    have upper := eval_mono C (binary_le_one (project (cliqueProjection hs K k) X)) C.output
    rw [top] at upper
    exact le_antisymm upper ((accurate.2 X).1 witness)

/-- Specialize the real circuit to the projected edge variables before compiling
its all-one equality test. The budget depends on the graph input count. -/
theorem projected_matching_clique_transfer (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (accurate : ProjectedMatchingAccuracy hs K k C) :
    MonotoneDecides (booleanBudget (Fintype.card (Edge n)) C.maxCount) (CliqueInput k) := by
  let σ := cliqueProjection hs K k
  have allWeights : projectWeights σ (fun _ => 1) = fun _ => 1 := by
    change projectWeights σ (binary (fun _ => true)) = binary (fun _ => true)
    rw [projectWeights_binary]
    change binary (project σ (fun _ => true)) = binary (fun _ => true)
    rw [project_all hs K k]
  obtain ⟨D, fit, monotone, correct⟩ := monotone_top_test (C.rewire σ)
  refine ⟨D, by simpa only [Circuit.maxCount_rewire] using fit, monotone, fun X => ?_⟩
  rw [correct X]
  change eval (C.rewire σ) (binary X) C.output = eval (C.rewire σ) (fun _ => 1) C.output ↔ _
  rw [eval_rewire_binary C σ X C.output, eval_rewire C σ (fun _ => 1) C.output, allWeights]
  exact projected_top_iff hs K k C accurate X

theorem exact_matching_clique_transfer (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (correct : ExactMatchingScore hs K k C) :
    MonotoneDecides (booleanBudget (Fintype.card (Edge n)) C.maxCount) (CliqueInput k) :=
  projected_matching_clique_transfer hs K k C
    (projectedMatchingAccuracy_of_full hs K k C (exactMatchingScore_accuracy hs K k C correct))

/-- A CLIQUE size bound transfers to maximum gates on a satisfiable, degree-three
3DM board even with arbitrary real constants and positive real scaling. -/
theorem signed_matching_clique_lower_bound (k : Fin (n+1)) (L : ℕ)
    (hard : ∀ g, MonotoneDecides g (CliqueInput k) → L ≤ g) :
    let N := max 4 (n+1)
    ∃ (s : ℕ) (hs : 0 < s) (K : Switch (Nat.log2 N) s),
      let B := cliqueBoard hs K n k
      B.card ≤ 5880*N^3 ∧ NoShort (Nat.log2 N) B ∧
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
        ∀ i j, (B.filter (fun t => t i = j)).card ≤ 3) ∧
      MatchingInput hs K k (fun _ => true) ∧
      ∀ gates (C : Circuit B.card gates), ProjectedMatchingAccuracy hs K k C →
        L ≤ booleanBudget (Fintype.card (Edge n)) C.maxCount := by
  classical
  obtain ⟨s, hs, K, size, girth, degree, _, _⟩ := clique_matching_logarithmic_girth k
  refine ⟨s, hs, K, size, girth, degree, matchingInput_all hs K k, ?_⟩
  intro gates C accuracy
  exact hard _ (projected_matching_clique_transfer hs K k C accuracy)

end PEqualNP.SignedTropical
