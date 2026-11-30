import MatchingOldAffine
import GenericSwitchReplicaBoard
import TrimmedAffineLift
import FixedCoverAffineFlags
import LargeGirthSwitch

namespace PEqualNP.ResolutionCover.MatchingStarCNF

open PEqualNP.Outside.L_meta_61145 (Switch NoShort switch_exists_with_moore)
open PEqualNP.ProofComplexity (Satisfiable Satisfies)
open PEqualNP.SparseDegree (canonicalFlag_eq_decide_toIndex)
open ConnectedGap (BoardConnected)
open PerfectCover (Triple SourceModel canonicalOldPoint canonicalTrimmedFlags
  canonicalTrimmedFlags_satisfies occurrenceBoard perfectCNF trimmedFlagAffine
  trimmedFlagAffine_apply_canonical trimmed_matchingPolytope_affine_image)
open Polytope (point matchingPolytope readCoordinates)

private abbrev PerfectFlags (m : ℕ) := {x : Edge (m+1) → Bool // PerfectFlag x}

/-- The perfect matching polytope of the complete graph on `m+1` vertices. -/
noncomputable def PerfectMatchingPolytope (m : ℕ) : Set (Edge (m+1) → ℝ) :=
  convexHull ℝ (Set.range fun x : PerfectFlags m => point x.val)

private noncomputable def sourceModel {m : ℕ} (x : PerfectFlags m) : SourceModel (formula m) :=
  ⟨fillEncoded m x.val, fillEncoded_satisfies x.property⟩

private theorem sourceModel_surjective (m : ℕ) :
    Function.Surjective (sourceModel (m := m)) := by
  intro a
  obtain ⟨perfect, filled⟩ := (source_satisfies_iff m a.val).mp a.property
  exact ⟨⟨read m a.val, perfect⟩, Subtype.ext filled.symm⟩

private theorem matchingOldAffine_tracks (m : ℕ) (x : PerfectFlags m) :
    (matchingOldLinear m).toAffineMap (point x.val) = canonicalOldPoint (formula m) (sourceModel x) := by
  change matchingOldLinear m (point x.val) = _
  rw [matchingOldLinear_at_matching m x.val x.property]
  unfold canonicalOldPoint
  congr 1
  funext r
  exact canonicalFlag_eq_decide_toIndex (formula m) r (sourceModel x).rawFit

/-- An arbitrary switch gives a connected, balanced degree-three matching
board whose cover polytope is exactly an affine image of the ordinary
perfect matching polytope, with each edge recoverable from a fixed coordinate. -/
theorem matching_affine_switch_half_board_with_switch (m : ℕ) (even : Even (m+1))
    {h s : ℕ} (hs : 0 < s) (S : Switch h s) :
    ∃ (B : Finset Triple) (q : ℕ)
      (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ)) (tap : Edge (m+1) → ↥B),
      B.card ≤ 2773*(m+1)^2*s ∧ BoardConnected B ∧ NoShort h B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ A '' PerfectMatchingPolytope m = matchingPolytope B ∧
      readCoordinates tap '' matchingPolytope B = PerfectMatchingPolytope m ∧
      (∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b) := by
  have vPos : 0 < Fintype.card (Var m) := by rw [variable_count]; positivity
  have sat := source_satisfiable_even m even
  obtain ⟨B,q,extension,rawRead,_,upper,connected,long,qThree,half,banks,degree,matching,
    readInjective,projects⟩ :=
    Polytope.switch_replica_cnf_read_board_with_extension (formula m) vPos
      (fun i => (clause_width m i).1) hs S sat
  have bound : B.card ≤ 2773*(m+1)^2*s := calc
    _ ≤ 252*(Fintype.card (Var m)+PEqualNP.SparseTriples.occurrences (lengths m))*s+1 := upper
    _ ≤ 252*(11*(m+1)^2)*s+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right s (Nat.mul_le_mul_left 252 (slot_count_le m))) 1
    _ = 2772*((m+1)^2*s)+1 := by ring
    _ ≤ 2772*((m+1)^2*s)+(m+1)^2*s :=
      Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity)) _
    _ = _ := by ring
  let rawMap := (matchingOldLinear m).toAffineMap
  let trimmedMap := (trimmedFlagAffine hs S (formula m)).comp rawMap
  have trimmedImage :
      trimmedMap '' PerfectMatchingPolytope m = matchingPolytope (occurrenceBoard hs S (formula m)) :=
    trimmed_matchingPolytope_affine_image hs S (formula m) sat
      (fun x : PerfectFlags m => point x.val) sourceModel (sourceModel_surjective m)
      rawMap (matchingOldAffine_tracks m)
  let fixedMap : (↥(occurrenceBoard hs S (formula m)) → ℝ) →ᵃ[ℝ] (↥B → ℝ) :=
    extension.flagAffine
  let A := fixedMap.comp trimmedMap
  have affineImage : A '' PerfectMatchingPolytope m = matchingPolytope B := calc
    _ = fixedMap '' (trimmedMap '' PerfectMatchingPolytope m) :=
      (Set.image_image fixedMap trimmedMap (PerfectMatchingPolytope m)).symm
    _ = fixedMap '' matchingPolytope (occurrenceBoard hs S (formula m)) :=
      congrArg (Set.image fixedMap) trimmedImage
    _ = _ := extension.flagAffine_image_matchingPolytope
  have vertexLifts (x : Edge (m+1) → Bool) (perfect : PerfectFlag x) :
      ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b := by
    let a := sourceModel ⟨x,perfect⟩
    let b := canonicalTrimmedFlags hs S (formula m) a
    have valid : Satisfies b (perfectCNF (occurrenceBoard hs S (formula m))) :=
      canonicalTrimmedFlags_satisfies hs S (formula m) a
    have rawPoint : rawMap (point x) = canonicalOldPoint (formula m) a :=
      matchingOldAffine_tracks m ⟨x,perfect⟩
    refine ⟨extension.extend b,extension.extend_satisfies valid,?_⟩
    calc
      A (point x) = fixedMap (trimmedFlagAffine hs S (formula m) (canonicalOldPoint (formula m) a)) := by
        change fixedMap (trimmedFlagAffine hs S (formula m) (rawMap (point x))) = _
        rw [rawPoint]
      _ = fixedMap (point b) :=
        congrArg fixedMap (trimmedFlagAffine_apply_canonical hs S (formula m) a)
      _ = _ := extension.flagAffine_apply_point b
  let select (e : Edge (m+1)) : Fin (Fintype.card (Var m)) × Fin s := (edgeIndex m e, ⟨0,hs⟩)
  have selectInjective : Function.Injective select := by
    intro e f same
    exact (edgeIndex m).injective (congrArg Prod.fst same)
  let tap := rawRead ∘ select
  refine ⟨B,q,A,tap,bound,connected,long,qThree,half,banks,degree,matching,
    readInjective.comp selectInjective,affineImage,?_,vertexLifts⟩
  have compose : readCoordinates tap '' matchingPolytope B =
      readCoordinates select '' (readCoordinates rawRead '' matchingPolytope B) := by
    rw [Set.image_image]
    rfl
  rw [compose, projects, LinearMap.image_convexHull, PerfectMatchingPolytope]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨⟨a,fit⟩,rfl⟩,rfl⟩
    have perfect := ((source_satisfies_iff m a).mp fit).1
    exact ⟨⟨read m a,perfect⟩,rfl⟩
  · rintro ⟨⟨x,perfect⟩,rfl⟩
    refine ⟨_,⟨sourceModel ⟨x,perfect⟩,rfl⟩,?_⟩
    change point (read m (fillEncoded m x)) = point x
    rw [read_fillEncoded]

/-- A quartic-size connected family with incidence girth logarithmic in the
board size and an exact affine lift of ordinary perfect matchings. -/
theorem matching_affine_switch_half_board (m : ℕ) (even : Even (m+1)) :
    ∃ (B : Finset Triple) (q : ℕ)
      (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ)) (tap : Edge (m+1) → ↥B),
      B.card ≤ (22184*262144)*(m+1)^4 ∧
      BoardConnected B ∧ NoShort (B.card.log2/2) B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ A '' PerfectMatchingPolytope m = matchingPolytope B ∧
      readCoordinates tap '' matchingPolytope B = PerfectMatchingPolytope m ∧
      (∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b) := by
  let n := m+1
  let b := n.log2+1
  let r := 8+b
  have nPos : 0 < n := by simp [n]
  have rPos : 0 < r := by dsimp [r]; omega
  have low : n ≤ 2^b := Nat.lt_log2_self.le
  have sizeGirth : 22184*n*n ≤ 2^(2*r) := calc
    _ ≤ 22184*(2^b)*(2^b) := Nat.mul_le_mul (Nat.mul_le_mul_left 22184 low) low
    _ ≤ 65536*(2^b)*(2^b) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = _ := by
      rw [show (65536:ℕ)=2^16 by decide, ← pow_add, ← pow_add]
      congr 1
      dsimp [r]
      omega
  have powCap : 2^(2*r) ≤ 262144*n^2 := calc
    _ = 262144*(2^n.log2)^2 := by
      have exp : 2*r = 18+n.log2*2 := by dsimp [r,b]; omega
      rw [exp,pow_add,pow_mul]
      norm_num
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.log2_self_le nPos.ne') _)
  obtain ⟨s,sLower,sUpper,⟨S⟩⟩ := switch_exists_with_moore r rPos
  have hs : 0 < s := (by positivity : 0 < (2:ℕ)^r).trans_le sLower
  obtain ⟨B,q,A,tap,upper,connected,long,qThree,half,banks,degree,matching,
    injective,affineImage,projects,vertexLifts⟩ := matching_affine_switch_half_board_with_switch m even hs S
  have size : B.card ≤ (22184*n*n)*2^(2*r) := calc
    _ ≤ 2773*n^2*s := upper
    _ ≤ 2773*n^2*(8*2^(2*r)) := Nat.mul_le_mul_left _ sUpper
    _ = _ := by ring
  have cap : B.card ≤ (22184*262144)*n^4 := calc
    _ ≤ (22184*n*n)*2^(2*r) := size
    _ ≤ (22184*n*n)*(262144*n^2) := Nat.mul_le_mul_left _ powCap
    _ = _ := by ring
  have rows : B.card ≤ 2^(2*(2*r)) := calc
    _ ≤ (22184*n*n)*2^(2*r) := size
    _ ≤ 2^(2*r)*2^(2*r) := Nat.mul_le_mul_right _ sizeGirth
    _ = _ := by rw [← pow_add,show 2*r+2*r=2*(2*r) by omega]
  have logBound := (Nat.log2_lt (by omega : B.card≠0)).2
    (rows.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have girth : NoShort (B.card.log2/2) B := by
    intro l cycle
    exact long l (by omega)
  exact ⟨B,q,A,tap,cap,connected,girth,qThree,half,banks,degree,matching,
    injective,affineImage,projects,vertexLifts⟩

end PEqualNP.ResolutionCover.MatchingStarCNF
