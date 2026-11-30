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
open Polytope (point matchingPolytope readCoordinates averageRead averageRead_image_eq_convexHull)

private abbrev PerfectFlags (m : ℕ) := {x : Edge (m+1) → Bool // PerfectFlag x}

/-- The perfect matching polytope of the complete graph on `m+1` vertices. -/
noncomputable def PerfectMatchingPolytope (m : ℕ) : Set (Edge (m+1) → ℝ) :=
  convexHull ℝ (Set.range fun x : PerfectFlags m => point x.val)

/-- Every edge coordinate is repeated once for each row of a switch mode. -/
noncomputable def ReplicatedPerfectMatchingPolytope (m s : ℕ) :
    Set ((Edge (m+1) × Fin s) → ℝ) :=
  convexHull ℝ (Set.range fun x : PerfectFlags m => fun p : Edge (m+1) × Fin s => point x.val p.1)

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

/-- The affine flags before padding or connecting the occurrence board. -/
noncomputable def matchingOccurrenceAffine (m : ℕ) {h s : ℕ} (hs : 0 < s) (S : Switch h s) :
    (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥(occurrenceBoard hs S (formula m)) → ℝ) :=
  (trimmedFlagAffine hs S (formula m)).comp (matchingOldLinear m).toAffineMap

theorem matchingOccurrenceAffine_image (m : ℕ) (even : Even (m+1)) {h s : ℕ}
    (hs : 0 < s) (S : Switch h s) : matchingOccurrenceAffine m hs S '' PerfectMatchingPolytope m =
      matchingPolytope (occurrenceBoard hs S (formula m)) :=
  trimmed_matchingPolytope_affine_image hs S (formula m) (source_satisfiable_even m even)
    (fun x : PerfectFlags m => point x.val) sourceModel (sourceModel_surjective m)
    (matchingOldLinear m).toAffineMap (matchingOldAffine_tracks m)

theorem matchingOccurrenceAffine_lifts (m : ℕ) {h s : ℕ} (hs : 0 < s) (S : Switch h s)
    (x : Edge (m+1) → Bool) (perfect : PerfectFlag x) :
    ∃ b, Satisfies b (perfectCNF (occurrenceBoard hs S (formula m))) ∧
      matchingOccurrenceAffine m hs S (point x) = point b := by
  let a := sourceModel (m := m) ⟨x,perfect⟩
  refine ⟨canonicalTrimmedFlags hs S (formula m) a, canonicalTrimmedFlags_satisfies hs S (formula m) a, ?_⟩
  change trimmedFlagAffine hs S (formula m) ((matchingOldLinear m).toAffineMap (point x)) = _
  rw [matchingOldAffine_tracks m (⟨x,perfect⟩ : PerfectFlags m), trimmedFlagAffine_apply_canonical]

/-- An arbitrary switch gives a connected, balanced degree-three matching
board with a distinct copy of each edge at every switch position. -/
theorem matching_affine_switch_half_board_with_replicas (m : ℕ) (even : Even (m+1))
    {h s : ℕ} (hs : 0 < s) (S : Switch h s) :
    ∃ (B : Finset Triple) (q : ℕ)
      (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ)) (tap : Edge (m+1) × Fin s → ↥B),
      (m+1)^2*s ≤ B.card ∧ B.card ≤ 2773*(m+1)^2*s ∧ BoardConnected B ∧ NoShort h B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ A '' PerfectMatchingPolytope m = matchingPolytope B ∧
      readCoordinates tap '' matchingPolytope B = ReplicatedPerfectMatchingPolytope m s ∧
      averageRead tap '' matchingPolytope B = PerfectMatchingPolytope m ∧
      (∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b) := by
  have vPos : 0 < Fintype.card (Var m) := by rw [variable_count]; positivity
  have sat := source_satisfiable_even m even
  obtain ⟨B,q,extension,rawRead,rawLower,upper,connected,long,qThree,half,banks,degree,matching,
    readInjective,projects⟩ :=
    Polytope.switch_replica_cnf_read_board_with_extension (formula m) vPos
      (fun i => (clause_width m i).1) hs S sat
  have lower : (m+1)^2*s ≤ B.card := by
    apply le_trans _ rawLower
    apply Nat.mul_le_mul_right
    rw [variable_count]
    exact Nat.le_add_left _ _
  have bound : B.card ≤ 2773*(m+1)^2*s := calc
    _ ≤ 252*(Fintype.card (Var m)+PEqualNP.SparseTriples.occurrences (lengths m))*s+1 := upper
    _ ≤ 252*(11*(m+1)^2)*s+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right s (Nat.mul_le_mul_left 252 (slot_count_le m))) 1
    _ = 2772*((m+1)^2*s)+1 := by ring
    _ ≤ 2772*((m+1)^2*s)+(m+1)^2*s :=
      Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity)) _
    _ = _ := by ring
  let trimmedMap := matchingOccurrenceAffine m hs S
  have trimmedImage :
      trimmedMap '' PerfectMatchingPolytope m = matchingPolytope (occurrenceBoard hs S (formula m)) :=
    matchingOccurrenceAffine_image m even hs S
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
    obtain ⟨b, valid, maps⟩ := matchingOccurrenceAffine_lifts m hs S x perfect
    refine ⟨extension.extend b,extension.extend_satisfies valid,?_⟩
    change fixedMap (trimmedMap (point x)) = _
    rw [show trimmedMap (point x) = point b from maps]
    exact extension.flagAffine_apply_point b
  let select (p : Edge (m+1) × Fin s) : Fin (Fintype.card (Var m)) × Fin s :=
    (edgeIndex m p.1,p.2)
  have selectInjective : Function.Injective select := by
    intro p u same
    have sameCopy := congrArg (fun u : Fin (Fintype.card (Var m)) × Fin s => u.2) same
    exact Prod.ext ((edgeIndex m).injective (congrArg Prod.fst same)) sameCopy
  let tap := rawRead ∘ select
  have compose : readCoordinates tap '' matchingPolytope B =
      readCoordinates select '' (readCoordinates rawRead '' matchingPolytope B) := by
    rw [Set.image_image]
    rfl
  have duplicateImage :
      readCoordinates tap '' matchingPolytope B = ReplicatedPerfectMatchingPolytope m s := by
    rw [compose, projects, LinearMap.image_convexHull, ReplicatedPerfectMatchingPolytope]
    congr 1
    ext y
    constructor
    · rintro ⟨_,⟨⟨a,fit⟩,rfl⟩,rfl⟩
      have perfect := ((source_satisfies_iff m a).mp fit).1
      exact ⟨⟨read m a,perfect⟩,rfl⟩
    · rintro ⟨⟨x,perfect⟩,rfl⟩
      refine ⟨_,⟨sourceModel ⟨x,perfect⟩,rfl⟩,?_⟩
      change (fun p : Edge (m+1) × Fin s => point (read m (fillEncoded m x)) p.1) =
        fun p => point x p.1
      rw [read_fillEncoded]
  have averageImage : averageRead tap '' matchingPolytope B = PerfectMatchingPolytope m :=
    averageRead_image_eq_convexHull tap hs (matchingPolytope B)
      (fun x : PerfectFlags m => point x.val) duplicateImage
  exact ⟨B,q,A,tap,lower,bound,connected,long,qThree,half,banks,degree,matching,
    readInjective.comp selectInjective,affineImage,duplicateImage,averageImage,vertexLifts⟩

private theorem read_one_replica_image (m : ℕ) {s : ℕ} {B : Finset Triple}
    (tap : Edge (m+1) × Fin s → ↥B) (j : Fin s)
    (projects : readCoordinates tap '' matchingPolytope B = ReplicatedPerfectMatchingPolytope m s) :
    readCoordinates (fun e => tap (e,j)) '' matchingPolytope B = PerfectMatchingPolytope m := by
  let select (e : Edge (m+1)) : Edge (m+1) × Fin s := (e,j)
  have compose : readCoordinates (tap ∘ select) '' matchingPolytope B =
      readCoordinates select '' (readCoordinates tap '' matchingPolytope B) := by
    rw [Set.image_image]
    rfl
  change readCoordinates (tap ∘ select) '' matchingPolytope B = _
  rw [compose, projects, ReplicatedPerfectMatchingPolytope, LinearMap.image_convexHull,
    PerfectMatchingPolytope]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,rfl⟩

private theorem read_one_replica_injective {m s : ℕ} {B : Finset Triple}
    {tap : Edge (m+1) × Fin s → ↥B} (injective : Function.Injective tap) (j : Fin s) :
    Function.Injective (fun e => tap (e,j)) :=
  fun _ _ same => congrArg Prod.fst (injective same)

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
  obtain ⟨B,q,A,tap,_,upper,connected,long,qThree,half,banks,degree,matching,injective,
    affineImage,projects,_,vertexLifts⟩ := matching_affine_switch_half_board_with_replicas m even hs S
  let j : Fin s := ⟨0,hs⟩
  exact ⟨B,q,A,fun e => tap (e,j),upper,connected,long,qThree,half,banks,degree,matching,
    read_one_replica_injective injective j,affineImage,read_one_replica_image m tap j projects,
    vertexLifts⟩

private theorem board_card_le_switch_power {m s r T : ℕ}
    (upper : T ≤ 2773*(m+1)^2*s) (sUpper : s ≤ 8*2^(2*r)) :
    T ≤ 22184*(m+1)^2*2^(2*r) := calc
  _ ≤ 2773*(m+1)^2*(8*2^(2*r)) := upper.trans (Nat.mul_le_mul_left _ sUpper)
  _ = _ := by ring

/-- The switch parameter controls the number of edge copies and the girth
relative to the actual size of the connected board. -/
theorem matching_affine_switch_half_board_with_log_replicas (m r : ℕ) (even : Even (m+1))
    (rPos : 0 < r) (sizeGirth : 22184*(m+1)^2 ≤ 2^(2*r)) :
    ∃ (s : ℕ) (B : Finset Triple) (q : ℕ)
      (A : (Edge (m+1) → ℝ) →ᵃ[ℝ] (↥B → ℝ)) (tap : Edge (m+1) × Fin s → ↥B),
      2^r ≤ s ∧ s ≤ 8*2^(2*r) ∧ (m+1)^2*s ≤ B.card ∧ B.card ≤ 2773*(m+1)^2*s ∧
      r ≤ B.card.log2 ∧ B.card.log2 ≤ 4*r ∧ BoardConnected B ∧ NoShort (B.card.log2/2) B ∧
      3 ≤ q ∧ B.card = 2*q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      Function.Injective tap ∧ A '' PerfectMatchingPolytope m = matchingPolytope B ∧
      readCoordinates tap '' matchingPolytope B = ReplicatedPerfectMatchingPolytope m s ∧
      averageRead tap '' matchingPolytope B = PerfectMatchingPolytope m ∧
      (∀ x, PerfectFlag x → ∃ b, Satisfies b (perfectCNF B) ∧ A (point x) = point b) := by
  obtain ⟨s,sLower,sUpper,⟨S⟩⟩ := switch_exists_with_moore r rPos
  have hs : 0 < s := (by positivity : 0 < (2:ℕ)^r).trans_le sLower
  obtain ⟨B,q,A,tap,lower,upper,connected,long,qThree,half,banks,degree,matching,injective,
    affineImage,projects,averageImage,vertexLifts⟩ :=
    matching_affine_switch_half_board_with_replicas m even hs S
  have sLeCard : s ≤ B.card := by
    calc
      _ = 1*s := (one_mul s).symm
      _ ≤ (m+1)^2*s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt (by positivity))
      _ ≤ _ := lower
  have nonzero : B.card ≠ 0 := by omega
  have logLower : r ≤ B.card.log2 := (Nat.le_log2 nonzero).mpr (sLower.trans sLeCard)
  have size : B.card ≤ 2^(4*r) := calc
    _ ≤ 22184*(m+1)^2*2^(2*r) := board_card_le_switch_power (m := m) upper sUpper
    _ ≤ 2^(2*r)*2^(2*r) := Nat.mul_le_mul_right _ sizeGirth
    _ = _ := by rw [← pow_add,show 2*r+2*r=4*r by omega]
  have logUpper : B.card.log2 ≤ 4*r := by
    have below := (Nat.log2_lt nonzero).mpr
      (size.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
    omega
  have girth : NoShort (B.card.log2/2) B := by
    intro l cycle
    exact long l (by omega)
  exact ⟨s,B,q,A,tap,sLower,sUpper,lower,upper,logLower,logUpper,connected,girth,qThree,half,
    banks,degree,matching,injective,affineImage,projects,averageImage,vertexLifts⟩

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
  have sizeGirth : 22184*n^2 ≤ 2^(2*r) := calc
    _ = 22184*n*n := by ring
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
  obtain ⟨s,B,q,A,tap,sLower,sUpper,_,upper,_,_,connected,girth,qThree,half,banks,degree,matching,
    injective,affineImage,projects,_,vertexLifts⟩ :=
    matching_affine_switch_half_board_with_log_replicas m r even rPos sizeGirth
  have cap : B.card ≤ (22184*262144)*n^4 := calc
    _ ≤ 22184*n^2*2^(2*r) := board_card_le_switch_power (m := m) upper sUpper
    _ ≤ 22184*n^2*(262144*n^2) := Nat.mul_le_mul_left _ powCap
    _ = _ := by ring
  let j : Fin s := ⟨0,(by positivity : 0 < (2:ℕ)^r).trans_le sLower⟩
  exact ⟨B,q,A,fun e => tap (e,j),cap,connected,girth,qThree,half,banks,degree,matching,
    read_one_replica_injective injective j,affineImage,read_one_replica_image m tap j projects,
    vertexLifts⟩

end PEqualNP.ResolutionCover.MatchingStarCNF
