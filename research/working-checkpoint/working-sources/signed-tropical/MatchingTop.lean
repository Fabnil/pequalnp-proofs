import CliqueMatching
import RealCircuit

namespace PEqualNP.SignedTropical

open PEqualNP.MonotoneMatching
open PEqualNP.Outside.L_meta_61145 (Triple Switch IsActive BoardValid)
open scoped BigOperators

variable {n h s gates : Nat}

/-- The fixed board uses the same row indices as the clique projection. -/
theorem mem_enabledRows_at (B : Finset Triple) (X : Fin B.card → Bool) (t : ↥B) :
    t.val ∈ enabledRows B X ↔ X ((boardRows B).symm t) = true := by
  constructor
  · intro hit
    obtain ⟨i,atRow,on⟩ := mem_enabledRows.mp hit
    have same : boardRows B i = t := Subtype.ext atRow
    have index : i = (boardRows B).symm t := by
      simpa using congrArg (boardRows B).symm same
    rwa [← index]
  · intro on
    exact mem_enabledRows.mpr ⟨(boardRows B).symm t,
      congrArg Subtype.val ((boardRows B).apply_symm_apply t),on⟩

theorem enabledRows_sub_board (B : Finset Triple) (X : Fin B.card → Bool) : enabledRows B X ⊆ B := by
  intro t ht
  obtain ⟨i,rfl,_⟩ := mem_enabledRows.mp ht
  exact (boardRows B i).property

@[simp] theorem enabledRows_all (B : Finset Triple) : enabledRows B (fun _ => true) = B := by
  apply Finset.Subset.antisymm (enabledRows_sub_board B _)
  intro t ht
  exact (mem_enabledRows_at B _ ⟨t,ht⟩).mpr rfl

/-- The weight of a cover is the number of its enabled rows. -/
noncomputable def maskScore (B : Finset Triple) (X : Fin B.card → Bool) (W : Finset Triple) : ℝ :=
  ∑ t ∈ W, if t ∈ enabledRows B X then 1 else 0

theorem maskScore_eq_filter_card (B : Finset Triple) (X : Fin B.card → Bool) (W : Finset Triple) :
    maskScore B X W = ((W.filter (fun t => t ∈ enabledRows B X)).card : ℝ) := by
  unfold maskScore
  rw [← Finset.sum_filter]
  simp

theorem maskScore_le_card (B : Finset Triple) (X : Fin B.card → Bool) (W : Finset Triple) :
    maskScore B X W ≤ (W.card : ℝ) := by
  rw [maskScore_eq_filter_card]
  exact_mod_cast Finset.card_filter_le W (fun t => t ∈ enabledRows B X)

theorem maskScore_eq_card_iff (B : Finset Triple) (X : Fin B.card → Bool) (W : Finset Triple) :
    maskScore B X W = (W.card : ℝ) ↔ W ⊆ enabledRows B X := by
  rw [maskScore_eq_filter_card, Nat.cast_inj]
  exact Finset.card_filter_eq_iff

theorem maskScore_all (B W : Finset Triple) (sub : W ⊆ B) :
    maskScore B (fun _ => true) W = (W.card : ℝ) :=
  (maskScore_eq_card_iff B _ W).mpr (by simpa using sub)

/-- Perfect covers of the fixed board are the candidates for every weighted objective. -/
def cliqueCover (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) (W : Finset Triple) : Prop :=
  W ⊆ cliqueBoard hs K n k ∧ BoardValid (clauseAnnex n s k) (cliqueMenu n k) W

noncomputable def fullScore (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) : Nat :=
  ((cliqueBoard hs K n k).image (fun t => t 0)).card

/-- Exactness fixes the cardinality of every cover of the trimmed board. -/
theorem cover_card (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) {W : Finset Triple}
    (ok : cliqueCover hs K k W) : W.card = fullScore hs K k := by
  classical
  let B := cliqueBoard hs K n k
  let labels := B.image (fun t => t 0)
  have maps : (W : Set Triple).MapsTo (fun t => t 0) labels := by
    intro t ht
    exact Finset.mem_image_of_mem (fun a : Triple => a 0) (ok.1 ht)
  change W.card = labels.card
  rw [Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ = ∑ _ ∈ labels, 1 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨t,ht,atLabel⟩ := Finset.mem_image.mp hj
      have active : IsActive (clauseAnnex n s k) (cliqueMenu n k) 0 j := by
        change t ∈ cliqueBoard hs K n k at ht
        unfold cliqueBoard trimBoard at ht
        have asked := (Finset.mem_filter.mp ht).2 0
        change IsActive (clauseAnnex n s k) (cliqueMenu n k) 0 (t 0) at asked
        rwa [atLabel] at asked
      have count := ok.2 0 j
      rw [ite_eq_left active] at count
      have same : (W.filter (fun a => a 0 = j)) =
          @Finset.filter Triple (fun a => a 0 = j) (fun _ => Classical.propDecidable _) W := by
        ext a
        simp only [Finset.mem_filter]
      rw [same]
      exact count
    _ = labels.card := by simp

/-- The complete graph has a clique of size `k`, yielding an unrestricted cover. -/
theorem cliqueCover_exists (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) :
    ∃ W, cliqueCover hs K k W := by
  let choose (i : Fin n) : Bool := decide (i.val < k.val)
  have cap : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  let embedding : Fin k.val ↪ Fin n :=
    ⟨Fin.castLE cap,fun _ _ same => Fin.ext (congrArg (fun i : Fin n => i.val) same)⟩
  have selected : Selected choose = Finset.univ.map embedding := by
    ext i
    constructor
    · intro hi
      have hit : i.val < k.val := of_decide_eq_true (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨⟨i.val,hit⟩,Finset.mem_univ _,Fin.ext rfl⟩
    · intro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true j.isLt⟩
  have complete : IsClique k (fun _ => true) choose := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    rw [selected,Finset.card_map]
    simp
  let W := (clique_covers_equiv hs K k (fun _ => true)).symm ⟨choose,complete⟩
  exact ⟨W.val,W.property.1.trans (restrictBoard_subset _ _ _),W.property.2⟩

theorem matchingInput_all (hs : 0 < s) (K : Switch h s) (k : Fin (n+1)) :
    MatchingInput hs K k (fun _ => true) := by
  obtain ⟨W,ok⟩ := cliqueCover_exists hs K k
  exact ⟨W,by simpa using ok.1,ok.2⟩

/-- On each mask, the circuit returns the attained maximum weight over the full board. -/
def ExactMatchingScore (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) : Prop :=
  ∀ X, (∀ W, cliqueCover hs K k W →
      maskScore (cliqueBoard hs K n k) X W ≤ eval C (binary X) C.output) ∧
    ∃ W, cliqueCover hs K k W ∧ eval C (binary X) C.output = maskScore (cliqueBoard hs K n k) X W

/-- One-sided threshold promises suffice for extracting the matching predicate. -/
def MatchingTopAccuracy (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) : Prop :=
  eval C (fun _ => 1) C.output ≤ (fullScore hs K k : ℝ) ∧
  (∀ X, MatchingInput hs K k X → (fullScore hs K k : ℝ) ≤ eval C (binary X) C.output) ∧
  ∀ X, ¬ MatchingInput hs K k X → eval C (binary X) C.output < (fullScore hs K k : ℝ)

theorem exactMatchingScore_accuracy (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (correct : ExactMatchingScore hs K k C) :
    MatchingTopAccuracy hs K k C := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨W,ok,value⟩ := (correct (fun _ => true)).2
    change eval C (fun _ => 1) C.output = maskScore (cliqueBoard hs K n k) (fun _ => true) W at value
    simp only [value,maskScore_all _ _ ok.1,cover_card hs K k ok,le_refl]
  · rintro X ⟨W,allowed,valid⟩
    have ok : cliqueCover hs K k W :=
      ⟨allowed.trans (enabledRows_sub_board _ X),valid⟩
    have bound := (correct X).1 W ok
    rw [(maskScore_eq_card_iff _ _ _).mpr allowed,cover_card hs K k ok] at bound
    exact bound
  · intro X noCover
    obtain ⟨W,ok,value⟩ := (correct X).2
    have strict : maskScore (cliqueBoard hs K n k) X W < (W.card : ℝ) := by
      apply lt_of_le_of_ne (maskScore_le_card _ _ _)
      intro same
      exact noCover ⟨W,(maskScore_eq_card_iff _ _ _).mp same,ok.2⟩
    rwa [← value,cover_card hs K k ok] at strict

/-- Reaching the all-one output value recognizes feasibility of the enabled subboard. -/
theorem clique_top_iff_matchingInput (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (accurate : MatchingTopAccuracy hs K k C)
    (X : Fin (cliqueBoard hs K n k).card → Bool) : C.Top X C.output ↔ MatchingInput hs K k X := by
  have lower := accurate.2.1 (fun _ => true) (matchingInput_all hs K k)
  change (fullScore hs K k : ℝ) ≤ eval C (fun _ => 1) C.output at lower
  have allValue := le_antisymm accurate.1 lower
  change eval C (binary X) C.output = eval C (fun _ => 1) C.output ↔ _
  rw [allValue]
  constructor
  · intro value
    by_contra noCover
    exact (ne_of_lt (accurate.2.2 X noCover)) value
  · intro yes
    have upper := eval_mono C (binary_le_one X) C.output
    rw [allValue] at upper
    exact le_antisymm upper (accurate.2.1 X yes)

theorem clique_top_iff_of_exact (hs : 0 < s) (K : Switch h s) (k : Fin (n+1))
    (C : Circuit (cliqueBoard hs K n k).card gates) (correct : ExactMatchingScore hs K k C)
    (X : Fin (cliqueBoard hs K n k).card → Bool) : C.Top X C.output ↔ MatchingInput hs K k X :=
  clique_top_iff_matchingInput hs K k C (exactMatchingScore_accuracy hs K k C correct) X

end PEqualNP.SignedTropical
