import PerfectCoverJointHardness

/-!
# Linear formulations of balanced perfect 3DM polytopes

The matching polytope projects by coordinate reads to the satisfying-assignment
polytope of a satisfiable CNF. The incidence-girth cutoff, degree bound, and
balanced parts hold on the ordinary perfect matching board.

The correlation example includes a proof of the inequality bound by the
Kaibel–Weltge rectangle argument (arXiv:1307.3543). The stable set example
transfers an input inequality lower bound with explicit size parameters.
-/
namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand)
open PEqualNP.Outside.L_meta_61145
  (Switch BoardValid all_covers concreteCover encodeEmb readBoard diagonal Old)
open PEqualNP.SparseTriples (Formula cycleTrip)
open PEqualNP.SparseDegree (count width enum E menu fromIndex toIndex old_iff mem_fromIndex from_to to_from)

private noncomputable def counts (W : Finset Triple) (need : Label → Prop) : Prop :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ i j, (degreeFiber W i j).card = if need (i,j) then 1 else 0

private def candidates (B : Finset Triple) (p : Label) : Finset ↥B :=
  Finset.univ.filter (fun t : ↥B => t.val p.1 = p.2)

private noncomputable def chosenRows (B : Finset Triple) (flags : ↥B → Bool) : Finset Triple :=
  (Finset.univ.filter (fun t => flags t = true)).image Subtype.val

private theorem chosen_subset (B : Finset Triple) (flags : ↥B → Bool) : chosenRows B flags ⊆ B := by
  intro t ht
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ht
  exact r.property

private theorem mem_chosen {B : Finset Triple} (flags : ↥B → Bool) (t : ↥B) :
    t.val ∈ chosenRows B flags ↔ flags t = true := by
  constructor
  · intro hit
    obtain ⟨r,hr,same⟩ := Finset.mem_image.mp hit
    have eq : r = t := Subtype.ext same
    exact eq ▸ (Finset.mem_filter.mp hr).2
  · intro yes
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩,rfl⟩

private theorem chosen_of_cover (B : Finset Triple) {W : Finset Triple} (sub : W ⊆ B) :
    chosenRows B (fun t => decide (t.val ∈ W)) = W := by
  ext t
  constructor
  · intro hit
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hit
    exact of_decide_eq_true (Finset.mem_filter.mp hr).2
  · intro hit
    exact (mem_chosen (fun r => decide (r.val ∈ W)) ⟨t,sub hit⟩).mpr (decide_eq_true hit)

private theorem count_chosen (B : Finset Triple) (flags : ↥B → Bool) (p : Label) :
    ((candidates B p).filter (fun t => flags t = true)).card =
      (degreeFiber (chosenRows B flags) p.1 p.2).card := by
  unfold degreeFiber chosenRows candidates
  rw [Finset.filter_image,Finset.card_image_of_injective _ Subtype.val_injective]
  simp only [Finset.filter_filter,and_comm]

private theorem flags_iff_counts (B : Finset Triple) (need : Label → Prop) (flags : ↥B → Bool) :
    Satisfies flags (boardCNF B need) ↔ counts (chosenRows B flags) need := by
  classical
  have iffCounts := satisfies_cover_iff flags (candidates B) need
  constructor
  · intro sat i j
    have count := iffCounts.mp sat (i,j)
    rw [count_chosen] at count
    exact count
  · intro count
    apply iffCounts.mpr
    intro p
    rw [count_chosen]
    exact count p.1 p.2

private theorem counts_congr {W : Finset Triple} {need need' : Label → Prop}
    (same : ∀ p, need p ↔ need' p) (h : counts W need) : counts W need' := by
  intro i j
  have old := h i j
  by_cases asked : need (i,j)
  · rw [ite_eq_left ((same (i,j)).mp asked)]
    rwa [ite_eq_left asked] at old
  · rw [ite_eq_right (fun yes => asked ((same (i,j)).mpr yes))]
    rwa [ite_eq_right asked] at old

private theorem cover_subset_trim {B W : Finset Triple} {need : Label → Prop}
    (sub : W ⊆ B) (h : counts W need) : W ⊆ trimBoard B need := by
  intro t ht
  refine mem_trimBoard.mpr ⟨sub ht,fun i => ?_⟩
  by_contra absent
  have mem : t ∈ degreeFiber W i (t i) := mem_degreeFiber.mpr ⟨ht,rfl⟩
  have positive := Finset.card_pos.mpr ⟨t,mem⟩
  have zero := h i (t i)
  rw [ite_eq_right absent] at zero
  omega

private theorem trim_required_of_counts {B W : Finset Triple} {need : Label → Prop}
    (sub : W ⊆ B) (h : counts W need) (p : Label) : incident (trimBoard B need) p ↔ need p := by
  rcases p with ⟨i,j⟩
  constructor
  · rintro ⟨t,ht,eq⟩
    change t i = j at eq
    rw [← eq]
    exact (mem_trimBoard.mp ht).2 i
  · intro asked
    have one := h i j
    rw [ite_eq_left asked] at one
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (degreeFiber W i j).card by omega)
    obtain ⟨chosen,eq⟩ := mem_degreeFiber.mp ht
    exact ⟨t,cover_subset_trim sub h chosen,eq⟩

/-- Every demanded label has an incident row after trimming if the demand is satisfiable. -/
theorem trim_required_iff_of_sat (B : Finset Triple) (need : Label → Prop)
    (sat : Satisfiable (boardCNF B need)) (p : Label) : incident (trimBoard B need) p ↔ need p := by
  obtain ⟨flags,good⟩ := sat
  exact trim_required_of_counts (chosen_subset B flags) ((flags_iff_counts B need flags).mp good) p

variable {v m h s : ℕ} {len : Fin m → ℕ}

private noncomputable def tapIndex (F : Formula v m len) (i : Fin v) : Fin (count ∅ F) :=
  (enum ∅ F).symm ⟨cycleTrip F (.inl i) true,
    PEqualNP.SparseTriples.mem_board.mpr (Or.inl ⟨.inl i,true,rfl⟩)⟩

private theorem tapIndex_val (F : Formula v m len) (i : Fin v) :
    (enum ∅ F (tapIndex F i)).val = cycleTrip F (.inl i) true := by
  simp [tapIndex]

private noncomputable def tapTriple (F : Formula v m len) (i : Fin v) : Triple :=
  diagonal (width v len) (tapIndex F i)

private theorem tapTriple_kept (hs : 0 < s) (S : Switch h s) (F : Formula v m len) (i : Fin v) :
    tapTriple F i ∈ trimBoard (coverBoard hs S F) (coverDemand s F) := by
  refine mem_trimBoard.mpr ⟨?_,fun j => Or.inr ?_⟩
  · exact Finset.mem_map.mpr ⟨Sum.inr (tapIndex F i),Finset.mem_univ _,rfl⟩
  · change width v len ≤ width v len + (tapIndex F i).val ∧
      width v len + (tapIndex F i).val < width v len + 3*s*count ∅ F
    have cap : count ∅ F ≤ 3*s*count ∅ F := by
      simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right (count ∅ F) (show 1 ≤ 3*s by omega)
    have valid := (tapIndex F i).isLt
    omega

/-- The coordinate of the diagonal triple recording an original variable. -/
noncomputable def tap (hs : 0 < s) (S : Switch h s) (F : Formula v m len) (i : Fin v) :
    ↥(trimBoard (coverBoard hs S F) (coverDemand s F)) :=
  ⟨tapTriple F i,tapTriple_kept hs S F i⟩

theorem tap_injective (hs : 0 < s) (S : Switch h s) (F : Formula v m len) :
    Function.Injective (tap hs S F) := by
  intro i j same
  have eq : tapTriple F i = tapTriple F j := congrArg Subtype.val same
  have label := congrFun eq (0 : Fin 3)
  change width v len + (tapIndex F i).val = width v len + (tapIndex F j).val at label
  have indices : tapIndex F i = tapIndex F j := Fin.ext (Nat.add_left_cancel label)
  have rows := congrArg (fun r => (enum ∅ F r).val) indices
  rw [tapIndex_val,tapIndex_val] at rows
  simpa [cycleTrip] using congrArg (fun t : PEqualNP.SparseTriples.Triple v len => t.1) rows

private noncomputable def readRaw (F : Formula v m len) (W : Finset Triple) :
    Finset (PEqualNP.SparseTriples.Triple v len) :=
  fromIndex ∅ F (readBoard (width v len) (count ∅ F) W)

private theorem tap_mem_iff_raw (F : Formula v m len) (W : Finset Triple) (i : Fin v) :
    tapTriple F i ∈ W ↔ cycleTrip F (.inl i) true ∈ readRaw F W := by
  unfold readRaw
  rw [mem_fromIndex]
  constructor
  · intro hit
    exact ⟨tapIndex F i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩,tapIndex_val F i⟩
  · rintro ⟨r,hr,same⟩
    have eq : r = tapIndex F i := (enum ∅ F).injective
      (Subtype.ext (same.trans (tapIndex_val F i).symm))
    subst r
    exact (Finset.mem_filter.mp hr).2

private theorem valid_iff_counts (F : Formula v m len) (W : Finset Triple) :
    BoardValid (3*s*count ∅ F) (menu (len := len) (fun _ : Fin v => false)) W ↔
      counts W (coverDemand s F) := by
  have fiber (i : Fin 3) (j : Nat) :
      @Finset.filter Triple (fun t => t i=j) (fun _ => Classical.propDecidable _) W =
      degreeFiber W i j := by
    ext t
    simp only [Finset.mem_filter,mem_degreeFiber]
  constructor
  · intro valid i j
    have h := valid i j
    rwa [fiber] at h
  · intro valid i j
    rw [fiber]
    exact valid i j

private noncomputable def readBits (F : Formula v m len) (W : Finset Triple) (i : Fin v) : Bool :=
  decide (tapTriple F i ∈ W)

private theorem raw_solves (hs : 0 < s) (S : Switch h s) (F : Formula v m len) {W : Finset Triple}
    (sub : W ⊆ coverBoard hs S F)
    (valid : BoardValid (3*s*count ∅ F) (menu (len := len) (fun _ : Fin v => false)) W) :
    PEqualNP.SparseTriples.Solves ∅ F (fun _ => false) (readBits F W) (readRaw F W) := by
  have old := (all_covers (concreteCover (E := E ∅ F) hs S) hs (fun _ => rfl)
    (menu (len := len) (fun _ : Fin v => false))).2 W sub valid
  refine ⟨?_,(old_iff ∅ F (fun _ => false) _).mp old.1,fun i => ?_⟩
  · intro t ht
    obtain ⟨r,_,rfl⟩ := (mem_fromIndex ∅ F).mp ht
    exact (enum ∅ F r).property
  · rw [readBits,decide_eq_true_eq]
    exact tap_mem_iff_raw F W i

private theorem raw_unique (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (α : Fin v → Bool) (sat : Satisfies α (sourceCNF F)) :
    ∃! W : Finset Triple, W ⊆ coverBoard hs S F ∧
      BoardValid (3*s*count ∅ F) (menu (len := len) (fun _ : Fin v => false)) W ∧
      ∀ i, tapTriple F i ∈ W ↔ α i = true := by
  let sat' : PEqualNP.SparseTriples.Satisfies ∅ F (fun _ => false) α :=
    ⟨by simp,(source_satisfies F α).mp sat⟩
  let A := PEqualNP.SparseTriples.selected F sat'
  have fills := PEqualNP.SparseTriples.selected_solves F sat'
  let R := toIndex ∅ F A
  have old : Old (E ∅ F) (menu (len := len) (fun _ : Fin v => false)) R := by
    apply (old_iff ∅ F (fun _ => false) R).mpr
    change PEqualNP.SparseTriples.Covers (fun _ => false) (fromIndex ∅ F (toIndex ∅ F A))
    rw [from_to ∅ F A fills.1]
    exact fills.2.1
  obtain ⟨W,valid,unique⟩ := (all_covers (concreteCover (E := E ∅ F) hs S) hs (fun _ => rfl)
    (menu (len := len) (fun _ : Fin v => false))).1 R old
  refine ⟨W,⟨valid.1,valid.2.1,?_⟩,?_⟩
  · intro i
    rw [tap_mem_iff_raw,readRaw,valid.2.2]
    change cycleTrip F (.inl i) true ∈ fromIndex ∅ F (toIndex ∅ F A) ↔ _
    rw [from_to ∅ F A fills.1]
    exact (fills.2.2 i).symm
  · intro Z good
    apply unique Z
    refine ⟨good.1,good.2.1,?_⟩
    have read : readBits F Z = α := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simpa [readBits] using good.2.2 i
    have solves : PEqualNP.SparseTriples.Solves ∅ F (fun _ => false) α (readRaw F Z) :=
      read ▸ raw_solves hs S F good.1 good.2.1
    have same : readRaw F Z = A := (PEqualNP.SparseTriples.solves_iff_selected sat' _).mp solves
    change readBoard (width v len) (count ∅ F) Z = toIndex ∅ F A
    rw [← same,readRaw,to_from]

theorem trim_full_of_source_sat (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (sat : Satisfiable (sourceCNF F)) (p : Label) :
    incident (trimBoard (coverBoard hs S F) (coverDemand s F)) p ↔ coverDemand s F p := by
  obtain ⟨α,sat⟩ := sat
  obtain ⟨W,valid,_⟩ := raw_unique hs S F α sat
  exact trim_required_of_counts valid.1 ((valid_iff_counts F W).mp valid.2.1) p

/-- The fixed triple coordinates read a satisfying assignment from every perfect cover. -/
theorem perfect_reads_source (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (full : ∀ p, incident (trimBoard (coverBoard hs S F) (coverDemand s F)) p ↔ coverDemand s F p)
    (flags : ↥(trimBoard (coverBoard hs S F) (coverDemand s F)) → Bool)
    (valid : Satisfies flags (perfectCNF (trimBoard (coverBoard hs S F) (coverDemand s F)))) :
    Satisfies (fun i => flags (tap hs S F i)) (sourceCNF F) := by
  let B := coverBoard hs S F
  let P := trimBoard B (coverDemand s F)
  let W := chosenRows P flags
  have hcount := (flags_iff_counts P (incident P) flags).mp valid
  have raw := (valid_iff_counts F W).mpr (counts_congr full hcount)
  have sub : W ⊆ B := (chosen_subset P flags).trans (trim_subset B (coverDemand s F))
  have sat := (source_satisfies F (readBits F W)).mpr
    (PEqualNP.SparseTriples.solves_requires_sat (raw_solves hs S F sub raw)).2
  have eq : readBits F W = fun i => flags (tap hs S F i) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [readBits,decide_eq_true_eq]
    exact mem_chosen flags (tap hs S F i)
  rwa [eq] at sat

theorem perfect_reads_source_of_sat (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (sat : Satisfiable (sourceCNF F))
    (flags : ↥(trimBoard (coverBoard hs S F) (coverDemand s F)) → Bool)
    (valid : Satisfies flags (perfectCNF (trimBoard (coverBoard hs S F) (coverDemand s F)))) :
    Satisfies (fun i => flags (tap hs S F i)) (sourceCNF F) :=
  perfect_reads_source hs S F (trim_full_of_source_sat hs S F sat) flags valid

/-- Every satisfying assignment has a unique perfect cover with those coordinates. -/
theorem source_lifts_perfect_unique (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (α : Fin v → Bool) (sat : Satisfies α (sourceCNF F)) :
    ∃! flags : ↥(trimBoard (coverBoard hs S F) (coverDemand s F)) → Bool,
      Satisfies flags (perfectCNF (trimBoard (coverBoard hs S F) (coverDemand s F))) ∧
      ∀ i, flags (tap hs S F i) = α i := by
  let B := coverBoard hs S F
  let P := trimBoard B (coverDemand s F)
  obtain ⟨W,valid,unique⟩ := raw_unique hs S F α sat
  have hcount := (valid_iff_counts F W).mp valid.2.1
  have full := trim_required_of_counts valid.1 hcount
  have sub : W ⊆ P := cover_subset_trim valid.1 hcount
  let flags (t : ↥P) : Bool := decide (t.val ∈ W)
  have chosen : chosenRows P flags = W := chosen_of_cover P sub
  have satFlags : Satisfies flags (perfectCNF P) := by
    apply (flags_iff_counts P (incident P) flags).mpr
    rw [chosen]
    exact counts_congr (fun p => (full p).symm) hcount
  refine ⟨flags,⟨satFlags,fun i => ?_⟩,?_⟩
  · apply Bool.eq_iff_iff.mpr
    simpa [flags,tap] using valid.2.2 i
  · intro other good
    let Z := chosenRows P other
    have countZ := (flags_iff_counts P (incident P) other).mp good.1
    have raw := (valid_iff_counts F Z).mpr (counts_congr full countZ)
    have subZ : Z ⊆ B := (chosen_subset P other).trans (trim_subset B (coverDemand s F))
    have sameZ : Z = W := by
      apply unique Z
      refine ⟨subZ,raw,fun i => ?_⟩
      change (tap hs S F i).val ∈ chosenRows P other ↔ α i = true
      rw [mem_chosen,good.2 i]
    funext t
    apply Bool.eq_iff_iff.mpr
    have hit := mem_chosen other t
    change t.val ∈ Z ↔ other t = true at hit
    rw [sameZ] at hit
    simpa [flags] using hit.symm

theorem source_lifts_perfect (hs : 0 < s) (S : Switch h s) (F : Formula v m len)
    (α : Fin v → Bool) (sat : Satisfies α (sourceCNF F)) :
    ∃ flags : ↥(trimBoard (coverBoard hs S F) (coverDemand s F)) → Bool,
      Satisfies flags (perfectCNF (trimBoard (coverBoard hs S F) (coverDemand s F))) ∧
      ∀ i, flags (tap hs S F i) = α i :=
  (source_lifts_perfect_unique hs S F α sat).exists

end PEqualNP.ResolutionCover.PerfectCover

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity
open PerfectCover (perfectCNF Triple)

variable {U V : Type}

/-- The real indicator vector of a Boolean assignment. -/
noncomputable def point (b : V → Bool) : V → ℝ :=
  fun v => if b v then 1 else 0

/-- The indicator vectors of the satisfying assignments. -/
noncomputable def satPoints (F : Set (Clause V)) : Set (V → ℝ) :=
  point '' {b | Satisfies b F}

noncomputable def satPolytope (F : Set (Clause V)) : Set (V → ℝ) :=
  convexHull ℝ (satPoints F)

/-- The convex hull of selections covering each vertex exactly once. -/
noncomputable def matchingPolytope (B : Finset Triple) : Set (↥B → ℝ) :=
  satPolytope (perfectCNF B)

/-- Read a fixed list of coordinates, allowing the same coordinate to be read more than once. -/
def readCoordinates (tap : V → U) : (U → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x v := x (tap v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem point_read (tap : V → U) (b : U → Bool) :
    readCoordinates tap (point b) = point (fun v => b (tap v)) := rfl

/-- A linear extended formulation with r inequalities. Equations specify the affine
subspace and are free. The projection to the original coordinates may be affine. -/
structure LinearFormulation (P : Set (V → ℝ)) (r : Nat) where
  dimension : Nat
  equations : Nat
  le : Fin r → ((Fin dimension → ℝ) →ᵃ[ℝ] ℝ)
  eq : Fin equations → ((Fin dimension → ℝ) →ᵃ[ℝ] ℝ)
  projection : (Fin dimension → ℝ) →ᵃ[ℝ] (V → ℝ)
  projects : projection '' {z | (∀ i, le i z ≤ 0) ∧ ∀ j, eq j z = 0} = P

/-- Compose affine projections without adding inequalities or equations. -/
noncomputable def LinearFormulation.project {P : Set (U → ℝ)} {Q : Set (V → ℝ)} {r : Nat}
    (E : LinearFormulation P r) (f : (U → ℝ) →ᵃ[ℝ] (V → ℝ)) (same : f '' P = Q) :
    LinearFormulation Q r where
  dimension := E.dimension
  equations := E.equations
  le := E.le
  eq := E.eq
  projection := f.comp E.projection
  projects := by
    calc
      _ = f '' (E.projection '' _) := (Set.image_image _ _ _).symm
      _ = f '' P := congrArg (Set.image f) E.projects
      _ = Q := same

/-- Inequality lower bounds can be pulled back along any affine projection. -/
theorem inequality_bound_of_projection {P : Set (U → ℝ)} {Q : Set (V → ℝ)}
    (f : (U → ℝ) →ᵃ[ℝ] (V → ℝ)) (same : f '' P = Q) {L : ℝ}
    (hard : ∀ r : Nat, LinearFormulation Q r → L ≤ (r : ℝ)) :
    ∀ r : Nat, LinearFormulation P r → L ≤ (r : ℝ) :=
  fun r E => hard r (E.project f same)

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity
open PEqualNP.SparseTriples (Formula occurrences slots budget)
open PEqualNP.ResolutionCover.PerfectCover
open PEqualNP.ResolutionCover.HighGirth (coverBoard coverDemand coverBoard_card coverBoard_degree coverBoard_long)
open PEqualNP.Outside.L_meta_61145 (NoShort switch_exists)
open PEqualNP.SparseDegree (count)

variable {U V : Type}

theorem satPolytope_reads (F : Set (Clause U)) (G : Set (Clause V)) (tap : V → U)
    (sound : ∀ b, Satisfies b F → Satisfies (fun j => b (tap j)) G)
    (complete : ∀ a, Satisfies a G → ∃ b, Satisfies b F ∧ ∀ j, b (tap j) = a j) :
    readCoordinates tap '' satPolytope F = satPolytope G := by
  unfold satPolytope
  rw [(readCoordinates tap).image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,sound b hb,(point_read tap b).symm⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hb,same⟩ := complete a ha
    refine ⟨point b,⟨b,hb,rfl⟩,?_⟩
    rw [point_read, show (fun j => b (tap j)) = a from funext same]

theorem sourceCNF_indexed {n : Nat} (C : Finset (Clause (Fin n))) :
    sourceCNF (ClauseIndex.formula C) = (↑C : Set (Clause (Fin n))) := by
  ext A
  change (∃ j, Finset.univ.image (ClauseIndex.formula C j) = A) ↔ A ∈ C
  simp only [← ClauseIndex.row_eq_image, ← ClauseIndex.mem_family_iff]

set_option maxHeartbeats 950000 in
/-- The satisfying-assignment polytope of any satisfiable occurrence-indexed CNF with
nonempty clauses is a coordinate projection of a balanced perfect 3DM polytope. -/
theorem cnf_polytope_projection {v m : Nat} {len : Fin m → Nat} (F : Formula v m len)
    (h : Nat) (hTwo : 2 ≤ h) (vpos : 0 < v) (positive : ∀ j, 0 < len j)
    (sat : Satisfiable (sourceCNF F)) :
    ∃ (B : Finset Triple) (k : Nat) (read : Fin v → ↥B),
      v ≤ B.card ∧ B.card ≤ 294*2^h*(v+occurrences len) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Function.Injective read ∧
      readCoordinates read '' matchingPolytope B = satPolytope (sourceCNF F) := by
  obtain ⟨s,hs,upper,⟨switch⟩⟩ := switch_exists h hTwo
  let B := coverBoard hs switch F
  let need := coverDemand s F
  let P := trimBoard B need
  let read := tap hs switch F
  have injective : Function.Injective read := tap_injective hs switch F
  have full : ∀ p, incident P p ↔ need p := trim_full_of_source_sat hs switch F sat
  have projected : readCoordinates read '' matchingPolytope P = satPolytope (sourceCNF F) :=
    satPolytope_reads _ _ read (perfect_reads_source hs switch F full)
      (source_lifts_perfect hs switch F)
  let k := budget v len + 3*s*count ∅ F
  have kpos : 0 < k := by
    unfold k budget slots
    omega
  have balanced (i : Fin 3) : (P.image (fun t => t i)).card = k := by
    have same : P.image (fun t => t i) = requiredLabels s F i := by
      ext j
      exact Finset.mem_image.trans ((full (i,j)).trans (mem_requiredLabels s F i j).symm)
    rw [same]
    exact card_requiredLabels s F positive i
  have minSize : v ≤ P.card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective read injective
  have switchSize : 6*s+1 ≤ 49*2^h := by
    have hp : 0 < (2:Nat)^h := by positivity
    omega
  have size : P.card ≤ 294*2^h*(v+occurrences len) := by
    have raw : count ∅ F ≤ 6*(v+occurrences len) := PEqualNP.SparseTriples.board_card ∅ F
    calc
      P.card ≤ B.card := Finset.card_le_card (trim_subset B need)
      _ = (6*s+1)*count ∅ F := coverBoard_card hs switch F
      _ ≤ (49*2^h)*(6*(v+occurrences len)) := Nat.mul_le_mul switchSize raw
      _ = _ := by ring
  exact ⟨P,k,read,minSize,size,noShort_trim (coverBoard_long hs switch F) need,kpos,balanced,
    degree_trim B need (coverBoard_degree hs switch F),injective,projected⟩

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ResolutionCover.PerfectCover (Triple)
open PEqualNP.SparseTriples (occurrences)

variable {n : Nat}

/-- Ordered adjacent pairs allow an edge set on the same coordinate type as the graph. -/
noncomputable def orientedEdges (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun e => G.Adj e.1 e.2)

@[simp] theorem mem_orientedEdges (G : SimpleGraph (Fin n)) (e : Fin n × Fin n) :
    e ∈ orientedEdges G ↔ G.Adj e.1 e.2 := by
  classical
  simp [orientedEdges]

private theorem orientedEdges_card_le (G : SimpleGraph (Fin n)) (d : Nat)
    (degree : ∀ u, (G.neighborSet u).ncard ≤ d) : (orientedEdges G).card ≤ n*d := by
  classical
  have neighborBound (u : Fin n) : (G.neighborFinset u).card ≤ d := by
    change G.degree u ≤ d
    rw [← G.ncard_neighborSet u]
    exact degree u
  let fiber (u : Fin n) := (G.neighborFinset u).image (Prod.mk u)
  have fibers : orientedEdges G = Finset.univ.biUnion fiber := by
    ext ⟨u,v⟩
    simp [fiber]
  rw [fibers]
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ : Fin n, d := Finset.sum_le_sum (fun u _ =>
      Finset.card_image_le.trans (neighborBound u))
    _ = n*d := by simp

def edgeClause (e : Fin n × Fin n) : Clause (Fin n) := {(e.1,false),(e.2,false)}

noncomputable def stableSetCNF (G : SimpleGraph (Fin n)) : Finset (Clause (Fin n)) :=
  (orientedEdges G).image edgeClause

theorem stableSetCNF_small (G : SimpleGraph (Fin n)) (C : Clause (Fin n))
    (hC : C ∈ stableSetCNF G) : C.Nonempty ∧ C.card ≤ 2 := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hC
  refine ⟨⟨(e.1,false),by simp [edgeClause]⟩,?_⟩
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem stableSetCNF_satisfies_iff (G : SimpleGraph (Fin n)) (b : Fin n → Bool) :
    Satisfies b (↑(stableSetCNF G) : Set (Clause (Fin n))) ↔
      ∀ u v, G.Adj u v → b u = false ∨ b v = false := by
  constructor
  · intro sat u v adjacent
    have inCNF : edgeClause (u,v) ∈ stableSetCNF G :=
      Finset.mem_image_of_mem _ ((mem_orientedEdges G (u,v)).mpr adjacent)
    obtain ⟨l,mem,holds⟩ := sat _ inCNF
    simp only [edgeClause,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact Or.inl holds
    · exact Or.inr holds
  · intro independent C hC
    obtain ⟨⟨u,v⟩,inEdges,rfl⟩ := Finset.mem_image.mp hC
    cases independent u v ((mem_orientedEdges G (u,v)).mp inEdges) with
    | inl left => exact ⟨(u,false),by simp [edgeClause],left⟩
    | inr right => exact ⟨(v,false),by simp [edgeClause],right⟩

/-- The convex hull of indicator vectors of independent sets of a graph. -/
noncomputable def stableSetPolytope (G : SimpleGraph (Fin n)) : Set (Fin n → ℝ) :=
  convexHull ℝ (point '' {b | ∀ u v, G.Adj u v → b u = false ∨ b v = false})

theorem stableSetCNF_polytope (G : SimpleGraph (Fin n)) :
    satPolytope (↑(stableSetCNF G) : Set (Clause (Fin n))) = stableSetPolytope G := by
  have same : {b | Satisfies b (↑(stableSetCNF G) : Set (Clause (Fin n)))} =
      {b | ∀ u v, G.Adj u v → b u = false ∨ b v = false} :=
    Set.ext (fun b => stableSetCNF_satisfies_iff G b)
  simp [satPolytope,satPoints,stableSetPolytope,same]

set_option maxHeartbeats 750000 in
/-- A degree-d graph on n vertices has its stable set polytope as a coordinate projection
of a balanced perfect 3DM polytope with n to 294(1+2d)2^h n allowed triples. -/
theorem stableSet_matching_projection (G : SimpleGraph (Fin n)) (nPos : 0 < n)
    (d h : Nat) (hTwo : 2 ≤ h) (degree : ∀ u, (G.neighborSet u).ncard ≤ d) :
    ∃ (B : Finset Triple) (k : Nat) (tap : Fin n → ↥B),
      n ≤ B.card ∧ B.card ≤ 294*(1+2*d)*2^h*n ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Function.Injective tap ∧
      readCoordinates tap '' matchingPolytope B = stableSetPolytope G := by
  let C := stableSetCNF G
  let len := ClauseIndex.lengths C
  let F := ClauseIndex.formula C
  have nonempty (j : Fin C.card) : 0 < len j :=
    Finset.card_pos.mpr (stableSetCNF_small G _ (ClauseIndex.row_mem C j)).1
  have sat : Satisfiable (sourceCNF F) := by
    change Satisfiable (sourceCNF (ClauseIndex.formula C))
    rw [sourceCNF_indexed C]
    exact ⟨fun _ => false,(stableSetCNF_satisfies_iff G _).mpr (fun _ _ _ => Or.inl rfl)⟩
  obtain ⟨B,k,tap,lower,upper,girth,kpos,parts,deg,inj,reads⟩ :=
    cnf_polytope_projection F h hTwo nPos nonempty sat
  have clauses : C.card ≤ n*d := Finset.card_image_le.trans (orientedEdges_card_le G d degree)
  have occ : occurrences len ≤ 2*C.card := by
    unfold occurrences
    calc
      _ ≤ ∑ _ : Fin C.card, 2 := Finset.sum_le_sum fun j _ =>
        (stableSetCNF_small G _ (ClauseIndex.row_mem C j)).2
      _ = _ := by simp [Nat.mul_comm]
  have size : B.card ≤ 294*(1+2*d)*2^h*n := by
    calc
      _ ≤ 294*2^h*(n+occurrences len) := upper
      _ ≤ 294*2^h*(n+2*(n*d)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have correct : readCoordinates tap '' matchingPolytope B = stableSetPolytope G := by
    rw [reads,show sourceCNF F = (↑C : Set (Clause (Fin n))) from sourceCNF_indexed C]
    exact stableSetCNF_polytope G
  exact ⟨B,k,tap,lower,size,girth,kpos,parts,deg,inj,correct⟩

/-- A bound of the form exp(c n/log n) for a stable set polytope yields an explicit
inequality bound in the number of triples. The input lower bound is a hypothesis. -/
theorem stableSet_matching_extension_bound (G : SimpleGraph (Fin n)) (nTwo : 2 ≤ n)
    (d h : Nat) (hTwo : 2 ≤ h) (degree : ∀ u, (G.neighborSet u).ncard ≤ d)
    (c : ℝ) (cpos : 0 < c)
    (hard : ∀ r : Nat, LinearFormulation (stableSetPolytope G) r →
      Real.exp (c*(n : ℝ)/Real.log n) ≤ (r : ℝ)) :
    ∃ (B : Finset Triple) (k : Nat),
      n ≤ B.card ∧ B.card ≤ 294*(1+2*d)*2^h*n ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      ∀ r : Nat, LinearFormulation (matchingPolytope B) r →
        Real.exp (c*(B.card : ℝ)/(294*(1+2*(d : ℝ))*(2 : ℝ)^h*Real.log B.card)) ≤ (r : ℝ) := by
  obtain ⟨B,k,tap,lower,size,girth,kpos,parts,deg,_,reads⟩ :=
    stableSet_matching_projection G (by omega) d h hTwo degree
  refine ⟨B,k,lower,size,girth,kpos,parts,deg,?_⟩
  intro r E
  have lifted := inequality_bound_of_projection (readCoordinates tap).toAffineMap reads hard r E
  let A : ℝ := 294*(1+2*(d : ℝ))*(2 : ℝ)^h
  have apos : 0 < A := by dsimp [A]; positivity
  have more : (n : ℝ) ≤ B.card := by exact_mod_cast lower
  have nOne : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have sourceLog : 0 < Real.log (n : ℝ) := Real.log_pos nOne
  have targetLog : 0 < Real.log (B.card : ℝ) := Real.log_pos (nOne.trans_le more)
  have logMono : Real.log (n : ℝ) ≤ Real.log (B.card : ℝ) :=
    Real.log_le_log (zero_lt_one.trans nOne) more
  have cap : (B.card : ℝ) ≤ A*(n : ℝ) := by
    dsimp [A]
    exact_mod_cast size
  have ratio :
      c*(B.card : ℝ)/(A*Real.log B.card) ≤ c*(n : ℝ)/Real.log n := by
    apply (div_le_div_iff₀ (mul_pos apos targetLog) sourceLog).mpr
    calc
      (c*(B.card : ℝ))*Real.log n ≤ (c*(A*(n : ℝ)))*Real.log n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap cpos.le) sourceLog.le
      _ ≤ (c*(A*(n : ℝ)))*Real.log B.card := mul_le_mul_of_nonneg_left logMono (by positivity)
      _ = (c*(n : ℝ))*(A*Real.log B.card) := by ring
  exact (Real.exp_le_exp.mpr ratio).trans lifted

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.CorrelationTrace

open PEqualNP.ProofComplexity
open scoped BigOperators

abbrev Pair (n : Nat) := Fin n × Fin n
abbrev Var (n : Nat) := Fin n ⊕ Pair n

def input {n : Nat} (i : Fin n) : Var n := .inl i
def output {n : Nat} (p : Pair n) : Var n := .inr p
def matrix {n : Nat} (x : Fin n → Bool) (p : Pair n) : Bool := x p.1 && x p.2

def extend {n : Nat} (x : Fin n → Bool) : Var n → Bool := Sum.elim x (matrix x)

@[simp] theorem extend_input {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    extend x (input i) = x i := rfl

@[simp] theorem extend_output {n : Nat} (x : Fin n → Bool) (p : Pair n) :
    extend x (output p) = matrix x p := rfl

private def outRequires {n : Nat} (p : Pair n) (i : Fin n) : Clause (Var n) :=
  {(output p,false),(input i,true)}

private def bothRequire {n : Nat} (p : Pair n) : Clause (Var n) :=
  {(output p,true),(input p.1,false),(input p.2,false)}

private def pairClauses {n : Nat} (p : Pair n) : Finset (Clause (Var n)) :=
  {outRequires p p.1,outRequires p p.2,bothRequire p}

/-- Pairwise AND constraints, including diagonal and ordered off-diagonal pairs. -/
def clauses (n : Nat) : Finset (Clause (Var n)) :=
  (Finset.univ : Finset (Pair n)).biUnion pairClauses

theorem var_card (n : Nat) : Fintype.card (Var n) = n+n*n := by simp [Var,Pair]

theorem clauses_card (n : Nat) : (clauses n).card ≤ 3*n*n := by
  unfold clauses
  calc
    _ ≤ ∑ p : Pair n, (pairClauses p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Pair n, 3 := Finset.sum_le_sum fun _ _ => Finset.card_le_three
    _ = _ := by simp [Pair,Nat.mul_assoc,Nat.mul_comm]

theorem clauses_small (n : Nat) (C : Clause (Var n)) (hC : C ∈ clauses n) :
    C.Nonempty ∧ C.card ≤ 3 := by
  obtain ⟨p,_,hit⟩ := Finset.mem_biUnion.mp hC
  simp only [pairClauses,Finset.mem_insert,Finset.mem_singleton] at hit
  rcases hit with rfl | rfl | rfl
  · exact ⟨⟨_,Finset.mem_insert_self _ _⟩,Finset.card_le_two.trans (by decide)⟩
  · exact ⟨⟨_,Finset.mem_insert_self _ _⟩,Finset.card_le_two.trans (by decide)⟩
  · exact ⟨⟨_,Finset.mem_insert_self _ _⟩,Finset.card_le_three⟩

private theorem mem_clauses_of_pair {n : Nat} {p : Pair n} {C : Clause (Var n)}
    (h : C ∈ pairClauses p) : C ∈ clauses n := Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,h⟩

private theorem outRequires_iff {n : Nat} (a : Var n → Bool) (p : Pair n) (i : Fin n) :
    ClauseSat a (outRequires p i) ↔ (a (output p) = true → a (input i) = true) := by
  constructor
  · rintro ⟨l,mem,val⟩ hy
    simp only [outRequires,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact (Bool.noConfusion (hy.symm.trans val))
    · exact val
  · intro follows
    cases hy : a (output p) with
    | false => exact ⟨(output p,false),Finset.mem_insert_self _ _,hy⟩
    | true => exact ⟨(input i,true),Finset.mem_insert_of_mem (Finset.mem_singleton_self _),follows hy⟩

private theorem bothRequire_iff {n : Nat} (a : Var n → Bool) (p : Pair n) :
    ClauseSat a (bothRequire p) ↔
    (a (input p.1) = true → a (input p.2) = true → a (output p) = true) := by
  constructor
  · rintro ⟨l,mem,val⟩ hleft hright
    simp only [bothRequire,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact val
    · exact (Bool.noConfusion (hleft.symm.trans val))
    · exact (Bool.noConfusion (hright.symm.trans val))
  · intro follows
    cases hleft : a (input p.1) with
    | false => exact ⟨(input p.1,false),Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),hleft⟩
    | true =>
      cases hright : a (input p.2) with
      | false => exact ⟨(input p.2,false),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),hright⟩
      | true => exact ⟨(output p,true),Finset.mem_insert_self _ _,follows hleft hright⟩

/-- The CNF has exactly the graphs of the Boolean outer-product map as satisfying assignments. -/
theorem satisfies_iff {n : Nat} (a : Var n → Bool) :
    Satisfies a (clauses n : Set (Clause (Var n))) ↔
      ∀ p, a (output p) = matrix (fun i => a (input i)) p := by
  constructor
  · intro sat p
    have left := (outRequires_iff a p p.1).mp (sat _
      (mem_clauses_of_pair (p := p) (Finset.mem_insert_self _ _)))
    have right := (outRequires_iff a p p.2).mp (sat _
      (mem_clauses_of_pair (p := p) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    have both := (bothRequire_iff a p).mp (sat _
      (mem_clauses_of_pair (p := p) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))))
    by_cases hy : a (output p) = true
    · simp [matrix,hy,left hy,right hy]
    · cases hleft : a (input p.1) <;> cases hright : a (input p.2) <;> simp_all [matrix]
  · intro matrixEq C hC
    obtain ⟨p,_,hit⟩ := Finset.mem_biUnion.mp hC
    simp only [pairClauses,Finset.mem_insert,Finset.mem_singleton] at hit
    have same := matrixEq p
    rcases hit with rfl | rfl | rfl
    · apply (outRequires_iff a p p.1).mpr
      intro h
      exact (Bool.and_eq_true_iff.mp (same.symm.trans h)).1
    · apply (outRequires_iff a p p.2).mpr
      intro h
      exact (Bool.and_eq_true_iff.mp (same.symm.trans h)).2
    · exact (bothRequire_iff a p).mpr (fun hleft hright => by simp [same,matrix,hleft,hright])

theorem extend_satisfies {n : Nat} (x : Fin n → Bool) :
    Satisfies (extend x) (clauses n : Set (Clause (Var n))) :=
  (satisfies_iff (extend x)).mpr (fun _ => rfl)

theorem extend_unique {n : Nat} {a : Var n → Bool}
    (h : Satisfies a (clauses n : Set (Clause (Var n)))) :
    a = extend (fun i => a (input i)) := by
  funext v
  rcases v with i | p
  · rfl
  · exact (satisfies_iff a).mp h p

theorem output_projection_iff {n : Nat} (y : Pair n → Bool) :
    (∃ a : Var n → Bool, Satisfies a (clauses n : Set (Clause (Var n))) ∧
      (fun p => a (output p)) = y) ↔ ∃ x : Fin n → Bool, matrix x = y := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨fun i => a (input i), (funext ((satisfies_iff a).mp ha)).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨extend x,extend_satisfies x,rfl⟩

/-- Inputs occupy the first `n` positions and the row-major matrix follows them. -/
def index (n : Nat) : Var n ≃ Fin (n+n*n) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv

def indexedInput {n : Nat} (i : Fin n) : Fin (n+n*n) := index n (input i)
def indexedOutput {n : Nat} (p : Pair n) : Fin (n+n*n) := index n (output p)

theorem indexedOutput_injective (n : Nat) : Function.Injective (@indexedOutput n) := by
  intro p q same
  exact Sum.inr.inj ((index n).injective same)

def indexed (n : Nat) : Finset (Clause (Fin (n+n*n))) := ReindexCNF.reindex (index n) (clauses n)

theorem indexed_card (n : Nat) : (indexed n).card ≤ 3*n*n := by
  simpa only [indexed, ReindexCNF.card] using clauses_card n

theorem indexed_small (n : Nat) (C : Clause (Fin (n+n*n))) (hC : C ∈ indexed n) :
    C.Nonempty ∧ C.card ≤ 3 :=
  ⟨ReindexCNF.nonempty _ _ (fun D hD => (clauses_small n D hD).1) C hC,
    ReindexCNF.width _ _ 3 (fun D hD => (clauses_small n D hD).2) C hC⟩

private theorem reindex_clause_sat {A B : Type} (e : A ≃ B) (a : B → Bool) (C : Clause A) :
    ClauseSat a (ReindexCNF.clauseEquiv e C) ↔ ClauseSat (a ∘ e) C := by
  constructor
  · rintro ⟨l,hl,value⟩
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hl
    exact ⟨r,hr,value⟩
  · rintro ⟨r,hr,value⟩
    exact ⟨ReindexCNF.literalEquiv e r,Finset.mem_map.mpr ⟨r,hr,rfl⟩,value⟩

theorem indexed_satisfies_iff {n : Nat} (a : Fin (n+n*n) → Bool) :
    Satisfies a (indexed n : Set (Clause (Fin (n+n*n)))) ↔
      ∀ p, a (indexedOutput p) = matrix (fun i => a (indexedInput i)) p := by
  have back : Satisfies a (indexed n : Set (Clause (Fin (n+n*n)))) ↔
      Satisfies (a ∘ index n) (clauses n : Set (Clause (Var n))) := by
    constructor
    · intro sat C hit
      exact (reindex_clause_sat (index n) a C).mp (sat _ (ReindexCNF.mem_reindex.mpr ⟨C,hit,rfl⟩))
    · intro sat D hit
      obtain ⟨C,mem,rfl⟩ := ReindexCNF.mem_reindex.mp hit
      exact (reindex_clause_sat (index n) a C).mpr (sat C mem)
  exact back.trans (satisfies_iff (a ∘ index n))

def indexedExtend {n : Nat} (x : Fin n → Bool) : Fin (n+n*n) → Bool :=
  extend x ∘ (index n).symm

@[simp] theorem indexedExtend_input {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    indexedExtend x (indexedInput i) = x i := by simp [indexedExtend,indexedInput]

@[simp] theorem indexedExtend_output {n : Nat} (x : Fin n → Bool) (p : Pair n) :
    indexedExtend x (indexedOutput p) = matrix x p := by simp [indexedExtend,indexedOutput]

theorem indexedExtend_satisfies {n : Nat} (x : Fin n → Bool) :
    Satisfies (indexedExtend x) (indexed n : Set (Clause (Fin (n+n*n)))) := by
  apply (indexed_satisfies_iff _).mpr
  intro p
  simp [matrix]

theorem indexed_output_projection_iff {n : Nat} (y : Pair n → Bool) :
    (∃ a : Fin (n+n*n) → Bool, Satisfies a (indexed n : Set (Clause (Fin (n+n*n)))) ∧
      (fun p => a (indexedOutput p)) = y) ↔ ∃ x : Fin n → Bool, matrix x = y := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨fun i => a (indexedInput i), (funext ((indexed_satisfies_iff a).mp ha)).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨indexedExtend x,indexedExtend_satisfies x,funext (indexedExtend_output x)⟩

end PEqualNP.ResolutionCover.CorrelationTrace

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.SparseTriples (occurrences)
open PEqualNP.ResolutionCover.CorrelationTrace
open scoped BigOperators

/-- An outer product of a Boolean vector, with both orders of each pair present. -/
noncomputable def correlationVertex {n : Nat} (x : Fin n → Bool) : Pair n → ℝ :=
  fun p => point x p.1 * point x p.2

theorem point_matrix {n : Nat} (x : Fin n → Bool) : point (matrix x) = correlationVertex x := by
  funext p
  cases h₁ : x p.1 <;> cases h₂ : x p.2 <;> simp [point,matrix,correlationVertex,h₁,h₂]

/-- The correlation polytope in ordered-pair coordinates. -/
noncomputable def correlationPolytope (n : Nat) : Set (Pair n → ℝ) :=
  convexHull ℝ (Set.range (@correlationVertex n))

theorem trace_correlation_projection (n : Nat) :
    readCoordinates (@indexedOutput n) '' satPolytope
      (indexed n : Set (Clause (Fin (n+n*n)))) = correlationPolytope n := by
  have generators : readCoordinates (@indexedOutput n) '' satPoints
      (indexed n : Set (Clause (Fin (n+n*n)))) = Set.range (@correlationVertex n) := by
    ext y
    constructor
    · rintro ⟨_,⟨b,sat,rfl⟩,rfl⟩
      let x : Fin n → Bool := fun i => b (indexedInput i)
      have flags : (fun p => b (indexedOutput p)) = matrix x :=
        funext ((indexed_satisfies_iff b).mp sat)
      refine ⟨x,?_⟩
      rw [point_read,flags,point_matrix]
    · rintro ⟨x,rfl⟩
      refine ⟨point (indexedExtend x),⟨indexedExtend x,indexedExtend_satisfies x,rfl⟩,?_⟩
      have flags : (fun p => indexedExtend x (indexedOutput p)) = matrix x :=
        funext (indexedExtend_output x)
      rw [point_read,flags,point_matrix]
  rw [satPolytope,LinearMap.image_convexHull,generators,correlationPolytope]

private theorem trace_occurrences_le (n : Nat) :
    occurrences (ClauseIndex.lengths (indexed n)) ≤ 9*n*n := by
  calc
    _ ≤ ∑ _ : Fin (indexed n).card, 3 :=
      Finset.sum_le_sum fun j _ => (indexed_small n _ (ClauseIndex.row_mem (indexed n) j)).2
    _ = 3*(indexed n).card := by simp [Nat.mul_comm]
    _ ≤ 3*(3*n*n) := Nat.mul_le_mul_left 3 (indexed_card n)
    _ = _ := by ring

/-- Balanced high-girth perfect 3DM realizes the correlation polytope by selecting one row
coordinate for each ordered pair. -/
theorem correlation_polytope_projection (n h : Nat) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset (Fin 3 → Nat)) (k : Nat) (tap : Pair n → ↥B),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Function.Injective tap ∧
      readCoordinates tap '' matchingPolytope B = correlationPolytope n := by
  let F := ClauseIndex.formula (indexed n)
  have vpos : 0 < n+n*n := nPos.trans_le (Nat.le_add_right _ _)
  have positive (j : Fin (indexed n).card) : 0 < ClauseIndex.lengths (indexed n) j :=
    Finset.card_pos.mpr (indexed_small n _ (ClauseIndex.row_mem (indexed n) j)).1
  have sat : Satisfiable (sourceCNF F) := by
    change Satisfiable (sourceCNF (ClauseIndex.formula (indexed n)))
    rw [sourceCNF_indexed]
    exact ⟨indexedExtend (fun _ => false),indexedExtend_satisfies _⟩
  obtain ⟨B,k,tap,lower,card,short,kpos,balanced,degree,injective,projects⟩ :=
    cnf_polytope_projection F h hTwo vpos positive sat
  have budget : n+n*n+occurrences (ClauseIndex.lengths (indexed n)) ≤ n+10*n*n := by
    calc
      _ ≤ n+n*n+9*n*n := Nat.add_le_add_left (trace_occurrences_le n) _
      _ = _ := by ring
  refine ⟨B,k,tap ∘ @indexedOutput n,lower,card.trans (Nat.mul_le_mul_left _ budget),short,kpos,
    balanced,degree,injective.comp (indexedOutput_injective n),?_⟩
  have compose : readCoordinates (tap ∘ @indexedOutput n) '' matchingPolytope B =
      readCoordinates (@indexedOutput n) '' (readCoordinates tap '' matchingPolytope B) := by
    rw [Set.image_image]
    rfl
  rw [compose,projects]
  change readCoordinates (@indexedOutput n) '' satPolytope
    (sourceCNF (ClauseIndex.formula (indexed n))) = _
  rw [sourceCNF_indexed]
  exact trace_correlation_projection n

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ResolutionCover.CorrelationTrace (Pair)
open scoped BigOperators

private def selected {n : Nat} (a : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i = true)

private noncomputable def diagonal {n : Nat} (a : Fin n → Bool) : (Pair n → ℝ) →ₗ[ℝ] ℝ where
  toFun X := ∑ i ∈ selected a, X (i,i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

private noncomputable def entries {n : Nat} (a : Fin n → Bool) : (Pair n → ℝ) →ₗ[ℝ] ℝ where
  toFun X := ∑ i ∈ selected a, ∑ j ∈ selected a, X (i,j)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- The valid inequality indexed by the Boolean vector `a`. -/
noncomputable def slack {n : Nat} (a : Fin n → Bool) : (Pair n → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (Pair n → ℝ) 1 - (2 : ℝ) • (diagonal a).toAffineMap +
    (entries a).toAffineMap

private theorem slack_apply {n : Nat} (a : Fin n → Bool) (X : Pair n → ℝ) :
    slack a X = 1-2*(∑ i ∈ selected a, X (i,i)) + ∑ i ∈ selected a, ∑ j ∈ selected a, X (i,j) :=
  rfl

private theorem sum_selected {n : Nat} (a b : Fin n → Bool) :
    (∑ i ∈ selected a, point b i) =
      ((Finset.univ.filter (fun i => a i && b i)).card : ℝ) := by
  have filter_eq : (selected a).filter (fun i => b i = true) =
      Finset.univ.filter (fun i => a i && b i) := by
    ext i
    simp [selected]
  calc
    _ = ∑ _i ∈ (selected a).filter (fun i => b i = true), (1 : ℝ) := by
      simp [point]
    _ = _ := by simp [filter_eq]

theorem slack_vertex {n : Nat} (a b : Fin n → Bool) :
    slack a (correlationVertex b) =
      (((Finset.univ.filter (fun i => a i && b i)).card : ℝ)-1)^2 := by
  have hDiag : (∑ i ∈ selected a, correlationVertex b (i,i)) = ∑ i ∈ selected a, point b i := by
    refine Finset.sum_congr rfl ?_
    intro i _
    cases hb : b i <;> simp [correlationVertex,point,hb]
  have hEntries : (∑ i ∈ selected a, ∑ j ∈ selected a, correlationVertex b (i,j)) =
      (∑ i ∈ selected a, point b i)*(∑ j ∈ selected a, point b j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [correlationVertex,Finset.mul_sum]
  rw [slack_apply,hDiag,hEntries,sum_selected]
  ring

theorem correlationVertex_mem {n : Nat} (b : Fin n → Bool) :
    correlationVertex b ∈ correlationPolytope n :=
  subset_convexHull ℝ _ ⟨b,rfl⟩

theorem slack_nonnegative {n : Nat} (a : Fin n → Bool) (X : Pair n → ℝ)
    (hX : X ∈ correlationPolytope n) : 0 ≤ slack a X := by
  have generators : Set.range (@correlationVertex n) ⊆ (slack a) ⁻¹' Set.Ici 0 := by
    rintro _ ⟨b,rfl⟩
    change 0 ≤ slack a (correlationVertex b)
    rw [slack_vertex]
    exact sq_nonneg _
  exact (convexHull_min generators ((convex_Ici (0 : ℝ)).affine_preimage (slack a))) hX

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.DisjointRectangles

open scoped BigOperators

/-- Each ground element is absent, in the first set, or in the second set. -/
abbrev Pair (n : Nat) := Fin n → Fin 3

def D (n : Nat) : Finset (Pair n) := Finset.univ

def cross {n : Nat} (a b : Pair n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i = 1 ∧ b i = 2)

def Valid {n : Nat} (R : Finset (Pair n)) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, (cross a b).card ≠ 1

theorem card_D (n : Nat) : (D n).card = 3^n := by
  rw [D,Finset.card_univ,Fintype.card_pi_const,Fintype.card_fin]

private theorem cross_tail {n : Nat} (a b : Pair (n+1))
    (skip : ¬ (a 0 = 1 ∧ b 0 = 2)) :
    (cross a b).card = (cross (Fin.tail a) (Fin.tail b)).card := by
  have eq : cross a b = (cross (Fin.tail a) (Fin.tail b)).map (Fin.succEmb n) := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
    · constructor
      · intro h
        exact (skip (by
          simpa only [cross,Finset.mem_filter,Finset.mem_univ,true_and] using h)).elim
      · intro h
        obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
        exact (Fin.succ_ne_zero j hj).elim
    · change (Fin.succEmb n j) ∈ cross a b ↔
        (Fin.succEmb n j) ∈ (cross (Fin.tail a) (Fin.tail b)).map (Fin.succEmb n)
      rw [Finset.mem_map']
      change j.succ ∈ (Finset.univ.filter (fun i : Fin (n+1) => a i = 1 ∧ b i = 2)) ↔
        j ∈ (Finset.univ.filter (fun i : Fin n => a i.succ = 1 ∧ b i.succ = 2))
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [eq,Finset.card_map]

private theorem cross_extensions {n : Nat} (a : Pair n) :
    (cross (Fin.cons 1 a) (Fin.cons 2 a)).card = 1 := by
  have eq : cross (Fin.cons 1 a) (Fin.cons 2 a) = {0} := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
    · simp [cross]
    · simp only [cross,Finset.mem_filter,Finset.mem_univ,true_and,Fin.cons_succ,
        Finset.mem_singleton]
      exact iff_of_false (fun h => (by decide : (1 : Fin 3) ≠ 2) (h.1.symm.trans h.2))
        (Fin.succ_ne_zero _)
  rw [eq,Finset.card_singleton]

private noncomputable def side {n : Nat} (R : Finset (Pair (n+1))) (c : Fin 3) :
    Finset (Pair (n+1)) := by
  classical
  exact R.filter (fun a => a 0 = c ∨ (a 0 = 0 ∧ Fin.cons c (Fin.tail a) ∉ R))

private theorem mem_side {n : Nat} {R : Finset (Pair (n+1))} {c : Fin 3} {a : Pair (n+1)} :
    a ∈ side R c ↔ a ∈ R ∧ (a 0 = c ∨ (a 0 = 0 ∧ Fin.cons c (Fin.tail a) ∉ R)) := by
  classical
  exact Finset.mem_filter

private theorem tail_inj {n : Nat} (R : Finset (Pair (n+1))) (c : Fin 3) :
    Set.InjOn Fin.tail (↑(side R c) : Set (Pair (n+1))) := by
  intro a ha b hb ht
  have ma := mem_side.mp (show a ∈ side R c from ha)
  have mb := mem_side.mp (show b ∈ side R c from hb)
  have same (h : a 0 = b 0) : a = b := by
    calc
      a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
      _ = Fin.cons (b 0) (Fin.tail b) := by rw [h,ht]
      _ = b := Fin.cons_self_tail b
  rcases ma.2 with ac | ⟨az,absentA⟩ <;> rcases mb.2 with bc | ⟨bz,absentB⟩
  · exact same (ac.trans bc.symm)
  · exfalso
    apply absentB
    rw [← ac,← ht,Fin.cons_self_tail]
    exact ma.1
  · exfalso
    apply absentA
    rw [← bc,ht,Fin.cons_self_tail]
    exact mb.1
  · exact same (az.trans bz.symm)

private theorem tail_valid {n : Nat} {R S : Finset (Pair (n+1))}
    (incl : S ⊆ R) (h : Valid R)
    (skip : ∀ a ∈ S, ∀ b ∈ S, ¬ (a 0 = 1 ∧ b 0 = 2)) :
    Valid (S.image Fin.tail) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  rw [← cross_tail a b (skip a ha b hb)]
  exact h a (incl ha) b (incl hb)

private theorem side_left_valid {n : Nat} {R : Finset (Pair (n+1))} (h : Valid R) :
    Valid ((side R 1).image Fin.tail) := by
  apply tail_valid (fun _ hm => (mem_side.mp hm).1) h
  intro _ _ b hb conflict
  rcases (mem_side.mp hb).2 with one | ⟨zero,_⟩
  · exact (by decide : (1 : Fin 3) ≠ 2) (one.symm.trans conflict.2)
  · exact (by decide : (0 : Fin 3) ≠ 2) (zero.symm.trans conflict.2)

private theorem side_right_valid {n : Nat} {R : Finset (Pair (n+1))} (h : Valid R) :
    Valid ((side R 2).image Fin.tail) := by
  apply tail_valid (fun _ hm => (mem_side.mp hm).1) h
  intro a ha _ _ conflict
  rcases (mem_side.mp ha).2 with two | ⟨zero,_⟩
  · exact (by decide : (2 : Fin 3) ≠ 1) (two.symm.trans conflict.1)
  · exact (by decide : (0 : Fin 3) ≠ 1) (zero.symm.trans conflict.1)

private theorem head_cases : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide

private theorem sides_cover {n : Nat} {R : Finset (Pair (n+1))} (h : Valid R) :
    R ⊆ side R 1 ∪ side R 2 := by
  classical
  intro a ha
  rcases head_cases (a 0) with zero | one | two
  · by_cases left : Fin.cons 1 (Fin.tail a) ∈ R
    · have noRight : Fin.cons 2 (Fin.tail a) ∉ R := by
        intro right
        exact h _ left _ right (cross_extensions (Fin.tail a))
      exact Finset.mem_union_right _ (mem_side.mpr ⟨ha,Or.inr ⟨zero,noRight⟩⟩)
    · exact Finset.mem_union_left _ (mem_side.mpr ⟨ha,Or.inr ⟨zero,left⟩⟩)
  · exact Finset.mem_union_left _ (mem_side.mpr ⟨ha,Or.inl one⟩)
  · exact Finset.mem_union_right _ (mem_side.mpr ⟨ha,Or.inl two⟩)

/-- Kaibel–Weltge, Theorem 1: a family with no cross-intersection of size one has
at most two to the power of the ground-set size many disjoint pairs. -/
theorem card_valid_le {n : Nat} (R : Finset (Pair n)) (h : Valid R) :
    R.card ≤ 2^n := by
  induction n with
  | zero =>
    calc
      R.card ≤ (D 0).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2^0 := by simp [card_D]
  | succ n ih =>
    have left : (side R 1).card ≤ 2^n := by
      have bound := ih _ (side_left_valid h)
      rwa [Finset.card_image_of_injOn (tail_inj R 1)] at bound
    have right : (side R 2).card ≤ 2^n := by
      have bound := ih _ (side_right_valid h)
      rwa [Finset.card_image_of_injOn (tail_inj R 2)] at bound
    calc
      R.card ≤ (side R 1 ∪ side R 2).card := Finset.card_le_card (sides_cover h)
      _ ≤ (side R 1).card + (side R 2).card := Finset.card_union_le _ _
      _ ≤ 2^n + 2^n := Nat.add_le_add left right
      _ = 2^(n+1) := by rw [pow_succ,Nat.mul_succ,Nat.mul_one]

/-- A cover of all disjoint pairs by valid families has size at least `(3/2)^n`,
stated without rounding or division. -/
theorem covering_count {n k : Nat} (R : Fin k → Finset (Pair n))
    (valid : ∀ i, Valid (R i)) (covers : ∀ a : Pair n, ∃ i, a ∈ R i) :
    3^n ≤ k * 2^n := by
  have full : D n ⊆ Finset.univ.biUnion R := by
    intro a _
    obtain ⟨i,hi⟩ := covers a
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  calc
    3^n = (D n).card := (card_D n).symm
    _ ≤ (Finset.univ.biUnion R).card := Finset.card_le_card full
    _ ≤ ∑ i, (R i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, 2^n := Finset.sum_le_sum fun i _ => card_valid_le (R i) (valid i)
    _ = k * 2^n := by simp

private theorem cross_diagonal {n : Nat} (p : Pair n) : (cross p p).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have both : p i = 1 ∧ p i = 2 := by
    simpa only [cross,Finset.mem_filter,Finset.mem_univ,true_and] using hi
  exact (by decide : (1 : Fin 3) ≠ 2) (both.1.symm.trans both.2)

/-- Any nonnegative factorization of the correlation slack pattern has at least `(3/2)^n`
factors. The row and column tests use the left and right subsets of the ternary pairs. -/
theorem cross_slack_factorization_lower {n k : Nat}
    (u : Pair n → Fin k → ℝ) (v : Fin k → Pair n → ℝ)
    (unonneg : ∀ p i, 0 ≤ u p i) (vnonneg : ∀ i p, 0 ≤ v i p)
    (factor : ∀ p q, (∑ i, u p i * v i q) = (((cross p q).card : ℝ) - 1)^2) :
    3^n ≤ k * 2^n := by
  classical
  let R (i : Fin k) : Finset (Pair n) := Finset.univ.filter (fun p => 0 < u p i ∧ 0 < v i p)
  have mem (i : Fin k) (p : Pair n) : p ∈ R i ↔ 0 < u p i ∧ 0 < v i p := by
    simp only [R,Finset.mem_filter,Finset.mem_univ,true_and]
  apply covering_count R
  · intro i p hp q hq one
    have positive : 0 < ∑ j, u p j * v j q :=
      Finset.sum_pos' (fun j _ => mul_nonneg (unonneg p j) (vnonneg j q))
        ⟨i,Finset.mem_univ _,mul_pos ((mem i p).mp hp).1 ((mem i q).mp hq).2⟩
    rw [factor p q,one] at positive
    simp at positive
  · intro p
    have one : (∑ i, u p i * v i p) = 1 := by
      rw [factor p p,cross_diagonal]
      simp [pow_two]
    have nonzero : (∑ i, u p i * v i p) ≠ 0 := one.trans_ne one_ne_zero
    obtain ⟨i,_,hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
    exact ⟨i,(mem i p).mpr
      ⟨lt_of_le_of_ne (unonneg p i) (left_ne_zero_of_mul hnz).symm,
       lt_of_le_of_ne (vnonneg i p) (right_ne_zero_of_mul hnz).symm⟩⟩

end PEqualNP.ResolutionCover.DisjointRectangles

namespace PEqualNP.ResolutionCover.PolyhedralFace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {r m : ℕ}

def feasible (le : Fin r → E →ᵃ[ℝ] ℝ) (eq : Fin m → E →ᵃ[ℝ] ℝ) : Set E :=
  {z | (∀ i, le i z ≤ 0) ∧ ∀ j, eq j z = 0}

private theorem midpoint_value (a : E →ᵃ[ℝ] ℝ) (y z : E) :
    a (AffineMap.lineMap y z (1 / 2 : ℝ)) = (a y + a z) / 2 := by
  rw [a.apply_lineMap,AffineMap.lineMap_apply_ring]
  ring

/-- Averaging one witness at a time makes each indicated inequality strict on the same face. -/
private theorem strict_face_point (le : Fin r → E →ᵃ[ℝ] ℝ) (eq : Fin m → E →ᵃ[ℝ] ℝ)
    (f : E →ᵃ[ℝ] ℝ) (nonempty : ∃ y ∈ feasible le eq, f y = 0) (I : Finset (Fin r))
    (witnesses : ∀ i ∈ I, ∃ y ∈ feasible le eq, f y = 0 ∧ le i y < 0) :
    ∃ y ∈ feasible le eq, f y = 0 ∧ ∀ i ∈ I, le i y < 0 := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy,zero⟩ := nonempty
    exact ⟨y,hy,zero,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨y,hy,zeroY,strictY⟩ := ih (fun j hj => witnesses j (Finset.mem_insert_of_mem hj))
    obtain ⟨z,hz,zeroZ,strictZ⟩ := witnesses i (Finset.mem_insert_self i I)
    let w := AffineMap.lineMap y z (1 / 2 : ℝ)
    have midpoint (a : E →ᵃ[ℝ] ℝ) : a w = (a y + a z) / 2 := midpoint_value a y z
    have hw : w ∈ feasible le eq := by
      refine ⟨fun j => ?_,fun j => ?_⟩
      · rw [midpoint]
        linarith [hy.1 j,hz.1 j]
      · rw [midpoint,hy.2 j,hz.2 j,zero_add,zero_div]
    refine ⟨w,hw,by rw [midpoint,zeroY,zeroZ,zero_add,zero_div],fun j hj => ?_⟩
    rw [midpoint]
    rcases Finset.mem_insert.mp hj with same | present
    · subst j
      linarith [hy.1 i,strictZ]
    · linarith [strictY j present,hz.1 j]

private theorem positive_below_finite {I : Type*} [Fintype I] (bound : I → ℝ)
    (pos : ∀ i, 0 < bound i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ bound i := by
  classical
  let values : Finset ℝ := insert 1 (Finset.univ.image bound)
  have nonempty : values.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have allPos (a : ℝ) (ha : a ∈ values) : 0 < a := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact zero_lt_one
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact pos i
  refine ⟨values.min' nonempty,allPos _ (Finset.min'_mem _ _),fun i => ?_⟩
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem bound (Finset.mem_univ i)))

/-- A nonempty affine zero face separates a point off the face by one of its tight inequalities. -/
theorem exists_tight_constraint (le : Fin r → E →ᵃ[ℝ] ℝ) (eq : Fin m → E →ᵃ[ℝ] ℝ)
    (f : E →ᵃ[ℝ] ℝ) (nonnegative : ∀ z ∈ feasible le eq, 0 ≤ f z)
    (zero_nonempty : ∃ z ∈ feasible le eq, f z = 0) (x : E) (hx : x ∈ feasible le eq)
    (xPos : 0 < f x) : ∃ i, le i x < 0 ∧ ∀ y ∈ feasible le eq, f y = 0 → le i y = 0 := by
  classical
  by_contra noConstraint
  let I : Finset (Fin r) := Finset.univ.filter (fun i => ∃ z ∈ feasible le eq, f z = 0 ∧ le i z < 0)
  have witnesses (i : Fin r) (hi : i ∈ I) : ∃ z ∈ feasible le eq, f z = 0 ∧ le i z < 0 :=
    (Finset.mem_filter.mp hi).2
  obtain ⟨y,hy,zeroY,strictY⟩ := strict_face_point le eq f zero_nonempty I witnesses
  have tight (i : Fin r) (missing : i ∉ I) (z : E) (hz : z ∈ feasible le eq) (zeroZ : f z = 0) :
      le i z = 0 := by
    apply le_antisymm (hz.1 i)
    by_contra neg
    exact missing (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,zeroZ,lt_of_not_ge neg⟩)
  have tightX (i : Fin r) (missing : i ∉ I) : le i x = 0 := by
    apply le_antisymm (hx.1 i)
    by_contra neg
    exact noConstraint ⟨i,lt_of_not_ge neg,tight i missing⟩
  let bound (i : Fin r) : ℝ := if i ∈ I then (-le i y) / (|le i y - le i x| + 1) else 1
  have denom_pos (i : Fin r) : 0 < |le i y - le i x| + 1 := by linarith [abs_nonneg (le i y - le i x)]
  have bound_pos (i : Fin r) : 0 < bound i := by
    by_cases hi : i ∈ I
    · simpa only [bound,ite_eq_left hi] using div_pos (neg_pos.mpr (strictY i hi)) (denom_pos i)
    · simp [bound,hi]
  obtain ⟨ε,εPos,small⟩ := positive_below_finite bound bound_pos
  let w := AffineMap.lineMap y x (-ε)
  have eval (a : E →ᵃ[ℝ] ℝ) : a w = a y + ε * (a y - a x) := by
    change a (AffineMap.lineMap y x (-ε)) = _
    rw [a.apply_lineMap,AffineMap.lineMap_apply_ring']
    ring
  have hw : w ∈ feasible le eq := by
    refine ⟨fun i => ?_,fun j => ?_⟩
    · rw [eval]
      by_cases hi : i ∈ I
      · have small_i : ε ≤ (-le i y) / (|le i y - le i x| + 1) := by
          simpa only [bound,ite_eq_left hi] using small i
        have cap := (le_div_iff₀ (denom_pos i)).mp small_i
        have gap : le i y - le i x ≤ |le i y - le i x| + 1 := by
          linarith [le_abs_self (le i y - le i x)]
        have mul := mul_le_mul_of_nonneg_left gap εPos.le
        linarith only [cap,mul]
      · rw [tight i hi y hy zeroY,tightX i hi]
        simp
    · rw [eval,hy.2 j,hx.2 j]
      simp
  have negative : f w < 0 := by
    rw [eval,zeroY,zero_add,zero_sub]
    exact mul_neg_of_pos_of_neg εPos (neg_lt_zero.mpr xPos)
  exact (not_lt_of_ge (nonnegative w hw)) negative

end PEqualNP.ResolutionCover.PolyhedralFace

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.ResolutionCover.PolyhedralFace (feasible exists_tight_constraint)
open PEqualNP.ResolutionCover.DisjointRectangles (cross Valid covering_count)

private def leftBits {n : Nat} (a : DisjointRectangles.Pair n) : Fin n → Bool :=
  fun i => decide (a i = 1)

private def rightBits {n : Nat} (a : DisjointRectangles.Pair n) : Fin n → Bool :=
  fun i => decide (a i = 2)

private theorem slack_cross {n : Nat} (a b : DisjointRectangles.Pair n) :
    slack (leftBits a) (correlationVertex (rightBits b)) = ((cross a b).card - (1 : ℝ))^2 := by
  have same : Finset.univ.filter (fun i => leftBits a i && rightBits b i) = cross a b := by
    ext i
    simp [leftBits,rightBits,cross]
  rw [slack_vertex,same]

private theorem cross_empty_left {n : Nat} (a b : DisjointRectangles.Pair n)
    (empty : ¬ ∃ i, a i = 1) : cross a b = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hit
  exact empty ⟨i,(Finset.mem_filter.mp hit).2.1⟩

private theorem cross_self_empty {n : Nat} (a : DisjointRectangles.Pair n) : cross a a = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hit
  have both := (Finset.mem_filter.mp hit).2
  exact (by decide : (1 : Fin 3) ≠ 2) (both.1.symm.trans both.2)

private theorem slack_zero_for_nonempty {n : Nat} {a : DisjointRectangles.Pair n}
    (hit : ∃ i, a i = 1) : ∃ b : Fin n → Bool, slack (leftBits a) (correlationVertex b) = 0 := by
  obtain ⟨i,one⟩ := hit
  let b (j : Fin n) := decide (j = i)
  have same : Finset.univ.filter (fun j => leftBits a j && b j) = {i} := by
    ext j
    by_cases equal : j = i
    · subst j
      simp [leftBits,b,one]
    · simp [leftBits,b,equal]
  refine ⟨b,?_⟩
  rw [slack_vertex,same,Finset.card_singleton]
  norm_num

/-- Cover the disjoint pairs by one family per inequality and one for the empty left set. -/
theorem correlation_inequality_bound {n r : Nat}
    (E : LinearFormulation (correlationPolytope n) r) : 3^n ≤ (r+1)*2^n := by
  classical
  let P := feasible E.le E.eq
  have projects : E.projection '' P = correlationPolytope n := E.projects
  have existsLift (b : Fin n → Bool) : ∃ z ∈ P, E.projection z = correlationVertex b := by
    change correlationVertex b ∈ E.projection '' P
    rw [projects]
    exact correlationVertex_mem b
  choose lift admissible projection using existsLift
  let pulled (a : DisjointRectangles.Pair n) := (slack (leftBits a)).comp E.projection
  have pullEval (a : DisjointRectangles.Pair n) (b : Fin n → Bool) :
      pulled a (lift b) = slack (leftBits a) (correlationVertex b) := by
    change slack (leftBits a) (E.projection (lift b)) = _
    rw [projection]
  have pullCross (a b : DisjointRectangles.Pair n) :
      pulled a (lift (rightBits b)) = ((cross a b).card - (1 : ℝ))^2 := by
    rw [pullEval,slack_cross]
  have nonnegative (a : DisjointRectangles.Pair n) : ∀ z ∈ P, 0 ≤ pulled a z := by
    intro z hz
    have mem := (congrArg (fun Q : Set _ => E.projection z ∈ Q) projects).mp
      (show E.projection z ∈ E.projection '' P from ⟨z,hz,rfl⟩)
    exact slack_nonnegative _ _ mem
  have existsZero {a : DisjointRectangles.Pair n} (nonempty : ∃ i, a i = 1) :
      ∃ z ∈ P, pulled a z = 0 := by
    obtain ⟨b,hb⟩ := slack_zero_for_nonempty nonempty
    exact ⟨lift b,admissible b,(pullEval a b).trans hb⟩
  let rectangles (i : Fin r) : Finset (DisjointRectangles.Pair n) :=
    Finset.univ.filter (fun a => E.le i (lift (rightBits a)) < 0 ∧
      ∀ z ∈ P, pulled a z = 0 → E.le i z = 0)
  let emptyLeft : Finset (DisjointRectangles.Pair n) := Finset.univ.filter (fun a => ¬ ∃ i, a i = 1)
  let R : Fin (r+1) → Finset (DisjointRectangles.Pair n) := Fin.cases emptyLeft rectangles
  have validInequality (i : Fin r) : Valid (rectangles i) := by
    intro a ha b hb one
    have negative := (Finset.mem_filter.mp hb).2.1
    have tight := (Finset.mem_filter.mp ha).2.2
    have zero : pulled a (lift (rightBits b)) = 0 := by
      rw [pullCross,one]
      norm_num
    exact negative.ne (tight _ (admissible _) zero)
  have validEmpty : Valid emptyLeft := by
    intro a ha b _ one
    rw [cross_empty_left a b (Finset.mem_filter.mp ha).2,Finset.card_empty] at one
    exact Nat.zero_ne_one one
  apply covering_count R
  · intro i
    refine Fin.cases validEmpty (fun j => validInequality j) i
  · intro a
    by_cases hasLeft : ∃ i, a i = 1
    · have positive : 0 < pulled a (lift (rightBits a)) := by
        rw [pullCross,cross_self_empty,Finset.card_empty]
        norm_num
      obtain ⟨i,negative,tight⟩ := exists_tight_constraint E.le E.eq (pulled a)
        (nonnegative a) (existsZero hasLeft) (lift (rightBits a)) (admissible _) positive
      refine ⟨i.succ,?_⟩
      change a ∈ rectangles i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,negative,tight⟩
    · refine ⟨0,?_⟩
      change a ∈ emptyLeft
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hasLeft⟩

theorem correlation_inequality_bound_real {n r : Nat}
    (E : LinearFormulation (correlationPolytope n) r) : (3/2 : ℝ)^n ≤ (r : ℝ)+1 := by
  have bound : (3 : ℝ)^n ≤ ((r : ℝ)+1)*(2 : ℝ)^n := by
    exact_mod_cast correlation_inequality_bound E
  rw [div_pow]
  exact (div_le_iff₀ (by positivity)).mpr bound

end PEqualNP.ResolutionCover.Polytope

namespace PEqualNP.ResolutionCover.Polytope

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ResolutionCover.PerfectCover (Triple)

/-- A formal inequality lower bound for ordinary balanced high-girth perfect 3DM.
The term r+1 accounts for the empty intersection face in the rectangle proof. -/
theorem correlation_matching_extension_bound (n h : Nat) (nPos : 0 < n) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : Nat),
      n+n*n ≤ B.card ∧ B.card ≤ 294*2^h*(n+10*n*n) ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      ∀ r : Nat, LinearFormulation (matchingPolytope B) r →
        (3/2 : ℝ)^n ≤ (r : ℝ)+1 := by
  obtain ⟨B,k,tap,lower,upper,long,kpos,parts,degree,_,reads⟩ :=
    correlation_polytope_projection n h nPos hTwo
  refine ⟨B,k,lower,upper,long,kpos,parts,degree,?_⟩
  intro r E
  exact correlation_inequality_bound_real (E.project (readCoordinates tap).toAffineMap reads)

/-- Taking n = 2^h keeps the incidence-girth cutoff logarithmic in the number
of triples and retains an explicit inequality lower bound. -/
theorem correlation_matching_growing_girth (h : Nat) (hTwo : 2 ≤ h) :
    ∃ (B : Finset Triple) (k : Nat),
      (2^h)^2 ≤ B.card ∧ B.card ≤ 3234*(2^h)^3 ∧ NoShort h B ∧ 0 < k ∧
      (∀ i : Fin 3, (B.image (fun t => t i)).card = k) ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧
      ∀ r : Nat, LinearFormulation (matchingPolytope B) r →
        (3/2 : ℝ)^(2^h) ≤ (r : ℝ)+1 := by
  let p := (2 : Nat)^h
  have ppos : 0 < p := by dsimp [p]; positivity
  obtain ⟨B,k,lower,upper,girth,kpos,parts,degree,hard⟩ :=
    correlation_matching_extension_bound p h ppos hTwo
  have psq : p ≤ p*p := by
    simpa only [mul_one] using (Nat.mul_le_mul_left p (show 1 ≤ p by omega))
  have lower' : p^2 ≤ B.card := by rw [pow_two]; omega
  have upper' : B.card ≤ 3234*p^3 := by
    calc
      _ ≤ 294*p*(p+10*p*p) := upper
      _ = 294*p*(p+10*(p*p)) := by ring
      _ ≤ 294*p*(11*(p*p)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  exact ⟨B,k,lower',upper',girth,kpos,parts,degree,hard⟩

end PEqualNP.ResolutionCover.Polytope
