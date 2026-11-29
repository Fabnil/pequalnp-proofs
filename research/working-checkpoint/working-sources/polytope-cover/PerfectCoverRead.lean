import BalancedPerfectCoverResolution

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
