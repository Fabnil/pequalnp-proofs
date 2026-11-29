import ApproximateScaledMaxPlusMatching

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
