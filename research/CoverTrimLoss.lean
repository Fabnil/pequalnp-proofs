import PerfectCoverPolytopes

namespace PEqualNP.ResolutionCover.Polytope

open PerfectCover (Triple trimBoard trim_subset mem_trimBoard)
open HighGirth (coverBoard coverDemand)
open PEqualNP.SparseTriples (Formula Board Required pinPort cycleTrip pinTrip clauseTrip clausePort mem_board)
open PEqualNP.SparseDegree (width count enum E menu leftEmbed middleEmbed rightEmbed)
open PEqualNP.Outside.L_meta_61145 (Switch encodeEmb boardOf concreteCover piece
  piece_low ownPort_range targetPort targetPort_old rowAt rowAt_label map_tagCount abstract_degrees)

variable {v m h s : ℕ} {len : Fin m → ℕ}

/-- Every original label appearing on a row is demanded, except for a true pin. -/
private theorem encoded_unasked_pin (F : Formula v m len) (i : Fin 3) (r : Fin (count ∅ F))
    (unasked : E ∅ F r i ∉ menu (fun _ : Fin v => false) i) :
    i = 0 ∧ ∃ a : Fin v, E ∅ F r i = leftEmbed v len (pinPort a true) := by
  classical
  let t := (enum ∅ F r).val
  fin_cases i
  · refine ⟨rfl,?_⟩
    have badLeft : ¬ Required (fun _ : Fin v => false) t.1 := by
      intro asked
      apply unasked
      change leftEmbed v len t.1 ∈
        (Finset.univ.filter (Required (fun _ : Fin v => false))).image (leftEmbed v len)
      exact Finset.mem_image.mpr ⟨t.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,asked⟩,rfl⟩
    have ht : t ∈ Board ∅ F := (enum ∅ F r).property
    rcases mem_board.mp ht with ⟨q,b,eq⟩ | ⟨a,b,y,_,eq⟩ | ⟨j,p,q,y,_,eq⟩
    · exact (badLeft (by simp [eq,cycleTrip,Required])).elim
    · have bTrue : b = true := by
        cases b
        · exfalso
          apply badLeft
          simp [eq,pinTrip,pinPort,Required]
        · rfl
      refine ⟨a,?_⟩
      change leftEmbed v len t.1 = leftEmbed v len (pinPort a true)
      simp [eq,bTrue,pinTrip]
    · exact (badLeft (by simp [eq,clauseTrip,clausePort,Required])).elim
  · exfalso
    apply unasked
    change middleEmbed v len t.2.1 ∈ Finset.univ.image (middleEmbed v len)
    exact Finset.mem_image.mpr ⟨t.2.1,Finset.mem_univ _,rfl⟩
  · exfalso
    apply unasked
    change rightEmbed v len t.2.2 ∈ Finset.univ.image (rightEmbed v len)
    exact Finset.mem_image.mpr ⟨t.2.2,Finset.mem_univ _,rfl⟩

private theorem trimmed_row_at_true_pin (hs : 0<s) (S : Switch h s) (F : Formula v m len)
    {t : Triple} (mem : t ∈ coverBoard hs S F)
    (removed : t ∉ trimBoard (coverBoard hs S F) (coverDemand s F)) :
    ∃ a : Fin v, t 0 = (leftEmbed v len (pinPort a true)).val := by
  classical
  have missing : ∃ i, ¬ coverDemand s F (i,t i) :=
    not_forall.mp (fun wants => removed (mem_trimBoard.mpr ⟨mem,wants⟩))
  obtain ⟨i,missing⟩ := missing
  let emb := encodeEmb (E := E ∅ F) hs S
  change t ∈ Finset.univ.map emb at mem
  obtain ⟨tag,_,rfl⟩ := Finset.mem_map.mp mem
  have cap := (concreteCover (E := E ∅ F) hs S).bounded tag i
  have low : emb tag i < width v len := by
    by_contra notLow
    exact missing (.inr ⟨Nat.le_of_not_lt notLow,cap⟩)
  rcases tag with ⟨g,u⟩ | r
  · change piece hs S g u i < width v len at low
    obtain ⟨bank,port⟩ := piece_low hs S g u i (low.trans_le (Nat.le_add_right _ _))
    subst i
    rcases port with ⟨_,atOwn⟩ | ⟨_,atTarget⟩
    · have large := (ownPort_range (E ∅ F) g.1 g.2).1
      rw [← atOwn] at large
      exact (not_le_of_gt low large).elim
    · let label : Fin (width v len) := ⟨piece hs S g u g.1,low⟩
      have atOld : targetPort (E ∅ F) g.1 g.2 = label.val := atTarget.symm
      have labelEq := ((targetPort_old (E ∅ F) g.1 g.2 label).mp atOld).1
      have encoded : E ∅ F (rowAt (E ∅ F) g.1 g.2) g.1 = label :=
        (rowAt_label (E ∅ F) g.1 g.2).trans labelEq
      have unasked : E ∅ F (rowAt (E ∅ F) g.1 g.2) g.1 ∉ menu (fun _ : Fin v => false) g.1 := by
        rw [encoded]
        intro hit
        exact missing (.inl ⟨label,hit,rfl⟩)
      obtain ⟨first,a,atPin⟩ := encoded_unasked_pin F _ _ unasked
      refine ⟨a,?_⟩
      change piece hs S g u 0 = _
      rw [← first]
      exact congrArg Fin.val (encoded.symm.trans atPin)
  · change width v len+r.val < width v len at low
    omega

private theorem coverBoard_old_degree (hs : 0<s) (S : Switch h s) (F : Formula v m len)
    (i : Fin 3) (j : ℕ) (old : j < width v len) :
    (degreeFiber (coverBoard hs S F) i j).card ≤ 1 := by
  let emb := encodeEmb (E := E ∅ F) hs S
  have same : degreeFiber (coverBoard hs S F) i j =
      @Finset.filter Triple (fun t => t i=j) (fun _ => Classical.propDecidable _)
        (Finset.univ.map emb) := by
    ext t
    simp only [degreeFiber,coverBoard,boardOf,Finset.mem_filter,emb]
  rw [same,map_tagCount]
  simpa only [ite_eq_left old] using
    abstract_degrees (concreteCover (E := E ∅ F) hs S) hs i j

/-- At most one lifted row per unrequested original pin is removed. -/
theorem card_coverBoard_le_trim_add_variables (hs : 0<s) (S : Switch h s)
    (F : Formula v m len) :
    (coverBoard hs S F).card ≤ (trimBoard (coverBoard hs S F) (coverDemand s F)).card+v := by
  classical
  let A := coverBoard hs S F
  let B := trimBoard A (coverDemand s F)
  have old (t : ↥(A \ B)) := (Finset.mem_sdiff.mp t.property).1
  have pins (t : ↥(A \ B)) : ∃ a : Fin v, t.val 0 = (leftEmbed v len (pinPort a true)).val :=
    trimmed_row_at_true_pin hs S F (old t) (Finset.mem_sdiff.mp t.property).2
  choose pin atPin using pins
  have inj : Function.Injective pin := by
    intro t u eq
    have same : u.val 0 = t.val 0 := (atPin u).trans ((congrArg
      (fun a : Fin v => (leftEmbed v len (pinPort a true)).val) eq).symm.trans (atPin t).symm)
    have low : t.val 0 < width v len := (atPin t).symm ▸ (leftEmbed v len (pinPort (pin t) true)).isLt
    apply Subtype.ext
    exact Finset.card_le_one.mp (coverBoard_old_degree hs S F 0 (t.val 0) low)
      _ (mem_degreeFiber.mpr ⟨old t,rfl⟩) _ (mem_degreeFiber.mpr ⟨old u,same⟩)
  have few : (A \ B).card ≤ v := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective pin inj
  have split := Finset.card_sdiff_add_card_eq_card (trim_subset A (coverDemand s F))
  change (A \ B).card+B.card = A.card at split
  change A.card ≤ B.card+v
  omega

end PEqualNP.ResolutionCover.Polytope
