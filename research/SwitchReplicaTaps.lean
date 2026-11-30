import PerfectCoverPolytopes
import OccurrenceSparePorts

namespace PEqualNP.ResolutionCover.PerfectCover

open PEqualNP.ProofComplexity (Satisfies Satisfiable)
open PEqualNP.SparseTriples (Formula cycleTrip Covers)
open PEqualNP.SparseDegree (count width enum E leftEmbed menu fromIndex mem_fromIndex old_iff)
open PEqualNP.Outside.L_meta_61145
open HighGirth (coverBoard coverDemand)

variable {v m h s : ℕ} {len : Fin m → ℕ}

private noncomputable def cycleIndex (F : Formula v m len) (i : Fin v) (b : Bool) :
    Fin (count ∅ F) :=
  (enum ∅ F).symm ⟨cycleTrip F (.inl i) b,
    PEqualNP.SparseTriples.mem_board.mpr (Or.inl ⟨.inl i,b,rfl⟩)⟩

private theorem cycleIndex_row (F : Formula v m len) (i : Fin v) (b : Bool) :
    (enum ∅ F (cycleIndex F i b)).val = cycleTrip F (.inl i) b := by
  simp [cycleIndex]

private theorem cycleIndices_distinct (F : Formula v m len) (i : Fin v) :
    cycleIndex F i false ≠ cycleIndex F i true := by
  intro same
  have rows := congrArg (fun r => (enum ∅ F r).val) same
  rw [cycleIndex_row,cycleIndex_row] at rows
  have bit := congrArg (fun t : PEqualNP.SparseTriples.Triple v len => t.2.2.2) rows
  simp [cycleTrip] at bit

private noncomputable def homeLabel (_F : Formula v m len) (i : Fin v) : Fin (width v len) :=
  leftEmbed v len (.inl (.inl i))

private theorem homeLabel_injective (F : Formula v m len) : Function.Injective (homeLabel F) := by
  intro i j same
  exact Sum.inl.inj (Sum.inl.inj ((leftEmbed v len).injective same))

private theorem raw_left_label (F : Formula v m len) (i : Fin v) (r : Fin (count ∅ F)) :
    E ∅ F r 0 = homeLabel F i ↔ (enum ∅ F r).val.1 = .inl (.inl i) := by
  change leftEmbed v len (enum ∅ F r).val.1 = leftEmbed v len (.inl (.inl i)) ↔ _
  exact (leftEmbed v len).injective.eq_iff

private theorem raw_left_cycles (F : Formula v m len) (i : Fin v) (r : Fin (count ∅ F)) :
    E ∅ F r 0 = homeLabel F i ↔ r = cycleIndex F i false ∨ r = cycleIndex F i true := by
  rw [raw_left_label]
  constructor
  · intro left
    rcases PEqualNP.SparseTriples.mem_board.mp (enum ∅ F r).property with
      ⟨a,b,row⟩ | ⟨j,z,b,_,row⟩ | ⟨j,k,l,b,_,row⟩
    · rw [row] at left
      have slot : a = .inl i := Sum.inl.inj left
      subst a
      have eq : r = cycleIndex F i b := (enum ∅ F).injective
        (Subtype.ext (row.trans (cycleIndex_row F i b).symm))
      cases b
      · exact Or.inl eq
      · exact Or.inr eq
    · rw [row] at left
      simp [PEqualNP.SparseTriples.pinTrip,PEqualNP.SparseTriples.pinPort] at left
    · rw [row] at left
      simp [PEqualNP.SparseTriples.clauseTrip,PEqualNP.SparseTriples.clausePort] at left
  · rintro (rfl | rfl) <;> rw [cycleIndex_row] <;> rfl

private theorem home_degree (F : Formula v m len) (i : Fin v) :
    degree (E ∅ F) 0 (homeLabel F i) = 2 := by
  have fiber : occurs (E ∅ F) 0 (homeLabel F i) = {cycleIndex F i false, cycleIndex F i true} := by
    ext r
    simp [occurs,raw_left_cycles]
  change (occurs (E ∅ F) 0 (homeLabel F i)).card = 2
  rw [fiber, Finset.card_insert_of_notMem (by simpa using cycleIndices_distinct F i), Finset.card_singleton]

private noncomputable def lastGadget (F : Formula v m len) (i : Fin v) : Gadget (E ∅ F) :=
  ⟨0,⟨homeLabel F i,⟨1,by rw [home_degree]; decide⟩⟩⟩

private noncomputable def lastIndex (F : Formula v m len) (i : Fin v) : Fin (count ∅ F) :=
  rowAt (E ∅ F) 0 (lastGadget F i).2

private noncomputable def wantedMode (F : Formula v m len) (i : Fin v) : Bool :=
  decide (lastIndex F i = cycleIndex F i true)

private theorem chosen_card (S : Switch h s) (b : Bool) : (chosen S b).card = s := by
  cases b <;> simp [chosen,S.card_active,S.card_passive]

private noncomputable def chosenEnum (S : Switch h s) (b : Bool) : Fin s ≃ ↥(chosen S b) :=
  (finCongr (chosen_card S b).symm).trans (chosen S b).equivFin.symm

private noncomputable def localRow (S : Switch h s) (b : Bool) (j : Fin s) : LocalTriple S :=
  ⟨(chosenEnum S b j).val,chosen_subset S b (chosenEnum S b j).property⟩

private theorem localRow_injective (S : Switch h s) (b : Bool) : Function.Injective (localRow S b) := by
  intro j k same
  have value : (chosenEnum S b j).val = (chosenEnum S b k).val :=
    congrArg (fun t : LocalTriple S => t.val) same
  exact (chosenEnum S b).injective (Subtype.ext value)

private theorem localRow_membership (S : Switch h s) (b actual : Bool) (j : Fin s) :
    (localRow S b j).val ∈ chosen S actual ↔ actual = b := by
  have selected : (localRow S b j).val ∈ chosen S b := (chosenEnum S b j).property
  cases b <;> cases actual
  · exact iff_of_true selected rfl
  · exact iff_of_false (fun other => Finset.disjoint_left.mp S.disjoint selected other) (by decide)
  · exact iff_of_false (fun other => Finset.disjoint_left.mp S.disjoint other selected) (by decide)
  · exact iff_of_true selected rfl

private theorem last_piece_kept (hs : 0<s) (S : Switch h s) (F : Formula v m len)
    (i : Fin v) (t : LocalTriple S) :
    piece hs S (lastGadget F i) t ∈ trimBoard (coverBoard hs S F) (coverDemand s F) := by
  let g := lastGadget F i
  refine mem_trimBoard.mpr ⟨Finset.mem_map.mpr ⟨.inl (g,t),Finset.mem_univ _,rfl⟩,?_⟩
  intro a
  apply Or.inr
  refine ⟨?_,piece_bound hs S g t a⟩
  let b := relativeBank g.1 a
  let j := t.val b
  let fits := S.in_range t.val t.property b
  change width v len ≤ localValue hs g b j fits
  by_cases port : IsPort b j
  · rw [local_port hs g fits port]
    split
    · exact (ownPort_range (E ∅ F) g.1 g.2).1
    · have nonfirst : g.2.2.val ≠ 0 := by change (1:ℕ) ≠ 0; decide
      rw [targetPort,ite_eq_right nonfirst]
      exact (ownPort_range (E ∅ F) g.1 (previous (E ∅ F) g.1 g.2)).1
  · exact (Nat.le_add_right _ _).trans (local_ge_of_private hs g fits port)

/-- Read the chosen phase of the last switch of a variable's home cycle. -/
noncomputable def switchReplicaTap (hs : 0<s) (S : Switch h s) (F : Formula v m len)
    (p : Fin v × Fin s) : ↥(trimBoard (coverBoard hs S F) (coverDemand s F)) :=
  ⟨piece hs S (lastGadget F p.1) (localRow S (wantedMode F p.1) p.2),
    last_piece_kept hs S F p.1 _⟩

theorem switchReplicaTap_injective (hs : 0<s) (S : Switch h s) (F : Formula v m len) :
    Function.Injective (switchReplicaTap hs S F) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ same
  let emb := encodeEmb (E := E ∅ F) hs S
  have eq : emb (.inl (lastGadget F i,localRow S (wantedMode F i) j)) =
      emb (.inl (lastGadget F k,localRow S (wantedMode F k) l)) := congrArg Subtype.val same
  have pair := Sum.inl.inj (emb.injective eq)
  have label := congrArg (fun g : Gadget (E ∅ F) => g.2.1) (congrArg Prod.fst pair)
  have sameVar : i=k := homeLabel_injective F label
  subst k
  exact Prod.ext rfl (localRow_injective S (wantedMode F i) (congrArg Prod.snd pair))

private theorem last_mode (F : Formula v m len) (i : Fin v) (R : Finset (Fin (count ∅ F)))
    (mode : Mode (E ∅ F)) (route : RouteValid (E ∅ F) (menu (len := len) (fun _ : Fin v => false)) R mode) :
    mode (lastGadget F i) = decide (lastIndex F i ∈ R) := by
  let a : Fin (degree (E ∅ F) 0 (homeLabel F i)) := (lastGadget F i).2.2
  have step := (route 0 (homeLabel F i)).2.2 a
  have final : a.succ = Fin.last (degree (E ∅ F) 0 (homeLabel F i)) := by
    apply Fin.ext
    change 2 = degree (E ∅ F) 0 (homeLabel F i)
    exact (home_degree F i).symm
  rw [flow_cast (E ∅ F) mode 0 (homeLabel F i) a,final,flow_last,Chain.bit_false,add_zero] at step
  exact Chain.bit_injective step

private theorem home_modes_complement (F : Formula v m len) (i : Fin v) (R : Finset (Fin (count ∅ F)))
    (old : Old (E ∅ F) (menu (len := len) (fun _ : Fin v => false)) R) :
    cycleIndex F i false ∈ R ↔ cycleIndex F i true ∉ R := by
  let T := R.filter (fun r => E ∅ F r 0 = homeLabel F i)
  have unique : T.card ≤ 1 := by
    change (R.filter (fun r => E ∅ F r 0 = homeLabel F i)).card ≤ 1
    rw [old 0 (homeLabel F i)]
    split <;> decide
  have cover : Covers (fun _ => false) (fromIndex ∅ F R) :=
    (old_iff ∅ F (fun _ => false) R).mp old
  have nonempty : T.Nonempty := by
    obtain ⟨t,chosen,left⟩ := (cover.2.1 (.inl (.inl i))).mp trivial
    obtain ⟨r,hr,eq⟩ := (mem_fromIndex ∅ F).mp chosen
    exact ⟨r,Finset.mem_filter.mpr ⟨hr,(raw_left_label F i r).mpr
      ((congrArg Prod.fst eq).trans left)⟩⟩
  constructor
  · intro no yes
    have lo : cycleIndex F i false ∈ T := Finset.mem_filter.mpr
      ⟨no,(raw_left_cycles F i _).mpr (Or.inl rfl)⟩
    have hi : cycleIndex F i true ∈ T := Finset.mem_filter.mpr
      ⟨yes,(raw_left_cycles F i _).mpr (Or.inr rfl)⟩
    exact cycleIndices_distinct F i (Finset.card_le_one.mp unique _ lo _ hi)
  · intro noTrue
    obtain ⟨r,hr⟩ := nonempty
    have inside := Finset.mem_filter.mp hr
    rcases (raw_left_cycles F i r).mp inside.2 with eq | eq
    · exact eq ▸ inside.1
    · exact (noTrue (eq ▸ inside.1)).elim

private theorem wanted_iff (F : Formula v m len) (i : Fin v) (R : Finset (Fin (count ∅ F)))
    (mode : Mode (E ∅ F)) (route : RouteValid (E ∅ F) (menu (len := len) (fun _ : Fin v => false)) R mode) :
    mode (lastGadget F i) = wantedMode F i ↔ cycleIndex F i true ∈ R := by
  have label : E ∅ F (lastIndex F i) 0 = homeLabel F i := rowAt_label (E ∅ F) 0 (lastGadget F i).2
  rw [last_mode F i R mode route,wantedMode]
  rcases (raw_left_cycles F i (lastIndex F i)).mp label with isFalse | isTrue
  · have complement := home_modes_complement F i R (old_of_route (E ∅ F) route)
    simp only [isFalse, decide_eq_decide, cycleIndices_distinct F i, iff_false]
    tauto
  · simp [isTrue]

private def selectedRows (P : Finset Triple) (flags : ↥P → Bool) : Finset Triple :=
  (Finset.univ.filter (fun t => flags t = true)).image Subtype.val

private theorem selectedRows_mem {P : Finset Triple} (flags : ↥P → Bool) (t : ↥P) :
    t.val ∈ selectedRows P flags ↔ flags t = true := by
  constructor
  · rintro chosen
    obtain ⟨a,ha,same⟩ := Finset.mem_image.mp chosen
    exact (Subtype.ext same) ▸ (Finset.mem_filter.mp ha).2
  · intro yes
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩,rfl⟩

private theorem selectedRows_valid (hs : 0<s) (S : Switch h s) (F : Formula v m len)
    (sat : Satisfiable (sourceCNF F)) (P : Finset Triple)
    (same : P = trimBoard (coverBoard hs S F) (coverDemand s F)) (flags : ↥P → Bool)
    (valid : Satisfies flags (perfectCNF P)) :
    BoardValid (3*s*count ∅ F) (menu (len := len) (fun _ : Fin v => false)) (selectedRows P flags) := by
  classical
  intro i j
  have cover := (satisfies_cover_iff flags (matchingFiber P) (incident P)).mp valid (i,j)
  have countEq :
      (@Finset.filter Triple (fun t => t i=j) (fun _ => Classical.propDecidable _)
        (selectedRows P flags)).card = ((matchingFiber P (i,j)).filter (fun t => flags t = true)).card := by
    have standard :
        (@Finset.filter Triple (fun t => t i=j) (fun _ => Classical.propDecidable _)
          (selectedRows P flags)) = (selectedRows P flags).filter (fun t => t i=j) := by
      ext t
      simp only [Finset.mem_filter]
    rw [standard]
    unfold selectedRows matchingFiber
    rw [Finset.filter_image,Finset.card_image_of_injective _ Subtype.val_injective]
    simp only [Finset.filter_filter,and_comm]
  rw [countEq,cover]
  have full := trim_full_of_source_sat hs S F sat (i,j)
  rw [← same] at full
  by_cases demand : coverDemand s F (i,j)
  · have active : IsActive (3*s*count ∅ F) (menu (len := len) (fun _ : Fin v => false)) i j := demand
    rw [ite_eq_left (full.mpr demand), ite_eq_left active]
  · have inactive : ¬ IsActive (3*s*count ∅ F) (menu (len := len) (fun _ : Fin v => false)) i j := demand
    rw [ite_eq_right (fun present => demand (full.mp present)), ite_eq_right inactive]

/-- Every selected local phase of the last switch records the original positive bit. -/
theorem switchReplicaTap_eq (hs : 0<s) (S : Switch h s) (F : Formula v m len)
    (sat : Satisfiable (sourceCNF F))
    (flags : ↥(trimBoard (coverBoard hs S F) (coverDemand s F)) → Bool)
    (valid : Satisfies flags (perfectCNF (trimBoard (coverBoard hs S F) (coverDemand s F))))
    (p : Fin v × Fin s) : flags (switchReplicaTap hs S F p) = flags (tap hs S F p.1) := by
  let P := trimBoard (coverBoard hs S F) (coverDemand s F)
  let W := selectedRows P flags
  let emb := encodeEmb (E := E ∅ F) hs S
  let x := menu (len := len) (fun _ : Fin v => false)
  have subset : W ⊆ boardOf emb := by
    intro t ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    exact trim_subset _ _ a.property
  obtain ⟨A, rows⟩ := board_preimage subset
  have tagValid : TagValid emb x A := by
    apply (tagValid_map emb x A).mp
    rw [← rows]
    exact selectedRows_valid hs S F sat P rfl flags valid
  let model := concreteCover (E := E ∅ F) hs S
  let R := taggedRead S A
  have old : Old (E ∅ F) x R := abstract_read_of_valid model hs tagValid
  obtain ⟨mode,route,_⟩ := route_existsUnique (E ∅ F) old
  let mixed := taggedMix S R mode
  have mixRead : taggedRead S mixed = R := mix_read S R mode
  have mixValid : TagValid emb x mixed :=
    valid_of_route model hs (mixRead.symm ▸ route) (mix_part S R mode)
  have sameTags : A = mixed := (abstract_unique_cover model hs old).unique ⟨tagValid,rfl⟩ ⟨mixValid,mixRead⟩
  have tagMember (a : CoverTag (E ∅ F) S) : emb a ∈ W ↔ a ∈ A := by
    rw [rows]
    constructor
    · intro picked
      obtain ⟨b,member,same⟩ := Finset.mem_map.mp picked
      exact (emb.injective same) ▸ member
    · exact Finset.mem_map_of_mem emb
  apply Bool.eq_iff_iff.mpr
  rw [← selectedRows_mem flags,← selectedRows_mem flags]
  change emb (.inl (lastGadget F p.1,localRow S (wantedMode F p.1) p.2)) ∈ W ↔
    emb (.inr (cycleIndex F p.1 true)) ∈ W
  rw [tagMember,tagMember,sameTags,← mem_part,mix_part,← mem_taggedRead,mixRead]
  rw [localRow_membership]
  exact wanted_iff F p.1 R mode route

end PEqualNP.ResolutionCover.PerfectCover
