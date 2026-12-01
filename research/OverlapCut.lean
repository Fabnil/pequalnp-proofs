import ReadTwiceProjection

namespace PEqualNP.ResolutionCover.SliceComparator.OverlapCut

open ParityWitnessGraph (CNF Holds)
open ReadTwiceProjection (occurrences)

abbrev Var (m L : ℕ) := Fin (L+1) × Fin m

/-- Clauses are globally indexed. Each transition reads only the two adjacent layers. -/
structure Blocks (m L : ℕ) where
  start : CNF (Var m L)
  edge : Fin L → CNF (Var m L)
  finish : CNF (Var m L)
  startLocal : ∀ C ∈ start, ∀ l ∈ C, l.1.1 = 0
  edgeLocal : ∀ i, ∀ C ∈ edge i, ∀ l ∈ C, l.1.1 = i.castSucc ∨ l.1.1 = i.succ
  finishLocal : ∀ C ∈ finish, ∀ l ∈ C, l.1.1 = Fin.last L

def Appears {V : Type} (F : CNF V) (v : V) : Prop :=
  ∃ C ∈ F, ∃ b : Bool, (v,b) ∈ C

theorem holds_congr_of_appears {V : Type} {F : CNF V} {a b : V → Bool}
    (agrees : ∀ v, Appears F v → a v = b v) : Holds a F ↔ Holds b F := by
  constructor
  · intro h C hc
    obtain ⟨⟨v,s⟩, hl, hv⟩ := h C hc
    exact ⟨(v,s), hl, (agrees v ⟨C,hc,s,hl⟩).symm.trans hv⟩
  · intro h C hc
    obtain ⟨⟨v,s⟩, hl, hv⟩ := h C hc
    exact ⟨(v,s), hl, (agrees v ⟨C,hc,s,hl⟩).trans hv⟩

theorem appears_iff_occurrences_pos {V : Type} [DecidableEq V] (F : CNF V) (v : V) :
    Appears F v ↔ 0 < occurrences F v := by
  simp only [occurrences, List.countP_pos_iff, List.mem_flatten, decide_eq_true_eq]
  constructor
  · rintro ⟨C,hC,b,hb⟩
    exact ⟨(v,b), ⟨C,hC,hb⟩, rfl⟩
  · rintro ⟨⟨w,b⟩, ⟨C,hC,hl⟩, eq⟩
    change w = v at eq
    subst w
    exact ⟨C,hC,b,hl⟩

variable {m L : ℕ} (B : Blocks m L)

def prefixCNF (i : Fin (L+1)) : CNF (Var m L) :=
  B.start ++ ((List.ofFn B.edge).take i.val).flatten

def suffix (i : Fin (L+1)) : CNF (Var m L) :=
  ((List.ofFn B.edge).drop i.val).flatten ++ B.finish

def all : CNF (Var m L) := B.start ++ (List.ofFn B.edge).flatten ++ B.finish

theorem prefix_append_suffix (i : Fin (L+1)) : prefixCNF B i ++ suffix B i = all B := by
  unfold prefixCNF suffix all
  rw [List.append_assoc, ← List.append_assoc _ _ B.finish,
    ← List.flatten_append, List.take_append_drop, ← List.append_assoc]

@[simp] theorem prefix_zero : prefixCNF B 0 = B.start := by simp [prefixCNF]

theorem prefix_succ (i : Fin L) :
    prefixCNF B i.succ = prefixCNF B i.castSucc ++ B.edge i := by
  have inside : i.val < (List.ofFn B.edge).length := by simp
  simp [prefixCNF, List.take_succ_eq_append_getElem inside, List.append_assoc]

@[simp] theorem suffix_last : suffix B (Fin.last L) = B.finish := by
  have whole : (List.ofFn B.edge).length ≤ L := by simp
  simp [suffix, List.drop_eq_nil_of_le whole]

theorem mem_prefix_iff (i : Fin (L+1)) (C : List (Var m L × Bool)) :
    C ∈ prefixCNF B i ↔ C ∈ B.start ∨ ∃ j : Fin L, j.val < i.val ∧ C ∈ B.edge j := by
  unfold prefixCNF
  rw [List.mem_append, List.mem_flatten]
  apply or_congr_right
  constructor
  · rintro ⟨F,hF,hC⟩
    obtain ⟨j,hj,equal⟩ := List.mem_take_iff_getElem.mp hF
    have first := (Nat.lt_min.mp hj).1
    have second : j < L := by simpa using (Nat.lt_min.mp hj).2
    exact ⟨⟨j,second⟩, first, by simpa [← equal] using hC⟩
  · rintro ⟨j,first,hC⟩
    exact ⟨B.edge j, List.mem_take_iff_getElem.mpr
      ⟨j.val, Nat.lt_min.mpr ⟨first, by simp⟩, by simp⟩, hC⟩

theorem mem_suffix_iff (i : Fin (L+1)) (C : List (Var m L × Bool)) :
    C ∈ suffix B i ↔ (∃ j : Fin L, i.val ≤ j.val ∧ C ∈ B.edge j) ∨ C ∈ B.finish := by
  unfold suffix
  rw [List.mem_append, List.mem_flatten]
  apply or_congr_left
  constructor
  · rintro ⟨F,hF,hC⟩
    obtain ⟨off,hj,equal⟩ := List.mem_drop_iff_getElem.mp hF
    have le : i.val ≤ i.val + off := Nat.le_add_right _ _
    have lt : i.val + off < L := by simpa [Nat.add_comm] using hj
    exact ⟨⟨i.val+off,lt⟩,le,by simpa [← equal] using hC⟩
  · rintro ⟨j,le,hC⟩
    let off := j.val - i.val
    have sum : i.val + off = j.val := Nat.add_sub_of_le le
    have inside : off + i.val < (List.ofFn B.edge).length := by
      rw [Nat.add_comm, sum, List.length_ofFn]
      exact j.isLt
    exact ⟨B.edge j, List.mem_drop_iff_getElem.mpr
      ⟨off,inside,by simp [sum]⟩, hC⟩

theorem prefix_local {i : Fin (L+1)} {v : Var m L}
    (seen : Appears (prefixCNF B i) v) : v.1.val ≤ i.val := by
  obtain ⟨C,hC,b,hb⟩ := seen
  rcases (mem_prefix_iff B i C).mp hC with hs | ⟨j,old,he⟩
  · have eq := B.startLocal C hs (v,b) hb
    rw [eq]
    exact Nat.zero_le _
  · rcases B.edgeLocal j C he (v,b) hb with eq | eq <;> rw [eq]
    · exact Nat.le_of_lt old
    · exact Nat.succ_le_of_lt old

theorem suffix_local {i : Fin (L+1)} {v : Var m L}
    (seen : Appears (suffix B i) v) : i.val ≤ v.1.val := by
  obtain ⟨C,hC,b,hb⟩ := seen
  rcases (mem_suffix_iff B i C).mp hC with ⟨j,new,he⟩ | hf
  · rcases B.edgeLocal j C he (v,b) hb with eq | eq <;> rw [eq]
    · exact new
    · exact new.trans (Nat.le_succ _)
  · have eq := B.finishLocal C hf (v,b) hb
    rw [eq]
    exact Nat.le_of_lt_succ i.isLt

def Shared (i : Fin (L+1)) (v : Var m L) : Prop :=
  Appears (prefixCNF B i) v ∧ Appears (suffix B i) v

theorem shared_layer {i : Fin (L+1)} {v : Var m L} (both : Shared B i v) : v.1 = i :=
  Fin.ext (Nat.le_antisymm (prefix_local B both.1) (suffix_local B both.2))

private def edgeValues (i : Fin L) (x y : LayeredWord m) (v : Var m L) : Bool :=
  if v.1 = i.castSucc then x v.2 else y v.2

noncomputable def graph : LayeredCutGraph m L := by
  classical
  exact {
    start := fun x => decide (Holds (fun v => x v.2) B.start)
    edge := fun i x y => decide (Holds (edgeValues i x y) (B.edge i))
    finish := fun x => decide (Holds (fun v => x v.2) B.finish)
  }

theorem holds_start (a : Var m L → Bool) :
    (graph B).start (fun j => a (0,j)) = true ↔ Holds a B.start := by
  simp only [graph, decide_eq_true_eq]
  apply holds_congr_of_appears
  rintro ⟨layer,j⟩ ⟨C,hC,b,hb⟩
  have eq : layer = 0 := B.startLocal C hC ((layer,j),b) hb
  simp [eq]

theorem holds_finish (a : Var m L → Bool) :
    (graph B).finish (fun j => a (Fin.last L,j)) = true ↔ Holds a B.finish := by
  simp only [graph, decide_eq_true_eq]
  apply holds_congr_of_appears
  rintro ⟨layer,j⟩ ⟨C,hC,b,hb⟩
  have eq : layer = Fin.last L := B.finishLocal C hC ((layer,j),b) hb
  simp [eq]

theorem holds_edge (i : Fin L) (a : Var m L → Bool) :
    (graph B).edge i (fun j => a (i.castSucc,j)) (fun j => a (i.succ,j)) = true ↔
      Holds a (B.edge i) := by
  simp only [graph, decide_eq_true_eq]
  apply holds_congr_of_appears
  rintro ⟨layer,j⟩ ⟨C,hC,b,hb⟩
  have distinct : i.succ ≠ i.castSucc := by
    intro h
    have := congrArg Fin.val h
    simp at this
  rcases B.edgeLocal i C hC ((layer,j),b) hb with eq | eq <;>
    have h : layer = _ := eq <;> simp [edgeValues,h,distinct]

theorem exists_fullPath_of_model {a : Var m L → Bool}
    (model : Holds a (all B)) : (graph B).HasFullPath := by
  refine ⟨fun i j => a (i,j), ?_⟩
  constructor
  · apply (holds_start B a).mpr
    intro C hC
    exact model C (List.mem_append_left _ (List.mem_append_left _ hC))
  · apply (holds_finish B a).mpr
    intro C hC
    exact model C (List.mem_append_right _ hC)
  · intro i
    apply (holds_edge B i a).mpr
    intro C hC
    have he : B.edge i ∈ List.ofFn B.edge := by simp
    exact model C (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatten_of_mem he hC)))

/-- Project the prefix onto the common variables of the prefix and the suffix. -/
def Projected (i : Fin (L+1)) (x : LayeredWord m) : Prop :=
  ∃ a : Var m L → Bool, Holds a (prefixCNF B i) ∧
    ∀ j, Shared B i (i,j) → a (i,j) = x j

noncomputable def cut (i : Fin (L+1)) (x : LayeredWord m) : Bool := by
  classical
  exact decide (Projected B i x)

@[simp] theorem cut_eq_true (i : Fin (L+1)) (x : LayeredWord m) :
    cut B i x = true ↔ Projected B i x := by simp [cut]

theorem cut_valid (safe : ¬ (graph B).HasFullPath) : LayeredGraphCut (graph B) (cut B) := by
  classical
  constructor
  · intro x valid
    apply (cut_eq_true B 0 x).mpr
    exact ⟨fun v => x v.2, by simpa [graph] using valid, fun _ _ => rfl⟩
  · intro x valid
    apply Bool.eq_false_of_not_eq_true
    intro hc
    obtain ⟨a,old,agrees⟩ := (cut_eq_true B _ _).mp hc
    have finish : Holds (fun v : Var m L => x v.2) B.finish := by
      simpa [graph] using valid
    let revised (v : Var m L) :=
      if Appears (prefixCNF B (Fin.last L)) v then a v else x v.2
    have prefixOk : Holds revised (prefixCNF B (Fin.last L)) :=
      (holds_congr_of_appears (fun v seen => by simp [revised,seen])).mp old
    have finishOk : Holds revised B.finish := by
      apply (holds_congr_of_appears (b := fun v => x v.2) ?_).mpr finish
      rintro ⟨layer,j⟩ ⟨C,hC,b,hb⟩
      have eq : layer = Fin.last L := B.finishLocal C hC ((layer,j),b) hb
      subst layer
      by_cases seen : Appears (prefixCNF B (Fin.last L)) (Fin.last L,j)
      · have future : Appears (suffix B (Fin.last L)) (Fin.last L,j) := by
          simpa using (show Appears B.finish (Fin.last L,j) from ⟨C,hC,b,hb⟩)
        simpa [revised,seen] using agrees j ⟨seen,future⟩
      · simp [revised,seen]
    apply safe (exists_fullPath_of_model B (a:=revised) ?_)
    rw [← prefix_append_suffix B (Fin.last L), suffix_last]
    simpa [Holds, List.mem_append, or_imp, forall_and] using And.intro prefixOk finishOk
  · intro i x y valid
    apply Bool.le_iff_imp.mpr
    intro accepted
    obtain ⟨a,old,agrees⟩ := (cut_eq_true B _ _).mp accepted
    have edge : Holds (edgeValues i x y) (B.edge i) := by
      simpa [graph] using valid
    let revised (v : Var m L) :=
      if v.1 = i.succ then y v.2
      else if v.1 = i.castSucc ∧ ¬ Appears (prefixCNF B i.castSucc) v then x v.2
      else a v
    have beforeOk : Holds revised (prefixCNF B i.castSucc) := by
      apply (holds_congr_of_appears ?_).mp old
      intro v seen
      have before := prefix_local B seen
      have neq : v.1 ≠ i.succ := by
        intro eq
        rw [eq] at before
        exact (Nat.not_succ_le_self _) before
      simp [revised,neq,seen]
    have diff : i.succ ≠ i.castSucc := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have edgeOk : Holds revised (B.edge i) := by
      apply (holds_congr_of_appears ?_).mpr edge
      rintro ⟨layer,j⟩ ⟨C,hC,b,hb⟩
      rcases B.edgeLocal i C hC ((layer,j),b) hb with left | right
      · have h : layer = i.castSucc := left
        subst layer
        by_cases seen : Appears (prefixCNF B i.castSucc) (i.castSucc,j)
        · have membership : C ∈ suffix B i.castSucc :=
            (mem_suffix_iff B i.castSucc C).mpr (Or.inl ⟨i,le_rfl,hC⟩)
          have future : Appears (suffix B i.castSucc) (i.castSucc,j) := ⟨C,membership,b,hb⟩
          simpa [revised,edgeValues,diff.symm,seen] using agrees j ⟨seen,future⟩
        · simp [revised,edgeValues,diff.symm,seen]
      · have h : layer = i.succ := right
        subst layer
        simp [revised,edgeValues,diff]
    apply (cut_eq_true B _ _).mpr
    refine ⟨revised, ?_, fun j _ => by simp [revised]⟩
    rw [prefix_succ]
    simpa [Holds, List.mem_append, or_imp, forall_and] using And.intro beforeOk edgeOk

theorem prefix_suffix_occurrences (i : Fin (L+1)) (v : Var m L) :
    occurrences (prefixCNF B i) v + occurrences (suffix B i) v = occurrences (all B) v := by
  rw [← prefix_append_suffix B i]
  simp [occurrences, List.countP_append]

theorem prefix_occurrences_le (i : Fin (L+1)) (v : Var m L) :
    occurrences (prefixCNF B i) v ≤ occurrences (all B) v := by
  rw [← prefix_suffix_occurrences B i v]
  exact Nat.le_add_right _ _

theorem shared_prefix_occurrences_le_one
    (bounded : ∀ v, occurrences (all B) v ≤ 2)
    {i : Fin (L+1)} {v : Var m L} (shared : Shared B i v) :
    occurrences (prefixCNF B i) v ≤ 1 := by
  have after := (appears_iff_occurrences_pos _ _).mp shared.2
  have total := prefix_suffix_occurrences B i v
  have bound := bounded v
  omega

private def renameLiteral (l : Var m L × Bool) : Fin m × Bool := (l.1.2,l.2)

private theorem holds_renamed (F : CNF (Var m L)) (x : LayeredWord m) :
    Holds x (F.map (List.map renameLiteral)) ↔ Holds (fun v => x v.2) F := by
  constructor
  · intro h C hC
    obtain ⟨l,hl,equal⟩ := h (C.map renameLiteral) (List.mem_map.mpr ⟨C,hC,rfl⟩)
    obtain ⟨old,member,rfl⟩ := List.mem_map.mp hl
    exact ⟨old,member,equal⟩
  · intro h C hC
    obtain ⟨old,member,rfl⟩ := List.mem_map.mp hC
    obtain ⟨l,hl,equal⟩ := h old member
    exact ⟨renameLiteral l,List.mem_map.mpr ⟨l,hl,rfl⟩,equal⟩

/-- With two global occurrences per variable, every overlap projection has a CNF
which uses each current-layer variable at most once. -/
theorem exists_readOnce_projection (bounded : ∀ v, occurrences (all B) v ≤ 2)
    (i : Fin (L+1)) :
    ∃ F : CNF (Fin m), (∀ j, occurrences F j ≤ 1) ∧
      ∀ x : LayeredWord m, Holds x F ↔ cut B i x = true := by
  classical
  let hidden : Finset (Var m L) := Finset.univ.filter (fun v => ¬ Shared B i v)
  have exposed (v : Var m L) : v ∉ hidden ↔ Shared B i v := by simp [hidden]
  have cap (v : Var m L) (_ : v ∈ hidden) : occurrences (prefixCNF B i) v ≤ 2 :=
    (prefix_occurrences_le B i v).trans (bounded v)
  obtain ⟨F,vanish,counts,project⟩ :=
    ReadTwiceProjection.exists_projection hidden (prefixCNF B i) cap
  have allShared (v : Var m L) (occurs : Appears F v) : Shared B i v := by
    apply (exposed v).mp
    intro erased
    have pos := (appears_iff_occurrences_pos _ _).mp occurs
    rw [vanish v erased] at pos
    exact (Nat.lt_irrefl 0) pos
  refine ⟨F.map (List.map renameLiteral), ?_, ?_⟩
  · intro j
    have equalCount : occurrences (F.map (List.map renameLiteral)) j = occurrences F (i,j) := by
      simp only [occurrences, ← List.map_flatten, List.countP_map]
      apply List.countP_congr
      rintro ⟨⟨layer,k⟩,polarity⟩ hl
      have seen : Appears F (layer,k) := by
        obtain ⟨C,hC,member⟩ := List.mem_flatten.mp hl
        exact ⟨C,hC,polarity,member⟩
      have equal : layer = i := shared_layer B (allShared _ seen)
      constructor
      · intro hit
        have key : k = j := of_decide_eq_true hit
        exact decide_eq_true (Prod.ext equal key)
      · intro hit
        have pair : (layer,k) = (i,j) := of_decide_eq_true hit
        exact decide_eq_true (congrArg Prod.snd pair)
    rw [equalCount]
    by_cases shared : Shared B i (i,j)
    · exact (counts _).trans (shared_prefix_occurrences_le_one B bounded shared)
    · have erased : (i,j) ∈ hidden := by simp [hidden,shared]
      rw [vanish _ erased]
      exact Nat.zero_le _
  · intro x
    rw [holds_renamed, project, cut_eq_true]
    constructor
    · rintro ⟨a,agrees,valid⟩
      exact ⟨a,valid,fun j shared => agrees (i,j) ((exposed _).mpr shared)⟩
    · rintro ⟨a,valid,agrees⟩
      refine ⟨a, ?_, valid⟩
      rintro ⟨layer,j⟩ outside
      have shared := (exposed _).mp outside
      have equal : layer = i := shared_layer B shared
      subst layer
      exact agrees j shared

/-- A safe read-twice stream has a coherent cut represented by read-once CNFs. -/
theorem exists_readOnce_cut (bounded : ∀ v, occurrences (all B) v ≤ 2)
    (safe : ¬ (graph B).HasFullPath) :
    ∃ c : Fin (L+1) → LayeredWord m → Bool, LayeredGraphCut (graph B) c ∧
      ∀ i, ∃ F : CNF (Fin m), (∀ j, occurrences F j ≤ 1) ∧
        ∀ x : LayeredWord m, Holds x F ↔ c i x = true :=
  ⟨cut B, cut_valid B safe, exists_readOnce_projection B bounded⟩

end PEqualNP.ResolutionCover.SliceComparator.OverlapCut
