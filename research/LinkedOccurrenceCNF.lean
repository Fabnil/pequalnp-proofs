import PrivateOccurrenceClone

namespace PEqualNP.ResolutionCover.SliceComparator.OccurrenceCnf

open ParityWitnessGraph (CNF Holds)

variable {D W K : Type} [Fintype D]

private def comparators (lo hi : D → K) (d : D) : CNF (K ⊕ (D ⊕ W)) :=
  [implication (.inl (lo d)) (.inr (.inl d)), implication (.inr (.inl d)) (.inl (hi d))]

/-- The original data is private. The public ports give its permitted interval. -/
noncomputable def linked (F : CNF (D ⊕ W)) (lo hi : D → K) : CNF (K ⊕ (D ⊕ W)) :=
  (F.map fun C => C.map fun l => (Sum.inr l.1,l.2)) ++
    (Finset.univ : Finset D).toList.flatMap (comparators lo hi)

omit [Fintype D] in
private theorem holds_hidden (F : CNF (D ⊕ W)) (val : K ⊕ (D ⊕ W) → Bool) :
    Holds val (F.map fun C => C.map fun l => (Sum.inr l.1,l.2)) ↔ Holds (val ∘ Sum.inr) F := by
  constructor
  · intro valid C hC
    obtain ⟨l, hl, value⟩ := valid _ (List.mem_map.mpr ⟨C,hC,rfl⟩)
    obtain ⟨p, hp,rfl⟩ := List.mem_map.mp hl
    exact ⟨p,hp,value⟩
  · intro valid C hC
    obtain ⟨B, hB,rfl⟩ := List.mem_map.mp hC
    obtain ⟨p,hp,value⟩ := valid B hB
    exact ⟨(Sum.inr p.1,p.2), List.mem_map.mpr ⟨p,hp,rfl⟩,value⟩

theorem holds_linked_iff (F : CNF (D ⊕ W)) (lo hi : D → K) (ports : K → Bool)
    (old : D ⊕ W → Bool) :
    Holds (Sum.elim ports old) (linked F lo hi) ↔
      Holds old F ∧ ∀ d, ports (lo d) ≤ old (.inl d) ∧ old (.inl d) ≤ ports (hi d) := by
  let val := Sum.elim ports old
  rw [linked, holds_append, holds_hidden, holds_flatMap]
  change (Holds old F ∧ ∀ d ∈ (Finset.univ : Finset D).toList,
    Holds val (comparators lo hi d)) ↔ _
  have flags (d : D) :
      Holds val (comparators lo hi d) ↔ ports (lo d) ≤ old (.inl d) ∧ old (.inl d) ≤ ports (hi d) := by
    rw [comparators, holds_cons, holds_cons, implication_iff, implication_iff]
    simp [val,Holds]
  simp [flags]

theorem linked_width (F : CNF (D ⊕ W)) (lo hi : D → K) {k : ℕ}
    (width : ∀ C ∈ F, C.length ≤ k) : ∀ C ∈ linked F lo hi, C.length ≤ max k 2 := by
  intro C present
  rcases List.mem_append.mp present with body | edges
  · obtain ⟨B,hB,rfl⟩ := List.mem_map.mp body
    exact (by simpa using width B hB :
      (B.map (fun l => (Sum.inr l.1,l.2))).length ≤ k).trans (le_max_left _ _)
  · obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp edges
    simp only [comparators, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact le_max_right k 2

variable [DecidableEq D] [DecidableEq W] [Fintype W]

noncomputable def linkedClone (F : CNF (D ⊕ W)) (lo hi : D → K) :=
  clone (linked F lo hi)

theorem projected_linkedClone (F : CNF (D ⊕ W)) (lo hi : D → K) (ports : K → Bool) :
    (∃ witness, Holds (Sum.elim ports witness) (linkedClone F lo hi)) ↔
      ∃ x : D → Bool, (∃ w : W → Bool, Holds (Sum.elim x w) F) ∧
        ∀ d, ports (lo d) ≤ x d ∧ x d ≤ ports (hi d) := by
  rw [linkedClone, projected_clone]
  constructor
  · rintro ⟨w, valid⟩
    obtain ⟨body, bounds⟩ := (holds_linked_iff F lo hi ports w).mp valid
    refine ⟨w ∘ Sum.inl, ⟨w ∘ Sum.inr, ?_⟩, bounds⟩
    have same : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
      funext i
      cases i <;> rfl
    simpa only [same] using body
  · rintro ⟨x,⟨w,valid⟩,bounds⟩
    exact ⟨Sum.elim x w, (holds_linked_iff F lo hi ports _).mpr ⟨valid,bounds⟩⟩

theorem projected_equalPorts (F : CNF (D ⊕ W)) (ports : D → Bool) :
    (∃ witness, Holds (Sum.elim ports witness) (linkedClone F id id)) ↔
      ∃ w : W → Bool, Holds (Sum.elim ports w) F := by
  rw [projected_linkedClone]
  constructor
  · rintro ⟨x, ⟨w,valid⟩, bounds⟩
    have same : x = ports := funext fun d => le_antisymm (bounds d).2 (bounds d).1
    exact ⟨w, same ▸ valid⟩
  · intro h
    exact ⟨ports, h, fun _ => ⟨le_rfl,le_rfl⟩⟩

theorem linkedClone_width (F : CNF (D ⊕ W)) (lo hi : D → K)
    (width : ∀ C ∈ F, C.length ≤ 3) : ∀ C ∈ linkedClone F lo hi, C.length ≤ 3 := by
  exact clause_width_clone (linked F lo hi) (linked_width F lo hi width)

variable [DecidableEq K]

omit [Fintype W] in
private theorem uses_linked_visible (F : CNF (D ⊕ W)) (lo hi : D → K) (port : K) :
    uses (linked F lo hi) (.inl port) =
      (Finset.univ : Finset D).toList.countP (fun d => decide (lo d = port)) +
      (Finset.univ : Finset D).toList.countP (fun d => decide (hi d = port)) := by
  have hidden (G : CNF (D ⊕ W)) :
      uses (G.map fun C => C.map fun l => (Sum.inr l.1,l.2)) (Sum.inl port : K ⊕ (D ⊕ W)) = 0 := by
    induction G with
    | nil => rfl
    | cons C G ih =>
      change uses ([C.map (fun l => (Sum.inr l.1,l.2))] ++
        G.map (fun C => C.map (fun l => (Sum.inr l.1,l.2)))) (.inl port) = 0
      rw [uses_append, ih, Nat.add_zero]
      simp [uses, Function.comp_def]
  have block (d : D) :
      uses (comparators (W:=W) lo hi d) (.inl port) =
        (if lo d = port then 1 else 0) + (if hi d = port then 1 else 0) := by
    by_cases first : lo d = port <;> by_cases last : hi d = port <;>
      simp [comparators, uses, implication, first, last]
  have count (L : List D) :
      uses (L.flatMap (comparators (W:=W) lo hi)) (.inl port) =
        L.countP (fun d => decide (lo d = port)) + L.countP (fun d => decide (hi d = port)) := by
    induction L with
    | nil => rfl
    | cons d L ih =>
      rw [List.flatMap_cons, uses_append, block, ih, List.countP_cons, List.countP_cons]
      by_cases first : lo d = port <;> by_cases last : hi d = port <;> simp [first,last] <;> omega
  rw [linked, uses_append, hidden, Nat.zero_add, count]

private theorem count_injective {f : D → K} (hf : Function.Injective f) (y : K) :
    (Finset.univ : Finset D).toList.countP (fun d => decide (f d = y)) ≤ 1 := by
  by_cases hit : ∃ d, f d = y
  · obtain ⟨d,hd⟩ := hit
    have eq : (Finset.univ : Finset D).toList.countP (fun a => decide (f a = y)) =
        (Finset.univ : Finset D).toList.count d := by
      rw [List.count_eq_countP]
      apply List.countP_congr
      intro a _
      simp only [decide_eq_true_eq, beq_iff_eq]
      rw [← hd]
      exact hf.eq_iff
    rw [eq, List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]
  · have zero : (Finset.univ : Finset D).toList.countP (fun d => decide (f d = y)) = 0 :=
      List.countP_eq_zero.mpr (fun d _ h => hit ⟨d,of_decide_eq_true h⟩)
    simp [zero]

theorem linkedClone_visible_le_two (F : CNF (D ⊕ W)) {lo hi : D → K}
    (left : Function.Injective lo) (right : Function.Injective hi) (port : K) :
    uses (linkedClone F lo hi) (.inl port) ≤ 2 := by
  rw [linkedClone, uses_clone_visible, uses_linked_visible]
  exact Nat.add_le_add (count_injective left port) (count_injective right port)

theorem linkedClone_visible_le_one (F : CNF (D ⊕ W)) {lo hi : D → K}
    (left : Function.Injective lo) (right : Function.Injective hi)
    (apart : ∀ a b, lo a ≠ hi b) (port : K) :
    uses (linkedClone F lo hi) (.inl port) ≤ 1 := by
  rw [linkedClone, uses_clone_visible, uses_linked_visible]
  by_cases hit : ∃ a, lo a = port
  · obtain ⟨a,ha⟩ := hit
    have zero : (Finset.univ : Finset D).toList.countP (fun d => decide (hi d = port)) = 0 :=
      List.countP_eq_zero.mpr (fun d _ h => apart a d (ha.trans (of_decide_eq_true h).symm))
    simpa [zero] using count_injective left port
  · have zero : (Finset.univ : Finset D).toList.countP (fun d => decide (lo d = port)) = 0 :=
      List.countP_eq_zero.mpr (fun d _ h => hit ⟨d,of_decide_eq_true h⟩)
    simpa [zero] using count_injective right port

theorem linkedClone_private_le_three (F : CNF (D ⊕ W)) (lo hi : D → K)
    (w : (D ⊕ W) ⊕ Position (linked F lo hi)) :
    uses (linkedClone F lo hi) (.inr w) ≤ 3 :=
  uses_clone_private (linked F lo hi) w

end PEqualNP.ResolutionCover.SliceComparator.OccurrenceCnf
