import CbEssentialSupport
import ParityWitnessGraph

namespace PEqualNP.ResolutionCover.SliceComparator.AlternatingCycleCut

open PEqualNP.Outside.L_lib_823 (Cb)
open ParityWitnessGraph (CNF Holds)

variable {m s : ℕ}

def next (i : Fin m) : Fin m :=
  if inside : i.val + 1 < m then ⟨i.val + 1, inside⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

def constraint (i : Fin m) (X : LayeredWord m) : Bool :=
  if i.val + 1 = m then decide (X i ≠ X (next i)) else decide (X i = X (next i))

def part (parity : ℕ) (X : LayeredWord m) : Bool :=
  decide (∀ i : Fin m, i.val % 2 = parity → constraint i X = true)

abbrev P (X : LayeredWord m) : Bool := part 0 X
abbrev Q (X : LayeredWord m) : Bool := part 1 X

/-- Both transitions test the middle state, one on each parity of cycle edges. -/
def graph (m : ℕ) : LayeredCutGraph m 2 where
  start := fun _ => true
  finish := fun _ => true
  edge i X Y := if i.val = 0 then P Y else Q X

theorem disjoint (positive : 0 < m) {X : LayeredWord m} (yes : P X = true) (no : Q X = true) :
    False := by
  have all (i : Fin m) : constraint i X = true := by
    rcases Nat.mod_two_eq_zero_or_one i.val with even | odd
    · exact of_decide_eq_true yes i even
    · exact of_decide_eq_true no i odd
  let first : Fin m := ⟨0, positive⟩
  have constant (k : ℕ) (inside : k < m) : X ⟨k, inside⟩ = X first := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let i : Fin m := ⟨k, Nat.lt_of_succ_lt inside⟩
      have successor : next i = ⟨k+1, inside⟩ := by
        simp [next, i, inside]
      have regular : i.val + 1 ≠ m := Nat.ne_of_lt inside
      have same : X i = X ⟨k+1, inside⟩ := by
        simpa only [constraint, ite_eq_right regular, successor, decide_eq_true_eq] using all i
      exact same.symm.trans (ih i.isLt)
  let last : Fin m := ⟨m-1, by omega⟩
  have wraps : last.val + 1 = m := by dsimp [last]; omega
  have successor : next last = first := by
    have outside : ¬ last.val + 1 < m := by omega
    simp [next, outside, first]
  have different : X last ≠ X first := by
    simpa only [constraint, ite_eq_left wraps, successor, decide_eq_true_eq] using all last
  exact different (constant last.val last.isLt)

theorem no_fullPath (positive : 0 < m) : ¬ (graph m).HasFullPath := by
  rintro ⟨path, valid⟩
  exact disjoint positive (show P (path 1) = true from valid.edges 0)
    (show Q (path 1) = true from valid.edges 1)

def prefixWord (k : ℕ) : LayeredWord m := fun i => decide (i.val < k)

private def breakIndex (m k : ℕ) : ℕ := if k = 0 then m-1 else k-1

private theorem constraint_prefix (i : Fin m) {k : ℕ} (within : k ≤ m) :
    constraint i (prefixWord k) = true ↔ i.val ≠ breakIndex m k := by
  have inside := i.isLt
  by_cases wraps : i.val + 1 = m
  · have outside : ¬ i.val + 1 < m := by omega
    have successor : (next i).val = 0 := by simp [next, outside]
    rw [constraint, ite_eq_left wraps, decide_eq_true_eq]
    simp only [prefixWord, successor]
    by_cases atZero : k = 0
    · have last : i.val = m-1 := by omega
      simp [atZero, breakIndex, last]
    · have kPos : 0 < k := by omega
      simp [kPos, breakIndex, atZero]
      omega
  · have below : i.val + 1 < m := by omega
    have successor : (next i).val = i.val + 1 := by simp [next, below]
    rw [constraint, ite_eq_right wraps, decide_eq_true_eq]
    simp only [prefixWord, successor]
    by_cases atZero : k = 0
    · have notLast : i.val ≠ m-1 := by omega
      simp [atZero, breakIndex, notLast]
    · by_cases before : i.val < k <;> by_cases after : i.val + 1 < k <;>
        simp [breakIndex, atZero, before, after] <;> omega

private theorem part_prefix (positive : 0 < m) {k : ℕ} (within : k ≤ m) (parity : ℕ) :
    part parity (prefixWord (m := m) k) = true ↔ breakIndex m k % 2 ≠ parity := by
  have bounded : breakIndex m k < m := by
    unfold breakIndex
    split <;> omega
  let bad : Fin m := ⟨breakIndex m k, bounded⟩
  simp only [part, decide_eq_true_eq]
  constructor
  · intro all same
    exact ((constraint_prefix bad within).mp (all bad same)) rfl
  · intro except i matching
    apply (constraint_prefix i within).mpr
    intro equal
    exact except (by rw [← equal]; exact matching)

/-- The two prefixes adjacent at p satisfy opposite sides of the cycle. -/
theorem prefix_neighbors (positive : 0 < m) (even : m % 2 = 0) (p : Fin m) :
    (P (prefixWord (m := m) p.val) = true ∧ Q (prefixWord (m := m) (p.val+1)) = true) ∨
      (Q (prefixWord (m := m) p.val) = true ∧ P (prefixWord (m := m) (p.val+1)) = true) := by
  have inside := p.isLt
  have nextWithin : p.val + 1 ≤ m := inside
  have changed : breakIndex m p.val % 2 ≠ breakIndex m (p.val+1) % 2 := by
    unfold breakIndex
    rw [ite_eq_right (by omega : p.val+1 ≠ 0)]
    split <;> omega
  rcases Nat.mod_two_eq_zero_or_one (breakIndex m p.val) with leftEven | leftOdd
  · exact Or.inr ⟨(part_prefix positive inside.le 1).mpr (by omega),
      (part_prefix positive nextWithin 0).mpr (by omega)⟩
  · exact Or.inl ⟨(part_prefix positive inside.le 0).mpr (by omega),
      (part_prefix positive nextWithin 1).mpr (by omega)⟩

def Separates (F : LayeredWord m → Bool) : Prop :=
  (∀ X, P X = true → F X = true) ∧ ∀ X, Q X = true → F X = false

theorem separator_on_prefix (positive : 0 < m) (even : m % 2 = 0)
    {F : LayeredWord m → Bool} (separator : Separates F) {k : ℕ} (within : k ≤ m) :
    F (prefixWord k) = decide (k % 2 = 0) := by
  by_cases parity : k % 2 = 0
  · rw [decide_eq_true parity]
    apply separator.1
    apply (part_prefix positive within 0).mpr
    unfold breakIndex
    split <;> omega
  · rw [decide_eq_false parity]
    apply separator.2
    apply (part_prefix positive within 1).mpr
    unfold breakIndex
    split <;> omega

theorem middle_separates {c : Fin 3 → LayeredWord m → Bool}
    (cut : LayeredGraphCut (graph m) c) : Separates (c 1) := by
  constructor
  · intro X yes
    have edge : (graph m).edge 0 X X = true := yes
    exact Bool.le_iff_imp.mp (cut.step 0 edge) (cut.accepts X rfl)
  · intro X no
    have edge : (graph m).edge 1 X X = true := no
    apply Bool.eq_false_of_not_eq_true
    intro accepted
    have reaches := Bool.le_iff_imp.mp (cut.step 1 edge) accepted
    exact Bool.false_ne_true ((cut.rejects X rfl).symm.trans reaches)

/-- Every support of a separator contains every data coordinate. -/
theorem support_is_full (positive : 0 < m) (even : m % 2 = 0)
    {F : LayeredWord m → Bool} {S : Finset (Fin m)} (separator : Separates F)
    (reads : ∀ X Y, (∀ i ∈ S, X i = Y i) → F X = F Y) :
    S = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro p
  by_contra missed
  have same (i : Fin m) (used : i ∈ S) : prefixWord p.val i = prefixWord (p.val+1) i := by
    have different : i.val ≠ p.val := fun equal => missed (Fin.ext equal ▸ used)
    apply Bool.eq_iff_iff.mpr
    simp only [prefixWord, decide_eq_true_eq]
    omega
  have equal := reads (prefixWord p.val) (prefixWord (p.val+1)) same
  rcases prefix_neighbors positive even p with ⟨yes, no⟩ | ⟨no, yes⟩
  · exact Bool.false_ne_true ((separator.1 _ yes).symm.trans (equal.trans (separator.2 _ no))).symm
  · exact Bool.false_ne_true ((separator.2 _ no).symm.trans (equal.trans (separator.1 _ yes)))

theorem cut_budget_ge (positive : 0 < m) (even : m % 2 = 0)
    {c : Fin 3 → LayeredWord m → Bool} (cut : LayeredGraphCut (graph m) c)
    (fits : ∀ i, Cb (Fin m) s (c i)) : m - 1 ≤ s := by
  obtain ⟨S, cap, reads⟩ := cb_essential_support (fits 1)
  rw [support_is_full positive even (middle_separates cut) reads,
    Finset.card_univ, Fintype.card_fin] at cap
  omega

private theorem cb_constraint (i : Fin m) : Cb (Fin m) 5 (constraint i) := by
  have unequal := (Cb.var i).xor (Cb.var (next i))
  by_cases wraps : i.val + 1 = m
  · apply (unequal.mono (S' := 5) (by decide)).congr
    intro X
    cases start : X i <;> cases finish : X (next i) <;> simp [constraint, wraps, start, finish]
  · apply unequal.not.congr
    intro X
    cases start : X i <;> cases finish : X (next i) <;> simp [constraint, wraps, start, finish]

theorem cb_part (parity : ℕ) : Cb (Fin m) (6*m+1) (part parity) := by
  let gate (i : Fin m) (X : LayeredWord m) :=
    if i.val % 2 = parity then constraint i X else true
  have each (i : Fin m) : Cb (Fin m) 5 (gate i) := by
    by_cases keep : i.val % 2 = parity
    · simpa [gate, keep] using cb_constraint i
    · simpa [gate, keep] using (Cb.const (ι := Fin m) true).mono (S' := 5) (by decide)
  have all := Cb.bigAnd each
  rw [Fintype.card_fin] at all
  apply (all.mono (S' := 6*m+1) (by omega)).congr
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [part, decide_eq_true_eq, gate]
  constructor
  · intro branch i keep
    simpa only [ite_eq_left keep] using branch i
  · intro branch i
    split
    next keep => exact branch i keep
    next => rfl

theorem exists_compiled_cut (positive : 0 < m) :
    ∃ c, LayeredGraphCut (graph m) c ∧ ∀ i, Cb (Fin m) (6*m+1) (c i) := by
  let c (i : Fin 3) (X : LayeredWord m) :=
    match i.val with
    | 0 => true
    | 1 => P X
    | _ => false
  refine ⟨c, ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩, ?_⟩
  · intro i X Y edge
    fin_cases i
    · exact Bool.le_iff_imp.mpr (fun _ => edge)
    · change Q X = true at edge
      change P X ≤ false
      exact Bool.le_iff_imp.mpr (fun yes => (disjoint positive yes edge).elim)
  · intro i
    fin_cases i
    · exact (Cb.const true).mono (by omega)
    · exact cb_part 0
    · exact (Cb.const false).mono (by omega)

private def clausePair {V : Type} (port : Fin m → V) (i : Fin m) : CNF V :=
  let a := port i
  let b := port (next i)
  if i.val + 1 = m then [[(a,true),(b,true)], [(a,false),(b,false)]]
  else [[(a,false),(b,true)], [(a,true),(b,false)]]

private theorem holds_clausePair {V : Type} (port : Fin m → V) (i : Fin m) (X : V → Bool) :
    Holds X (clausePair port i) ↔ constraint i (X ∘ port) = true := by
  by_cases wraps : i.val+1 = m <;>
    cases a : X (port i) <;> cases b : X (port (next i)) <;>
    simp [clausePair, wraps, Holds, constraint, Function.comp_apply, a, b, or_imp, forall_and,
      exists_or]

private def partCNF {V : Type} (port : Fin m → V) (parity : ℕ) : CNF V :=
  ((List.finRange m).filter fun i => decide (i.val % 2 = parity)).flatMap (clausePair port)

private theorem holds_partCNF {V : Type} (port : Fin m → V) (parity : ℕ) (X : V → Bool) :
    Holds X (partCNF port parity) ↔ part parity (X ∘ port) = true := by
  simp only [part, decide_eq_true_eq]
  constructor
  · intro all i keep
    apply (holds_clausePair port i X).mp
    intro C member
    exact all C (List.mem_flatMap.mpr ⟨i, by simp [keep], member⟩)
  · intro all C member
    obtain ⟨i, included, inside⟩ := List.mem_flatMap.mp member
    have keep : i.val % 2 = parity := by simpa using included
    exact (holds_clausePair port i X).mpr (all i keep) C inside

def edgeCNF (m : ℕ) (i : Fin 2) : CNF (Fin m ⊕ Fin m) :=
  if i.val = 0 then partCNF Sum.inr 0 else partCNF Sum.inl 1

theorem edge_true_iff (i : Fin 2) (X Y : LayeredWord m) :
    (graph m).edge i X Y = true ↔ Holds (Sum.elim X Y) (edgeCNF m i) := by
  by_cases first : i.val = 0
  · simpa only [graph, edgeCNF, ite_eq_left first, Function.comp_def, Sum.elim_inr] using
      (holds_partCNF (Sum.inr : Fin m → Fin m ⊕ Fin m) 0 (Sum.elim X Y)).symm
  · simpa only [graph, edgeCNF, ite_eq_right first, Function.comp_def, Sum.elim_inl] using
      (holds_partCNF (Sum.inl : Fin m → Fin m ⊕ Fin m) 1 (Sum.elim X Y)).symm

private theorem partCNF_width {V : Type} (port : Fin m → V) (parity : ℕ) :
    ∀ C ∈ partCNF port parity, C.length = 2 := by
  intro C present
  obtain ⟨i, _, inside⟩ := List.mem_flatMap.mp present
  by_cases wraps : i.val+1=m <;> simp [clausePair, wraps] at inside
  all_goals rcases inside with rfl | rfl <;> rfl

private theorem partCNF_count {V : Type} (port : Fin m → V) (parity : ℕ) :
    (partCNF port parity).length ≤ 2*m := by
  let kept := (List.finRange m).filter fun i => decide (i.val % 2 = parity)
  have two (i : Fin m) : (clausePair port i).length = 2 := by
    by_cases wraps : i.val+1=m <;> simp [clausePair, wraps]
  have cap : kept.length ≤ m := by
    simpa [kept] using List.length_filter_le (fun i : Fin m => decide (i.val % 2 = parity))
      (List.finRange m)
  have count : (partCNF port parity).length = kept.length * 2 := by
    change (kept.flatMap (clausePair port)).length = _
    simp [List.length_flatMap, two]
  omega

theorem edgeCNF_width (i : Fin 2) : ∀ C ∈ edgeCNF m i, C.length = 2 := by
  by_cases first : i.val = 0
  · simpa only [edgeCNF, ite_eq_left first] using partCNF_width (Sum.inr : Fin m → Fin m ⊕ Fin m) 0
  · simpa only [edgeCNF, ite_eq_right first] using partCNF_width (Sum.inl : Fin m → Fin m ⊕ Fin m) 1

theorem edgeCNF_count (i : Fin 2) : (edgeCNF m i).length ≤ 2*m := by
  by_cases first : i.val = 0
  · simpa only [edgeCNF, ite_eq_left first] using partCNF_count (Sum.inr : Fin m → Fin m ⊕ Fin m) 0
  · simpa only [edgeCNF, ite_eq_right first] using partCNF_count (Sum.inl : Fin m → Fin m ⊕ Fin m) 1

end PEqualNP.ResolutionCover.SliceComparator.AlternatingCycleCut
