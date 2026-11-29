namespace PnpResearch.L54243

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open CircuitFrontier L54243SmallDP

def adjacency (r : Fin 4) (c : Fin 6) : Bool :=
  (294523 : Nat).testBit (6 * r.val + c.val)

def witness : Circuit :=
  { gates := [⟨.or, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [10, 12]⟩,
              ⟨.or, [0, 2]⟩, ⟨.and, [14, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 13]⟩,
              ⟨.or, [17, 15]⟩, ⟨.or, [18, 16]⟩]
    output := 19 }

theorem upper : RepSizeAtMost adjacency 10 := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [witness, Monotone2]

def essential : Finset Nat := {0, 1, 2, 4, 5, 6, 7, 8, 9}

private theorem essential_needed : ∀ i ∈ essential, Bipartite.Needed adjacency i := by
  have test : ∀ i : Fin 10, i.val ∈ essential → Bipartite.Needed adjacency i.val := by
    decide +kernel
  intro i hi
  have small : i < 10 := by
    simp [essential] at hi
    omega
  exact test ⟨i, small⟩ hi

private def originalWire (i : Fin 6) : Wire :=
  Sum.inl (![0, 1, 2, 5, 6, 7] i)

private def wireWord : Wire → Word
  | .inl i => ([7, 56, 448, 0, 0, 73, 146, 292, 0, 0] : List Word).getD i 0
  | .inr b => if b then 511 else 0

private def project (track : Wire → Bool) (f : Expr) : Finset (Fin 6) :=
  Finset.univ.filter fun i => originalWire i ∈ f.vars ∧ track (originalWire i) = true

private theorem project_split {track : Wire → Bool} {g h : Expr}
    (separate : Disjoint (g.vars.filter track) (h.vars.filter track)) :
    Disjoint (project track g) (project track h) := by
  apply Finset.disjoint_left.mpr
  intro i memG memH
  have left := (Finset.mem_filter.mp memG).2
  have right := (Finset.mem_filter.mp memH).2
  exact Finset.disjoint_left.mp separate
    (Finset.mem_filter.mpr left) (Finset.mem_filter.mpr right)

private theorem project_conj (track : Wire → Bool) (g h : Expr) :
    project track (.conj g h) = project track g ∪ project track h := by
  ext i
  simp [project, Formula.vars, or_and_right]

private theorem project_disj (track : Wire → Bool) (g h : Expr) :
    project track (.disj g h) = project track g ∪ project track h := by
  ext i
  simp [project, Formula.vars, or_and_right]

private def evalWord (value : Wire → Word) : Expr → Word
  | .var w => value w
  | .conj g h => evalWord value g &&& evalWord value h
  | .disj g h => evalWord value g ||| evalWord value h

private theorem evalWord_bit (value : Wire → Word) (f : Expr) (i : Nat) :
    (evalWord value f).getLsbD i = f.evalWith (fun w => (value w).getLsbD i) := by
  induction f <;> simp_all [evalWord, Formula.evalWith]

private theorem evalWord_substitute (outer shared : Expr) (marker : Wire) (value : Wire → Word) :
    evalWord value (Formula.substitute marker shared outer) =
      evalWord (fun w => if w = marker then evalWord value shared else value w) outer := by
  induction outer with
  | var w => by_cases h : w = marker <;> simp [Formula.substitute, evalWord, h]
  | conj g h hg hh | disj g h hg hh => simp [Formula.substitute, evalWord, hg, hh]

private theorem evalWord_mem (track : Wire → Bool) (value : Wire → Word) (t : Word)
    (leaf : ∀ w, value w ∈ table (project track (.var w)) t) (f : Expr) (linear : f.LinearOn track) :
    evalWord value f ∈ table (project track f) t := by
  induction f with
  | var w => exact leaf w
  | conj g h hg hh =>
    obtain ⟨separate, linearG, linearH⟩ := linear
    rw [evalWord, project_conj]
    exact and_mem (project_split separate) (hg linearG) (hh linearH)
  | disj g h hg hh =>
    obtain ⟨separate, linearG, linearH⟩ := linear
    rw [evalWord, project_disj]
    exact or_mem (project_split separate) (hg linearG) (hh linearH)

private theorem wireWord_case (w : Wire) :
    wireWord w = 0 ∨ wireWord w = 511 ∨
      ∃ i : Fin 6, w = originalWire i ∧ wireWord w = rawWord i := by
  cases w with
  | inr b => cases b <;> simp [wireWord]
  | inl n =>
    by_cases hn : n < 10
    · have test : ∀ n : Fin 10, wireWord (Sum.inl n.val) = 0 ∨
          wireWord (Sum.inl n.val) = 511 ∨
          ∃ i : Fin 6, Sum.inl n.val = originalWire i ∧
            wireWord (Sum.inl n.val) = rawWord i := by
        decide +kernel
      exact test ⟨n, hn⟩
    · left
      simp [wireWord, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show 10 ≤ n by omega)]

private theorem fixed_leaf (track : Wire → Bool) (allRaw : ∀ i, track (originalWire i) = true)
    (t : Word) (w : Wire) :
    wireWord w ∈ table (project track (.var w)) t := by
  rcases wireWord_case w with zero | one | ⟨i, eq, value⟩
  · rw [zero]
    exact zero_mem _ _
  · rw [one]
    exact one_mem _ _
  · rw [value]
    apply raw_mem
    simp [project, Formula.vars, eq, allRaw]

private def testRow (i : Fin 9) : Fin 4 := ⟨i.val / 3, by omega⟩
private def testCol (i : Fin 9) : Fin 6 := ⟨i.val % 3 + 1, by omega⟩

private theorem wireWord_test (w : Wire) (i : Fin 9) :
    (wireWord w).getLsbD i.val = values (oneEach (testRow i) (testCol i)) w := by
  cases w with
  | inr b =>
    have test : ∀ (b : Bool) (i : Fin 9),
        (wireWord (Sum.inr b)).getLsbD i.val = values (oneEach (testRow i) (testCol i)) (Sum.inr b) := by
      decide +kernel
    exact test b i
  | inl n =>
    by_cases small : n < 10
    · have test : ∀ (n : Fin 10) (i : Fin 9),
          (wireWord (Sum.inl n.val)).getLsbD i.val =
            values (oneEach (testRow i) (testCol i)) (Sum.inl n.val) := by
        decide +kernel
      exact test ⟨n, small⟩ i
    · have unwritten : 10 ≤ n := by omega
      have rowLength : (oneEach (testRow i) (testCol i)).length = 10 := by simp [oneEach]
      simp [wireWord, values, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none unwritten, List.getElem?_eq_none (rowLength ▸ unwritten)]

private theorem signature (f : Expr) (heval : ∀ r c,
    f.evalWith (values (oneEach r c)) = adjacency r c) :
    evalWord wireWord f = 229 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  let j : Fin 9 := ⟨i, h⟩
  have target : ∀ j : Fin 9, adjacency (testRow j) (testCol j) = (229 : Word).getLsbD j.val := by
    decide +kernel
  rw [evalWord_bit]
  change f.evalWith (fun w => (wireWord w).getLsbD j.val) = (229 : Word).getLsbD j.val
  simp only [wireWord_test]
  exact (heval _ _).trans (target j)

private theorem fixed_comparison (track : Wire → Bool)
    (allRaw : ∀ i, track (originalWire i) = true) (f : Expr) (p q : Fin 9)
    (less : ∀ i ∈ project track f,
      (L54243Prefilter.rawWord i).getLsbD p.val ≤ (L54243Prefilter.rawWord i).getLsbD q.val)
    (w : Wire) (hw : w ∈ f.vars) :
    (wireWord w).getLsbD p.val ≤ (wireWord w).getLsbD q.val := by
  rcases wireWord_case w with zero | one | ⟨i, eq, value⟩
  · have test : ∀ i : Fin 9, (0 : Word).getLsbD i.val = false := by decide +kernel
    rw [zero, test p, test q]
  · have test : ∀ i : Fin 9, (511 : Word).getLsbD i.val = true := by decide +kernel
    rw [one, test p, test q]
  · rw [value]
    apply less i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ hw, allRaw i⟩

private theorem excluded_shape (f : Expr) (shape : NearFormula 10 f)
    (value : evalWord wireWord f = 229) : False := by
  rcases shape with linear | ⟨marker, outer, shared, large, _, linOuter, linShared, disj, eq⟩
  · have nativeRaw : ∀ i, (originalWire i).isLeft = true := by intro i; rfl
    have mem := evalWord_mem Sum.isLeft wireWord 0 (fixed_leaf _ nativeRaw 0) f linear
    rw [value] at mem
    have toAll : project Sum.isLeft f ⊆ Finset.univ := Finset.subset_univ _
    exact plain_excluded (table_mono toAll mem)
  · let T := project Sum.isLeft shared
    let U := project (realExcept marker) outer
    let t := evalWord wireWord shared
    have nativeRaw : ∀ i, (originalWire i).isLeft = true := by intro i; rfl
    have noMarker (i : Fin 6) : originalWire i ≠ Sum.inl marker := by
      have small : ∀ i : Fin 6, (![0, 1, 2, 5, 6, 7] i : Nat) < 10 := by decide +kernel
      intro eq
      have equal := Sum.inl.inj eq
      have := small i
      omega
    have rawOutside : ∀ i, realExcept marker (originalWire i) = true := by
      intro i
      simp [realExcept, Formula.except, nativeRaw, noMarker i]
    have sharedMem : t ∈ table T 0 :=
      evalWord_mem _ _ _ (fixed_leaf _ nativeRaw 0) shared linShared
    have outerLeaf (w : Wire) :
        (if w = Sum.inl marker then t else wireWord w) ∈
          table (project (realExcept marker) (.var w)) t := by
      by_cases matchMarker : w = Sum.inl marker
      · simpa only [if_pos matchMarker] using shared_mem (project (realExcept marker) (.var w)) t
      · simpa only [if_neg matchMarker] using fixed_leaf _ rawOutside t w
    have outerMem : evalWord (fun w => if w = Sum.inl marker then t else wireWord w) outer ∈
        table U t := evalWord_mem _ _ _ outerLeaf outer linOuter
    have subset : U ⊆ Finset.univ \ T := by
      intro i iU
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro iT
      have inOuter := (Finset.mem_filter.mp iU).2.1
      have inShared := (Finset.mem_filter.mp iT).2
      exact Finset.disjoint_left.mp disj
        (Finset.mem_erase.mpr ⟨noMarker i, Finset.mem_filter.mpr ⟨inOuter, nativeRaw i⟩⟩)
        (Finset.mem_filter.mpr inShared)
    rw [eq, evalWord_substitute] at value
    change evalWord (fun w => if w = Sum.inl marker then t else wireWord w) outer = 229 at value
    have orderedShared : L54243Prefilter.OrderedOn T 0 t := by
      intro p q hRaw _
      change (evalWord wireWord shared).getLsbD p.val ≤ (evalWord wireWord shared).getLsbD q.val
      rw [evalWord_bit, evalWord_bit]
      exact Formula.evalWith_mono _ (fixed_comparison _ nativeRaw _ _ _ hRaw)
    have orderedOuter : L54243Prefilter.OrderedOn (Finset.univ \ T) t 229 := by
      intro p q hRaw ht
      rw [← value, evalWord_bit, evalWord_bit]
      apply Formula.evalWith_mono
      intro w hw
      by_cases atMarker : w = Sum.inl marker
      · simpa only [if_pos atMarker] using ht
      · simp only [if_neg atMarker]
        exact fixed_comparison _ rawOutside _ _ _ (fun i hi => hRaw i (subset hi)) w hw
    obtain ⟨p, hp, sets, words⟩ := L54243Prefilter.classify T t orderedShared orderedOuter
    have sameCases : L54243Prefilter.cases = checkedPairs ++ [(63, 229)] := by decide +kernel
    rw [sameCases, List.mem_append] at hp
    rcases hp with checked | full
    · have member : (229 : Word) ∈ table (Finset.univ \ T) t :=
        value ▸ table_mono subset outerMem
      rw [sets, words] at member
      exact excluded_case p checked member
    · obtain rfl : p = (63, 229) := List.mem_singleton.mp full
      have all : L54243Prefilter.maskSupport 63 = Finset.univ := by decide +kernel
      rw [sets, all, words] at sharedMem
      exact plain_excluded sharedMem

theorem lower : ¬ RepSizeAtMost adjacency 9 := by
  rintro ⟨C, mono, cap, rep⟩
  have forces (i : Nat) (hi : i ∈ essential) : ForcesInput C 10 i :=
    Bipartite.forced rep (essential_needed i hi)
  have budget : C.size ≤ essential.card := by convert cap using 1 <;> decide +kernel
  obtain ⟨f, _, eval, shape⟩ := near_forced_inputs C 10 mono essential forces budget
  apply excluded_shape f shape
  refine signature f ?_
  intro r c
  exact (eval (oneEach r c) (by simp [oneEach])).trans (rep r c)

end PnpResearch.L54243
