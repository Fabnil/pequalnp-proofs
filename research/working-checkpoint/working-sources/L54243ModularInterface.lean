import L54243NearOnce
import L54243DPCore
import L54243Prefilter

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
    unfold Bipartite.Needed
    decide +kernel
  intro i hi
  have small : i < 10 := by
    simp [essential] at hi
    omega
  exact test ⟨i, small⟩ hi

private def originalWire (i : Fin 6) : Wire :=
  Sum.inl (([0, 1, 2, 5, 6, 7] : List Nat).getD i.val 0)

private def rawValues : List Word := [7, 56, 448, 0, 0, 73, 146, 292, 0, 0]

private def wireWord : Wire → Word
  | .inl i => rawValues.getD i 0
  | .inr b => if b then 511 else 0

private theorem absent_word {n : Nat} (outside : 10 ≤ n) : wireWord (Sum.inl n) = 0 := by
  have noEntry : rawValues[n]? = none :=
    List.getElem?_eq_none (l := rawValues) (by simpa [rawValues] using outside)
  simp only [wireWord, List.getD_eq_getElem?_getD, noEntry, Option.getD_none]

private inductive CheckedWord (S : Support) (t w : Word) : Prop where
  | intro : w ∈ table S t → CheckedWord S t w

private theorem checked_mono {A B : Support} {t w : Word} (sub : A ⊆ B) (h : CheckedWord A t w) :
    CheckedWord B t w := by
  obtain ⟨raw⟩ := h
  exact .intro (table_mono sub raw)

private theorem checked_and {A B : Support} {t a b : Word} (disjoint : Disjoint A B)
    (ha : CheckedWord A t a) (hb : CheckedWord B t b) : CheckedWord (A ∪ B) t (a &&& b) := by
  obtain ⟨aa⟩ := ha
  obtain ⟨bb⟩ := hb
  exact .intro (and_mem disjoint aa bb)

private theorem checked_or {A B : Support} {t a b : Word} (disjoint : Disjoint A B)
    (ha : CheckedWord A t a) (hb : CheckedWord B t b) : CheckedWord (A ∪ B) t (a ||| b) := by
  obtain ⟨aa⟩ := ha
  obtain ⟨bb⟩ := hb
  exact .intro (or_mem disjoint aa bb)

private def project (track : Wire → Bool) (f : Expr) : Finset (Fin 6) :=
  Finset.univ.filter fun i => originalWire i ∈ f.vars ∧ track (originalWire i) = true

private theorem project_split {track : Wire → Bool} {g h : Expr}
    (separate : Disjoint (Formula.trackedVars track g) (Formula.trackedVars track h)) :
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
    (leaf : ∀ w, CheckedWord (project track (.var w)) t (value w))
    (f : Expr) (linear : f.LinearOn track) :
    CheckedWord (project track f) t (evalWord value f) := by
  induction f with
  | var w => exact leaf w
  | conj g h hg hh =>
    obtain ⟨separate, linearG, linearH⟩ := linear
    rw [evalWord, project_conj]
    exact checked_and (project_split separate) (hg linearG) (hh linearH)
  | disj g h hg hh =>
    obtain ⟨separate, linearG, linearH⟩ := linear
    rw [evalWord, project_disj]
    exact checked_or (project_split separate) (hg linearG) (hh linearH)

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
    · exact Or.inl (absent_word (by omega))

private theorem fixed_leaf (track : Wire → Bool) (allRaw : ∀ i, track (originalWire i) = true)
    (t : Word) (w : Wire) :
    CheckedWord (project track (.var w)) t (wireWord w) := by
  constructor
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
      have absent : (oneEach (testRow i) (testCol i))[n]? = none :=
        List.getElem?_eq_none (l := oneEach (testRow i) (testCol i)) (by rwa [rowLength])
      simp [absent_word unwritten, values, List.getD_eq_getElem?_getD, absent, BitVec.getLsbD]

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
    simp only [zero, test p, test q, le_rfl]
  · have test : ∀ i : Fin 9, (511 : Word).getLsbD i.val = true := by decide +kernel
    simp only [one, test p, test q, le_rfl]
  · rw [value]
    apply less i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ hw, allRaw i⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2200000 in
private theorem excluded_shape
    (checked_plain : ¬ CheckedWord Finset.univ 0 229)
    (checked_case : ∀ p ∈ checkedPairs,
      ¬ CheckedWord (Finset.univ \ maskSupport p.1) (BitVec.ofNat 9 p.2) 229) (f : Expr) (shape : NearFormula 10 f)
    (value : evalWord wireWord f = 229) : False := by
  rcases shape with linear | ⟨marker, outer, shared, large, _, linOuter, linShared, disj, eq⟩
  · have nativeRaw : ∀ i, (originalWire i).isLeft = true := by intro i; rfl
    have mem := evalWord_mem Sum.isLeft wireWord 0 (fixed_leaf _ nativeRaw 0) f linear
    rw [value] at mem
    exact checked_plain (checked_mono (Finset.subset_univ _) mem)
  · let T := project Sum.isLeft shared
    let U := project (realExcept marker) outer
    let t := evalWord wireWord shared
    have nativeRaw : ∀ i, (originalWire i).isLeft = true := by intro i; rfl
    have noMarker (i : Fin 6) : originalWire i ≠ Sum.inl marker := by
      have small : ∀ i : Fin 6, ([0, 1, 2, 5, 6, 7] : List Nat).getD i.val 0 < 10 := by decide +kernel
      intro eq
      have equal := Sum.inl.inj eq
      have := small i
      omega
    have rawOutside : ∀ i, realExcept marker (originalWire i) = true := by
      intro i
      simp [realExcept_eq, nativeRaw, noMarker i]
    have sharedMem : CheckedWord T 0 t :=
      evalWord_mem _ _ _ (fixed_leaf _ nativeRaw 0) shared linShared
    have outerLeaf (w : Wire) :
        CheckedWord (project (realExcept marker) (.var w)) t
          (if w = Sum.inl marker then t else wireWord w) := by
      by_cases matchMarker : w = Sum.inl marker
      · simpa only [ite_eq_left matchMarker] using
          CheckedWord.intro (shared_mem (project (realExcept marker) (.var w)) t)
      · simpa only [ite_eq_right matchMarker] using fixed_leaf _ rawOutside t w
    have outerMem : CheckedWord U t
        (evalWord (fun w => if w = Sum.inl marker then t else wireWord w) outer) := evalWord_mem _ _ _ outerLeaf outer linOuter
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
      exact Formula.evalWith_mono_public _ (fixed_comparison _ nativeRaw _ _ _ hRaw)
    have orderedOuter : L54243Prefilter.OrderedOn (Finset.univ \ T) t 229 := by
      intro p q hRaw ht
      rw [← value, evalWord_bit, evalWord_bit]
      apply Formula.evalWith_mono_public
      intro w hw
      by_cases atMarker : w = Sum.inl marker
      · simpa only [ite_eq_left atMarker] using ht
      · simp only [ite_eq_right atMarker]
        exact fixed_comparison _ rawOutside _ _ _ (fun i hi => hRaw i (subset hi)) w hw
    obtain ⟨p, hp, sets, words⟩ := L54243Prefilter.classify T t orderedShared orderedOuter
    have sameCases : L54243Prefilter.cases = checkedPairs ++ [(63, 229)] := by decide +kernel
    rw [sameCases, List.mem_append] at hp
    rcases hp with checked | full
    · have member : CheckedWord (Finset.univ \ T) t 229 :=
        value ▸ checked_mono subset outerMem
      rw [sets, words] at member
      exact checked_case p checked member
    · obtain rfl : p = (63, 229) := List.mem_singleton.mp full
      have all : L54243Prefilter.maskSupport 63 = Finset.univ := by decide +kernel
      have setUniversal : T = Finset.univ := sets.trans all
      have tTarget : t = (229 : Word) := words
      have fullMember : CheckedWord Finset.univ 0 229 :=
        tTarget ▸ setUniversal ▸ sharedMem
      exact checked_plain fullMember

private theorem lower
    (checked_plain : ¬ CheckedWord Finset.univ 0 229)
    (checked_case : ∀ p ∈ checkedPairs,
      ¬ CheckedWord (Finset.univ \ maskSupport p.1) (BitVec.ofNat 9 p.2) 229) : ¬ RepSizeAtMost adjacency 9 := by
  rintro ⟨C, mono, cap, rep⟩
  have forces (i : Nat) (hi : i ∈ essential) : ForcesInput C 10 i :=
    Bipartite.forced_public rep (essential_needed i hi)
  have card : essential.card = 9 := by decide +kernel
  have budget : C.size ≤ essential.card := by rwa [card]
  obtain ⟨f, _, eval, shape⟩ := near_forced_inputs C 10 mono essential forces budget
  apply excluded_shape checked_plain checked_case f shape
  refine signature f ?_
  intro r c
  exact (eval (oneEach r c) (by simp [oneEach])).trans (rep r c)

private theorem exact_refutation
    (checked_plain : ¬ CheckedWord Finset.univ 0 229)
    (checked_case : ∀ p ∈ checkedPairs,
      ¬ CheckedWord (Finset.univ \ maskSupport p.1) (BitVec.ofNat 9 p.2) 229) :
    ¬ PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin 4) (v : Fin 6) => (294523 : Nat).testBit (6 * u.val + v.val)) 9 :=
  lower checked_plain checked_case

end PnpResearch.L54243
