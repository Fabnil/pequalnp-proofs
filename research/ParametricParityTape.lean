import ResolutionTapeCircuit

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.ProofComplexity (Clause Literal ClauseSat)
open PEqualNP.ProofComplexity.PathInterpolation
open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open scoped Classical

variable {V : Type} [DecidableEq V] {n L w : ℕ} {F : ℕ → Set (Clause V)}

abbrev CutStock (n : ℕ) := Fin n ⊕ Fin (n+1)

def cutStock (X : Fin n → Bool) (k : Fin (n+1)) : CutStock n → Bool :=
  Sum.elim X (fun j => decide (k.val ≤ j.val))

def readTapeAssignment (wires : V → Bool ⊕ Fin n) (X : Fin n → Bool) (v : V) : Bool :=
  (wires v).elim id X

omit [DecidableEq V] in
private theorem suffix_shrinks {i j : ℕ} (order : i ≤ j) :
    occurs (suffixClauses F j) ⊆ occurs (suffixClauses F i) := by
  rintro v ⟨C,⟨k,after,mem⟩,b,literal⟩
  exact ⟨C,⟨k,order.trans after,mem⟩,b,literal⟩

private def prefixLocal (F : ℕ → Set (Clause V)) (k : ℕ) : Set V :=
  occurs (prefixClauses F k) \ occurs (suffixClauses F k)

omit [DecidableEq V] in
private theorem prefixLocal_grows {i j : ℕ} (order : i ≤ j) : prefixLocal F i ⊆ prefixLocal F j := by
  rintro v ⟨⟨C,⟨b,before,mem⟩,sign,lit⟩,absent⟩
  exact ⟨⟨C,⟨b,before.trans_le order,mem⟩,sign,lit⟩,fun found => absent (suffix_shrinks order found)⟩

/-- An antitone cut predicate is one upper-threshold wire or a constant. -/
private theorem exists_cut_read (n : ℕ) (P : ℕ → Prop)
    (down : ∀ ⦃i j⦄, i ≤ j → P j → P i) :
    ∃ bit : Bool ⊕ Fin (n+1), ∀ k : Fin (n+1),
      bit.elim id (fun j => decide (k.val ≤ j.val)) = decide (P k.val) := by
  by_cases failure : ∃ j, ¬ P j
  · let first := Nat.find failure
    have shape (j : ℕ) : P j ↔ j < first := by
      constructor
      · intro hold
        by_contra below
        exact (Nat.find_spec failure) (down (Nat.le_of_not_gt below) hold)
      · intro before
        by_contra missing
        exact (Nat.not_le_of_lt before) (Nat.find_min' failure missing)
    by_cases zero : first = 0
    · exact ⟨.inl false,fun k => by simp [shape,zero]⟩
    · let j : Fin (n+1) := ⟨min n (first-1),by omega⟩
      refine ⟨.inr j,fun k => ?_⟩
      apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,decide_eq_true_eq,shape,j]
      have cap := k.isLt
      omega
  · refine ⟨.inl true,fun k => ?_⟩
    have holds : P k.val := by by_contra bad; exact failure ⟨k.val,bad⟩
    simp [holds]

private def readThreshold {q : ℕ} (b : Bool ⊕ Fin (n+1))
    (U : (CutStock n ⊕ Fin q) → Bool) : Bool :=
  b.elim id (fun j => U (.inl (.inr j)))

private theorem cb_readThreshold {q : ℕ} (b : Bool ⊕ Fin (n+1)) :
    Cb (CutStock n ⊕ Fin q) 1 (readThreshold b) := by
  cases b with
  | inl value => exact Cb.const value
  | inr j => exact (Cb.var (Sum.inl (Sum.inr j) : CutStock n ⊕ Fin q)).mono (by decide : (0 : ℕ) ≤ 1)

@[simp] private theorem readThreshold_at {q : ℕ} (b : Bool ⊕ Fin (n+1))
    (X : Fin n → Bool) (k : Fin (n+1)) (past : Fin q → Bool) :
    readThreshold b (Sum.elim (cutStock X k) past) =
      b.elim id (fun j => decide (k.val ≤ j.val)) := by
  cases b <;> rfl

private def readLiteral {q : ℕ} (wires : V → Bool ⊕ Fin n) (l : Literal V)
    (U : (CutStock n ⊕ Fin q) → Bool) : Bool :=
  decide (readTapeAssignment wires (fun j => U (.inl (.inl j))) l.1 = l.2)

omit [DecidableEq V] in
private theorem cb_readLiteral {q : ℕ} (wires : V → Bool ⊕ Fin n) (l : Literal V) :
    Cb (CutStock n ⊕ Fin q) 2 (readLiteral wires l) := by
  have raw : Cb (CutStock n ⊕ Fin q) 1
      (fun U => readTapeAssignment wires (fun j => U (.inl (.inl j))) l.1) := by
    cases h : wires l.1 with
    | inl value => exact (Cb.const value).congr (fun U => by simp [readTapeAssignment,h])
    | inr j =>
      exact ((Cb.var (Sum.inl (Sum.inl j) : CutStock n ⊕ Fin q)).mono (by decide : (0 : ℕ) ≤ 1)).congr
        (fun U => by simp [readTapeAssignment,h])
  cases sign : l.2
  · exact raw.not.congr (fun U => by simp [readLiteral,sign])
  · exact (raw.mono (by decide : (1 : ℕ) ≤ 2)).congr (fun U => by simp [readLiteral,sign])

omit [DecidableEq V] in
@[simp] private theorem readLiteral_at {q : ℕ} (wires : V → Bool ⊕ Fin n) (l : Literal V)
    (X : Fin n → Bool) (k : Fin (n+1)) (past : Fin q → Bool) :
    readLiteral wires l (Sum.elim (cutStock X k) past) = decide (readTapeAssignment wires X l.1 = l.2) :=
  rfl

private theorem tape_axiom_or_resolve (D : Tape F L) (g : Fin L) : D.trace.rule g = .axiomA ∨
    ∃ (v : V) (a b : Fin g.val), D.trace.rule g = .resolve v a b := by
  have valid := D.trace.valid g
  cases step : D.trace.rule g with
  | axiomA => exact Or.inl rfl
  | axiomT => rw [step] at valid; exact False.elim valid
  | axiomB => rw [step] at valid; exact False.elim valid
  | resolve v a b => exact Or.inr ⟨v,a,b,rfl⟩

private theorem labelAt_axiom_iff (D : Tape F L) {g : Fin L} (step : D.trace.rule g = .axiomA)
    (k : ℕ) (x : V → Bool) : D.labelAt k x g ↔ k ≤ D.block g ∨
      ∃ l ∈ D.trace.clause g, l.1 ∈ occurs (suffixClauses F k) ∧ x l.1 = l.2 := by
  rw [D.labelAt_eq_def,Tape.gateAt,step]
  by_cases earlier : D.block g < k
  · rw [ite_eq_left earlier]
    change ClauseSat x ((D.trace.clause g).filter (fun l => l.1 ∉ prefixLocal F k)) ↔ _
    have shared (l : Literal V) (mem : l ∈ D.trace.clause g) :
        l.1 ∉ prefixLocal F k ↔ l.1 ∈ occurs (suffixClauses F k) := by
      have left : l.1 ∈ occurs (prefixClauses F k) :=
        ⟨D.trace.clause g,⟨D.block g,earlier,D.axiomBlock g step⟩,l.2,mem⟩
      change ¬ (l.1 ∈ occurs (prefixClauses F k) ∧ l.1 ∉ occurs (suffixClauses F k)) ↔ _
      simp [left]
    constructor
    · rintro ⟨l,mem,value⟩
      obtain ⟨original,kept⟩ := Finset.mem_filter.mp mem
      exact Or.inr ⟨l,original,(shared l original).mp kept,value⟩
    · rintro (contradiction | ⟨l,mem,present,value⟩)
      · exact False.elim ((Nat.not_le_of_lt earlier) contradiction)
      · exact ⟨l,Finset.mem_filter.mpr ⟨mem,(shared l mem).mpr present⟩,value⟩
  · simp [earlier,Nat.le_of_not_gt earlier]

private theorem labelAt_resolve_iff (D : Tape F L) {g : Fin L} {v : V} {a b : Fin g.val}
    (step : D.trace.rule g = .resolve v a b) (k : ℕ) (x : V → Bool) : D.labelAt k x g ↔
      if v ∈ prefixLocal F k then
        D.labelAt k x (parent g a) ∨ D.labelAt k x (parent g b)
      else D.labelAt k x (parent g a) ∧ D.labelAt k x (parent g b) := by
  rw [D.labelAt_eq_def,Tape.gateAt,step]
  change (if decide (v ∈ prefixLocal F k) then _ else _) ↔ _
  by_cases isLocal : v ∈ prefixLocal F k <;> simp [isLocal]

private theorem cb_at_cut_axiom (D : Tape F L) (wires : V → Bool ⊕ Fin n)
    {g : Fin L} (step : D.trace.rule g = .axiomA) (narrow : (D.trace.clause g).card ≤ w) :
    ∃ G : ((CutStock n ⊕ Fin g.val) → Bool) → Bool, Cb (CutStock n ⊕ Fin g.val) (5*w+7) G ∧
      ∀ X k (past : Fin g.val → Bool),
        G (Sum.elim (cutStock X k) past) = decide (D.labelAt k.val (readTapeAssignment wires X) g) := by
  let C := D.trace.clause g
  have selector (l : ↥C) := exists_cut_read n (fun k => l.val.1 ∈ occurs (suffixClauses F k))
    (fun _ _ order later => suffix_shrinks (F:=F) order later)
  choose read suffix using selector
  let test (l : ↥C) (U : (CutStock n ⊕ Fin g.val) → Bool) : Bool :=
    readThreshold (read l) U && readLiteral wires l.val U
  have tests (l : ↥C) : Cb (CutStock n ⊕ Fin g.val) 4 (test l) :=
    (cb_readThreshold (read l)).and (cb_readLiteral wires l.val)
  have disjoin := Cb.bigOr tests
  rw [Fintype.card_coe] at disjoin
  let b : Fin (n+1) := ⟨min n (D.block g),by omega⟩
  let G (U : (CutStock n ⊕ Fin g.val) → Bool) :=
    readThreshold (.inr b) U || decide (∃ l : ↥C, test l U = true)
  have built := (cb_readThreshold (q:=g.val) (.inr b)).or disjoin
  refine ⟨G,built.mono (by change C.card ≤ w at narrow; omega),fun X k past => ?_⟩
  apply Bool.eq_iff_iff.mpr
  have blockTest : k.val ≤ b.val ↔ k.val ≤ D.block g := by
    have cap := k.isLt
    dsimp [b]
    omega
  simp only [G,Bool.or_eq_true,readThreshold_at,Sum.elim_inr,decide_eq_true_eq,
    blockTest,labelAt_axiom_iff D step]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨l,used⟩
    simp only [test,Bool.and_eq_true,readThreshold_at,suffix l,readLiteral_at,decide_eq_true_eq] at used
    exact ⟨l.val,l.property,used⟩
  · rintro ⟨l,mem,used⟩
    refine ⟨⟨l,mem⟩,?_⟩
    simpa only [test,Bool.and_eq_true,readThreshold_at,suffix ⟨l,mem⟩,readLiteral_at,decide_eq_true_eq] using used

private theorem cb_at_cut_pivot (D : Tape F L) (wires : V → Bool ⊕ Fin n)
    {g : Fin L} {v : V} {a b : Fin g.val} (step : D.trace.rule g = .resolve v a b) :
    ∃ G : ((CutStock n ⊕ Fin g.val) → Bool) → Bool, Cb (CutStock n ⊕ Fin g.val) (5*w+7) G ∧
      ∀ X k, G (Sum.elim (cutStock X k) (fun j =>
        decide (D.labelAt k.val (readTapeAssignment wires X) (parent g j)))) =
          decide (D.labelAt k.val (readTapeAssignment wires X) g) := by
  obtain ⟨read,correct⟩ := exists_cut_read n (fun k => v ∉ prefixLocal F k)
    (fun _ _ order missing before => missing (prefixLocal_grows order before))
  let G (U : (CutStock n ⊕ Fin g.val) → Bool) : Bool :=
    if readThreshold read U then U (.inr a) && U (.inr b) else U (.inr a) || U (.inr b)
  let readA := Cb.var (Sum.inr a : CutStock n ⊕ Fin g.val)
  let readB := Cb.var (Sum.inr b : CutStock n ⊕ Fin g.val)
  refine ⟨G,((cb_readThreshold read).mux (readA.and readB) (readA.or readB)).mono (by omega),?_⟩
  intro X k
  apply Bool.eq_iff_iff.mpr
  simp only [G,readThreshold_at]
  rw [correct k]
  by_cases isLocal : v ∈ prefixLocal F k.val <;>
    simp [isLocal,labelAt_resolve_iff D step,Bool.or_eq_true,Bool.and_eq_true]

private noncomputable def evalParametric {ι : Type} (G : (i : Fin L) → ((ι ⊕ Fin i.val) → Bool) → Bool)
    (U : ι → Bool) (i : Fin L) : Bool :=
  G i (Sum.elim U (fun j => evalParametric G U (parent i j)))
termination_by i.val
decreasing_by exact j.isLt

/-- Compile one proof tape whose additional inputs specify the cut. Its
resolution gates are shared across all values of the cut. -/
theorem cmp_parametricResolutionTape (D : Tape F L) (wires : V → Bool ⊕ Fin n)
    (width : ∀ k C, C ∈ F k → C.card ≤ w) :
    ∃ run : (CutStock n → Bool) → Fin L → Bool,
      Cmp (CutStock n) (Fin L) (L*(5*w+7)) run ∧
      ∀ X k g, run (cutStock X k) g = decide (D.labelAt k.val (readTapeAssignment wires X) g) := by
  have localCircuit (g : Fin L) :
      ∃ G : ((CutStock n ⊕ Fin g.val) → Bool) → Bool, Cb (CutStock n ⊕ Fin g.val) (5*w+7) G ∧
        ∀ X k, G (Sum.elim (cutStock X k) (fun j =>
          decide (D.labelAt k.val (readTapeAssignment wires X) (parent g j)))) =
            decide (D.labelAt k.val (readTapeAssignment wires X) g) := by
    rcases tape_axiom_or_resolve D g with axiomStep | ⟨v,a,b,resolve⟩
    · obtain ⟨G,fit,agree⟩ := cb_at_cut_axiom D wires axiomStep (width _ _ (D.axiomBlock g axiomStep))
      exact ⟨G,fit,fun X k => agree X k _⟩
    · exact cb_at_cut_pivot (w:=w) D wires resolve
  choose G compiled sound using localCircuit
  have tape := cmp_gateTape (evalParametric G) G compiled (fun U i => by
    rw [evalParametric.eq_def G U i]
    rfl)
  refine ⟨evalParametric G,tape,fun X k g => ?_⟩
  refine Trace.fin_induction (P:=fun i => evalParametric G (cutStock X k) i =
    decide (D.labelAt k.val (readTapeAssignment wires X) i)) ?_ g
  intro i earlier
  rw [evalParametric]
  have reads : (fun j => evalParametric G (cutStock X k) (parent i j)) =
      (fun j => decide (D.labelAt k.val (readTapeAssignment wires X) (parent i j))) := by
    funext j
    exact earlier (parent i j) j.isLt
  rw [reads]
  exact sound i X k

end PEqualNP.ResolutionCover.SliceComparator
