import PolynomialCliqueTransfer
import PEqualNP.Library.L026
import Mathlib.Data.List.OfFn

namespace PEqualNP.ResolutionCover.RationalSimulation.ThresholdCNF

open scoped BigOperators

abbrev Formula (V : Type) := List (List (V × Bool))

def Holds {V : Type} (a : V → Bool) (F : Formula V) : Prop :=
  F.all (fun c => c.any (fun l => a l.1 == l.2)) = true

theorem holds_iff {V : Type} (a : V → Bool) (F : Formula V) :
    Holds a F ↔ ∀ c ∈ F, ∃ l ∈ c, a l.1 = l.2 := by
  simp only [Holds, List.all_eq_true, List.any_eq_true, beq_iff_eq]

private def mapVars {V W : Type} (f : V → W) (F : Formula V) : Formula W :=
  F.map fun c => c.map fun l => (f l.1, l.2)

private theorem holds_mapVars {V W : Type} (a : W → Bool) (f : V → W) (F : Formula V) :
    Holds a (mapVars f F) ↔ Holds (a ∘ f) F := by
  simp [Holds, mapVars, List.all_map, List.any_map, Function.comp_def]

private def blocks {V : Type} {r : ℕ} (f : Fin r → Formula V) : Formula V :=
  (List.ofFn f).flatten

private theorem holds_blocks {V : Type} {r : ℕ} (a : V → Bool) (f : Fin r → Formula V) :
    Holds a (blocks f) ↔ ∀ i, Holds a (f i) := by
  constructor
  · intro good i
    apply (holds_iff _ _).mpr
    intro c hc
    exact (holds_iff _ _).mp good c
      (List.mem_flatten.mpr ⟨f i, List.mem_ofFn.mpr ⟨i, rfl⟩, hc⟩)
  · intro good
    apply (holds_iff _ _).mpr
    intro c hc
    obtain ⟨F, hF, hcf⟩ := List.mem_flatten.mp hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hF
    exact (holds_iff _ _).mp (good i) c hcf

private theorem holds_append {V : Type} (a : V → Bool) (F G : Formula V) :
    Holds a (F ++ G) ↔ Holds a F ∧ Holds a G := by
  simp [Holds, List.all_append, Bool.and_eq_true]

private def unit {V : Type} (v : V) (b : Bool) : Formula V := [[(v,b)]]

private theorem holds_unit {V : Type} (a : V → Bool) (v : V) (b : Bool) :
    Holds a (unit v b) ↔ a v = b := by
  simp [Holds, unit]

private def andCNF {V : Type} (o v w : V) : Formula V :=
  [[(v,false),(w,false),(o,true)], [(v,true),(o,false)], [(w,true),(o,false)]]

private def orCNF {V : Type} (o v w : V) : Formula V :=
  [[(v,true),(w,true),(o,false)], [(v,false),(o,true)], [(w,false),(o,true)]]

private theorem holds_and {V : Type} (a : V → Bool) (o v w : V) :
    Holds a (andCNF o v w) ↔ a o = (a v && a w) := by
  cases hv : a v <;> cases hw : a w <;> cases ho : a o <;>
    simp [Holds, andCNF, hv, hw, ho]

private theorem holds_or {V : Type} (a : V → Bool) (o v w : V) :
    Holds a (orCNF o v w) ↔ a o = (a v || a w) := by
  cases hv : a v <;> cases hw : a w <;> cases ho : a o <;>
    simp [Holds, orCNF, hv, hw, ho]

private theorem holds_guard {V : Type} (a : V → Bool) (guard out : V) :
    Holds a [[(guard,false),(out,true)]] ↔ a guard = false ∨ a out = true := by
  simp [Holds, Bool.or_eq_true]

abbrev Pulse (n : ℕ) := Fin (n+n)
abbrev Position (n : ℕ) := Fin ((n+n)+1)
abbrev Tags (n : ℕ) := Fin n ⊕ Pulse n

private abbrev Var (n : ℕ) :=
  (Fin n ⊕ (Fin n ⊕ Fin n)) ⊕
    (((Position n × Position n) ⊕ (Pulse n × Pulse n)) ⊕ Pulse n)

private def inputVar {n} (i : Fin n) : Var n := .inl (.inl i)
private def selectVar {n} (i : Fin n) : Var n := .inl (.inr (.inl i))
private def productVar {n} (i : Fin n) : Var n := .inl (.inr (.inr i))
private def countVar {n} (i j : Position n) : Var n := .inr (.inl (.inl (i,j)))
private def stepVar {n} (i j : Pulse n) : Var n := .inr (.inl (.inr (i,j)))
private def guardVar {n} (j : Pulse n) : Var n := .inr (.inr j)

private def pulseVar {n} : Pulse n → Var n := Fin.addCases selectVar productVar

def score {n} (x y : Fin n → Bool) : ℕ :=
  (∑ i, (y i).toNat) + ∑ i, (y i && x i).toNat

private def prefixCount {m : ℕ} (b : Fin m → Bool) (a : Fin (m+1)) : ℕ :=
  ∑ i : Fin a.val, (b ⟨i.val, i.isLt.trans_le (Nat.le_of_lt_succ a.isLt)⟩).toNat

@[simp] private theorem prefix_zero {m} (b : Fin m → Bool) : prefixCount b 0 = 0 := by
  simp [prefixCount]

private theorem prefix_succ {m} (b : Fin m → Bool) (i : Fin m) :
    prefixCount b i.succ = prefixCount b i.castSucc + (b i).toNat := by
  exact Fin.sum_univ_castSucc
    (fun j : Fin (i.val+1) => (b (Fin.castLE (Nat.succ_le_of_lt i.isLt) j)).toNat)

private theorem prefix_last {m} (b : Fin m → Bool) :
    prefixCount b (Fin.last m) = ∑ i, (b i).toNat := rfl

private theorem decision_step (p j : ℕ) (b : Bool) :
    (decide (j+1 ≤ p) || (b && decide (j ≤ p))) = decide (j+1 ≤ p+b.toNat) := by
  cases b with
  | false => simp [Bool.toNat]
  | true =>
    change (decide (j+1 ≤ p) || (true && decide (j ≤ p))) = decide (j+1 ≤ p+1)
    rw [Bool.eq_iff_iff]
    simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    omega

private def fixed {n} (F : Formula (Fin n)) : Formula (Var n) :=
  mapVars selectVar F ++
  blocks (fun i : Fin n => andCNF (productVar i) (selectVar i) (inputVar i)) ++
  blocks (fun i : Position n => unit (countVar i 0) true) ++
  blocks (fun j : Pulse n => unit (countVar 0 j.succ) false) ++
  blocks (fun i : Pulse n => blocks fun j : Pulse n =>
    andCNF (stepVar i j) (pulseVar i) (countVar i.castSucc j.castSucc) ++
    orCNF (countVar i.succ j.succ) (countVar i.castSucc j.succ) (stepVar i j)) ++
  blocks (fun j : Pulse n => [[(guardVar j,false),(countVar (Fin.last (n+n)) j.succ,true)]])

private theorem fixed_iff {n} (a : Var n → Bool) (F : Formula (Fin n)) :
    Holds a (fixed F) ↔
      Holds (a ∘ selectVar) F ∧
      (∀ i, a (productVar i) = (a (selectVar i) && a (inputVar i))) ∧
      (∀ i, a (countVar i 0) = true) ∧
      (∀ j : Pulse n, a (countVar 0 j.succ) = false) ∧
      (∀ i j : Pulse n,
        a (stepVar i j) = (a (pulseVar i) && a (countVar i.castSucc j.castSucc)) ∧
        a (countVar i.succ j.succ) = (a (countVar i.castSucc j.succ) || a (stepVar i j))) ∧
      (∀ j : Pulse n, a (guardVar j) = false ∨ a (countVar (Fin.last (n+n)) j.succ) = true) := by
  simp only [fixed, holds_append, holds_mapVars, holds_blocks, holds_unit,
    holds_and, holds_or, holds_guard, and_assoc]

private theorem count_correct {n} {a : Var n → Bool}
    (zeroCol : ∀ i, a (countVar i 0) = true)
    (zeroRow : ∀ j : Pulse n, a (countVar 0 j.succ) = false)
    (step : ∀ i j : Pulse n,
      a (stepVar i j) = (a (pulseVar i) && a (countVar i.castSucc j.castSucc)) ∧
      a (countVar i.succ j.succ) = (a (countVar i.castSucc j.succ) || a (stepVar i j)))
    (i j : Position n) :
    a (countVar i j) = decide (j.val ≤ prefixCount (a ∘ pulseVar) i) := by
  refine Fin.induction (motive := fun i =>
    ∀ j : Position n, a (countVar i j) = decide (j.val ≤ prefixCount (a ∘ pulseVar) i))
    ?_ ?_ i j
  · intro j
    refine Fin.cases ?_ ?_ j
    · simpa using zeroCol 0
    · intro j
      simpa using zeroRow j
  · intro i before j
    refine Fin.cases ?_ ?_ j
    · simpa using zeroCol i.succ
    · intro j
      rw [(step i j).2, (step i j).1, before j.succ, before j.castSucc, prefix_succ]
      exact decision_step _ _ _

private theorem full_count {n} {a : Var n → Bool} {x : Fin n → Bool}
    (pinned : ∀ i, a (inputVar i) = x i)
    (product : ∀ i, a (productVar i) = (a (selectVar i) && a (inputVar i))) :
    prefixCount (a ∘ pulseVar) (Fin.last (n+n)) = score x (a ∘ selectVar) := by
  rw [prefix_last, Fin.sum_univ_add]
  simp only [pulseVar, Function.comp_apply, Fin.addCases_left, Fin.addCases_right, pinned, product, score]

private def pulses {n} (x y : Fin n → Bool) : Pulse n → Bool :=
  Fin.addCases y (fun i => y i && x i)

private theorem pulses_full {n} (x y : Fin n → Bool) :
    prefixCount (pulses x y) (Fin.last (n+n)) = score x y := by
  rw [prefix_last, Fin.sum_univ_add]
  simp only [pulses, Fin.addCases_left, Fin.addCases_right, score]

private def witness {n} (x y : Fin n → Bool) (k : Pulse n) : Var n → Bool
  | .inl (.inl i) => x i
  | .inl (.inr (.inl i)) => y i
  | .inl (.inr (.inr i)) => y i && x i
  | .inr (.inl (.inl (i,j))) => decide (j.val ≤ prefixCount (pulses x y) i)
  | .inr (.inl (.inr (i,j))) => pulses x y i && decide (j.val ≤ prefixCount (pulses x y) i.castSucc)
  | .inr (.inr j) => decide (j = k)

private theorem witness_pulse {n} (x y : Fin n → Bool) (k : Pulse n) (i : Pulse n) :
    witness x y k (pulseVar i) = pulses x y i := by
  refine Fin.addCases (motive := fun i => witness x y k (pulseVar i) = pulses x y i) ?_ ?_ i
  · intro i
    simp only [pulseVar, pulses, Fin.addCases_left, selectVar, witness]
  · intro i
    simp only [pulseVar, pulses, Fin.addCases_right, productVar, witness]

private theorem witness_holds {n} {F : Formula (Fin n)} {x y : Fin n → Bool} {k : Pulse n}
    (allowed : Holds y F) (threshold : k.val+1 ≤ score x y) :
    Holds (witness x y k) (fixed F) := by
  apply (fixed_iff _ _).mpr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact allowed
  · intro i
    rfl
  · intro i
    simp [witness, countVar]
  · intro j
    simp [witness, countVar]
  · intro i j
    constructor
    · rw [witness_pulse]
      rfl
    · change decide (j.val+1 ≤ prefixCount (pulses x y) i.succ) = _
      rw [prefix_succ]
      exact (decision_step _ _ _).symm
  · intro j
    by_cases equal : j = k
    · subst j
      right
      change decide (k.val+1 ≤ prefixCount (pulses x y) (Fin.last (n+n))) = true
      rw [pulses_full]
      exact decide_eq_true threshold
    · left
      exact decide_eq_false equal

private def pins {n} (x : Fin n → Bool) (k : Pulse n) : Formula (Var n) :=
  blocks (fun i : Fin n => unit (inputVar i) (x i)) ++
  blocks (fun j : Pulse n => unit (guardVar j) (decide (j = k)))

private theorem holds_pins {n} (a : Var n → Bool) (x : Fin n → Bool) (k : Pulse n) :
    Holds a (pins x k) ↔
      (∀ i, a (inputVar i) = x i) ∧ (∀ j, a (guardVar j) = decide (j = k)) := by
  simp only [pins, holds_append, holds_blocks, holds_unit]

private theorem typed_sat_iff {n} (F : Formula (Fin n)) (x : Fin n → Bool) (k : Pulse n) :
    (∃ a : Var n → Bool, Holds a (fixed F ++ pins x k)) ↔
      ∃ y : Fin n → Bool, Holds y F ∧ k.val+1 ≤ score x y := by
  constructor
  · rintro ⟨a, good⟩
    obtain ⟨base, product, zeroCol, zeroRow, step, guards⟩ :=
      (fixed_iff a F).mp ((holds_append _ _ _).mp good).1
    obtain ⟨input, active⟩ := (holds_pins a x k).mp ((holds_append _ _ _).mp good).2
    refine ⟨a ∘ selectVar, base, ?_⟩
    have yes : a (guardVar k) = true := (active k).trans (decide_eq_true rfl)
    have reaches : a (countVar (Fin.last (n+n)) k.succ) = true :=
      (guards k).resolve_left (by simp [yes])
    rw [count_correct zeroCol zeroRow step, full_count input product] at reaches
    exact of_decide_eq_true reaches
  · rintro ⟨y, valid, threshold⟩
    refine ⟨witness x y k, (holds_append _ _ _).mpr ⟨witness_holds valid threshold, ?_⟩⟩
    exact (holds_pins _ _ _).mpr ⟨fun _ => rfl, fun _ => rfl⟩

def WidthThree {V : Type} (F : Formula V) : Prop := ∀ c ∈ F, c.length ≤ 3

private theorem width_append {V : Type} {F G : Formula V}
    (hF : WidthThree F) (hG : WidthThree G) : WidthThree (F ++ G) := by
  intro c hc
  rcases List.mem_append.mp hc with inside | inside
  · exact hF c inside
  · exact hG c inside

private theorem width_blocks {V : Type} {r : ℕ} {f : Fin r → Formula V}
    (h : ∀ i, WidthThree (f i)) : WidthThree (blocks f) := by
  intro c hc
  obtain ⟨part, hpart, hmem⟩ := List.mem_flatten.mp hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hpart
  exact h i c hmem

private theorem width_mapVars {V W : Type} (f : V → W) {F : Formula V}
    (h : WidthThree F) : WidthThree (mapVars f F) := by
  intro c hc
  obtain ⟨plain, member, rfl⟩ := List.mem_map.mp hc
  simpa using h plain member

private theorem width_fixed {n} {F : Formula (Fin n)} (h : WidthThree F) :
    WidthThree (fixed F) := by
  unfold fixed
  refine width_append (width_append (width_append (width_append (width_append
    (width_mapVars _ h) ?_) ?_) ?_) ?_) ?_
  · apply width_blocks
    intro i c hc
    simp only [andCNF, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp
  · apply width_blocks
    intro i
    simp [WidthThree, unit]
  · apply width_blocks
    intro j
    simp [WidthThree, unit]
  · apply width_blocks
    intro i
    apply width_blocks
    intro j
    apply width_append
    · intro c hc
      simp only [andCNF, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp
    · intro c hc
      simp only [orCNF, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp
  · apply width_blocks
    intro j
    simp [WidthThree]

private theorem width_pins {n} (x : Fin n → Bool) (k : Pulse n) :
    WidthThree (pins x k) := by
  unfold pins
  apply width_append <;> apply width_blocks <;> intro i <;> simp [WidthThree, unit]

private noncomputable def address {n} (v : Var n) : ℕ :=
  (Fintype.equivFin (Var n) v).val

private theorem nat_sat_iff {n} (F : Formula (Var n)) :
    Search.Satisfiable (mapVars address F) ↔ ∃ a : Var n → Bool, Holds a F := by
  classical
  change (∃ a : ℕ → Bool, Holds a (mapVars address F)) ↔ _
  constructor
  · rintro ⟨a, h⟩
    exact ⟨a ∘ address, (holds_mapVars _ _ _).mp h⟩
  · rintro ⟨a, h⟩
    let e := Fintype.equivFin (Var n)
    let extended (i : ℕ) :=
      if h : i < Fintype.card (Var n) then a (e.symm ⟨i,h⟩) else false
    have agrees : extended ∘ address = a := by
      funext v
      change extended (e v).val = a v
      unfold extended
      rw [dite_eq_left (e v).isLt]
      exact congrArg a (e.symm_apply_apply v)
    exact ⟨extended, (holds_mapVars _ _ _).mpr (agrees.symm ▸ h)⟩

noncomputable def thresholdFormula {n} (F : Formula (Fin n)) (x : Fin n → Bool)
    (k : Pulse n) : Search.CNF :=
  mapVars address (fixed F ++ pins x k)

noncomputable def thresholdWord {n} (F : Formula (Fin n)) (x : Fin n → Bool)
    (k : Pulse n) : List Bool :=
  Search.encodeCNF (thresholdFormula F x k)

theorem threshold_width {n} {F : Formula (Fin n)} (h : WidthThree F)
    (x : Fin n → Bool) (k : Pulse n) : Search.IsKCNF 3 (thresholdFormula F x k) :=
  width_mapVars _ (width_append (width_fixed h) (width_pins x k))

theorem ksat_iff_threshold {n} {F : Formula (Fin n)} (width : WidthThree F)
    (x : Fin n → Bool) (k : Pulse n) :
    thresholdWord F x k ∈ Search.KSAT 3 ↔
      ∃ y : Fin n → Bool, Holds y F ∧ k.val+1 ≤ score x y := by
  have sat :
      Search.Satisfiable (thresholdFormula F x k) ↔
        ∃ y : Fin n → Bool, Holds y F ∧ k.val+1 ≤ score x y :=
    (nat_sat_iff _).trans (typed_sat_iff F x k)
  constructor
  · rintro ⟨G, _, encoded, good⟩
    have same : G = thresholdFormula F x k := PEqualNP.Library.L026 encoded
    exact sat.mp (same ▸ good)
  · intro good
    exact ⟨thresholdFormula F x k, threshold_width width x k, rfl, sat.mpr good⟩

private theorem map_flatten {V W : Type} (f : V → W) (Fs : List (List V)) :
    Fs.flatten.map f = (Fs.map (List.map f)).flatten := by
  induction Fs with
  | nil => rfl
  | cons F rest ih =>
    change (F ++ rest.flatten).map f = F.map f ++ (rest.map (List.map f)).flatten
    rw [List.map_append, ih]

private theorem mapVars_append {V W : Type} (f : V → W) (F G : Formula V) :
    mapVars f (F ++ G) = mapVars f F ++ mapVars f G := by
  simp [mapVars]

private theorem mapVars_blocks {V W : Type} {r : ℕ} (f : V → W)
    (F : Fin r → Formula V) : mapVars f (blocks F) = blocks (fun i => mapVars f (F i)) := by
  simp only [mapVars, blocks, map_flatten, List.map_ofFn, Function.comp_def]

private theorem encode_append (F G : Search.CNF) :
    Search.encodeCNF (F ++ G) = Search.encodeCNF F ++ Search.encodeCNF G := by
  simp [Search.encodeCNF, List.flatMap_append]

private theorem encode_flatten (Fs : List Search.CNF) :
    Search.encodeCNF Fs.flatten = (Fs.map Search.encodeCNF).flatten := by
  induction Fs with
  | nil => rfl
  | cons F rest ih =>
    change Search.encodeCNF (F ++ rest.flatten) =
      Search.encodeCNF F ++ (rest.map Search.encodeCNF).flatten
    rw [encode_append, ih]

private theorem encode_blocks {r : ℕ} (F : Fin r → Search.CNF) :
    Search.encodeCNF (blocks F) = (List.ofFn (fun i => Search.encodeCNF (F i))).flatten := by
  simp only [blocks, encode_flatten, List.map_ofFn, Function.comp_def]

private def pinCode {U : Type} (i : ℕ) (t : U) : List (Bool ⊕ U) :=
  [.inl true,.inr t] ++
    (i.bits.flatMap fun b => [.inl true,.inl b]) ++
    [.inl false,.inl true,.inl false,.inl false]

private theorem map_pinCode {U : Type} (bits : U → Bool) (i : ℕ) (t : U) :
    (pinCode i t).map (Sum.elim id bits) = Search.encodeCNF (unit i (bits t)) := by
  have digits (xs : List Bool) :
      (xs.flatMap (fun b : Bool => ([.inl true,.inl b] : List (Bool ⊕ U)))).map
        (Sum.elim id bits) = xs.flatMap (fun b => [true,b]) := by
    induction xs with
    | nil => rfl
    | cons b rest ih => simp [List.flatMap_cons, ih]
  simp [pinCode, unit, digits, Search.encodeCNF, Search.encodeClause, Search.encodeLiteral,
    List.append_assoc]

def queryBits {n} (x : Fin n → Bool) (k : Pulse n) : Tags n → Bool :=
  Sum.elim x (fun j => decide (j = k))

noncomputable def wordLayout {n} (F : Formula (Fin n)) : List (Bool ⊕ Tags n) :=
  (Search.encodeCNF (mapVars address (fixed F))).map Sum.inl ++
  (List.ofFn (fun i : Fin n => pinCode (address (inputVar i)) (.inl i))).flatten ++
  (List.ofFn (fun j : Pulse n => pinCode (address (guardVar j)) (.inr j))).flatten

private theorem mapVars_unit {V W : Type} (f : V → W) (v : V) (b : Bool) :
    mapVars f (unit v b) = unit (f v) b := rfl

theorem word_projection {n} (F : Formula (Fin n)) (x : Fin n → Bool) (k : Pulse n) :
    (wordLayout F).map (Sum.elim id (queryBits x k)) = thresholdWord F x k := by
  simp [wordLayout, thresholdWord, thresholdFormula, pins, mapVars_append, mapVars_blocks,
    encode_append, encode_blocks, List.map_ofFn, map_pinCode, queryBits,
    mapVars_unit, Function.comp_def]

theorem word_length {n} (F : Formula (Fin n)) (x : Fin n → Bool) (k : Pulse n) :
    (thresholdWord F x k).length = (wordLayout F).length := by
  rw [← word_projection F x k, List.length_map]

open PerfectCover (Triple perfectCNF)

abbrev Port (B : Finset Triple) := Fin (Fintype.card ↥B)

noncomputable def port {B : Finset Triple} : ↥B ≃ Port B := Fintype.equivFin ↥B

private noncomputable def boardClauses (B : Finset Triple) :
    Finset (ProofComplexity.Clause ↥B) := by
  classical
  exact Finset.univ.filter fun C => C ∈ perfectCNF B

private theorem mem_boardClauses {B : Finset Triple} {C : ProofComplexity.Clause ↥B} :
    C ∈ boardClauses B ↔ C ∈ perfectCNF B := by
  classical
  simp [boardClauses]

private noncomputable def listBoardClause {B : Finset Triple} (C : ProofComplexity.Clause ↥B) :
    List (Port B × Bool) :=
  C.toList.map fun l => (port l.1,l.2)

noncomputable def boardBase (B : Finset Triple) : Formula (Port B) :=
  (boardClauses B).toList.map listBoardClause

theorem holds_boardBase (B : Finset Triple) (y : Port B → Bool) :
    Holds y (boardBase B) ↔
      ProofComplexity.Satisfies (y ∘ port) (perfectCNF B) := by
  classical
  rw [holds_iff]
  constructor
  · intro good C hC
    have listed : listBoardClause C ∈ boardBase B :=
      List.mem_map.mpr ⟨C, Finset.mem_toList.mpr (mem_boardClauses.mpr hC), rfl⟩
    obtain ⟨p, hp, value⟩ := good _ listed
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    exact ⟨l, Finset.mem_toList.mp hl, value⟩
  · intro good c hc
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l, hl, value⟩ := good C (mem_boardClauses.mp (Finset.mem_toList.mp hC))
    exact ⟨(port l.1,l.2), List.mem_map.mpr ⟨l, Finset.mem_toList.mpr hl, rfl⟩, value⟩

private theorem perfect_width (B : Finset Triple)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    (C : ProofComplexity.Clause ↥B) (hC : C ∈ perfectCNF B) : C.card ≤ 3 := by
  classical
  change ∃ p : Fin 3 × ℕ, C ∈ fiberClauses
    (Finset.univ.filter (fun t : ↥B => t.val p.1 = p.2)) (PerfectCover.incident B p) at hC
  obtain ⟨p, hC⟩ := hC
  let fiber : Finset ↥B := Finset.univ.filter (fun t : ↥B => t.val p.1 = p.2)
  change C ∈ fiberClauses fiber (PerfectCover.incident B p) at hC
  rcases hC with ⟨_, rfl⟩ | ⟨_, t, _, rfl⟩ | ⟨t, _, u, _, _, rfl⟩
  · apply Finset.card_image_le.trans
    have image : fiber.image Subtype.val = degreeFiber B p.1 p.2 := by
      ext t
      constructor
      · rintro ht
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
        exact mem_degreeFiber.mpr ⟨u.property, (Finset.mem_filter.mp hu).2⟩
      · intro ht
        obtain ⟨inBoard, coordinate⟩ := mem_degreeFiber.mp ht
        exact Finset.mem_image.mpr ⟨⟨t,inBoard⟩, by simp [fiber, coordinate], rfl⟩
    rw [← Finset.card_image_of_injective fiber (Subtype.val_injective : Function.Injective
      (Subtype.val : ↥B → Triple)), image]
    exact degree p.1 p.2
  · simp
  · exact (Finset.card_insert_le _ _).trans (by simp)

theorem width_boardBase (B : Finset Triple) (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) :
    WidthThree (boardBase B) := by
  intro c hc
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
  simpa only [listBoardClause, List.length_map, Finset.length_toList] using
    perfect_width B degree C (mem_boardClauses.mp (Finset.mem_toList.mp hC))

noncomputable def boardScore (B : Finset Triple) (x y : ↥B → Bool) : ℕ :=
  score (x ∘ port.symm) (y ∘ port.symm)

noncomputable def boardThresholdWord (B : Finset Triple) (x : ↥B → Bool)
    (k : Pulse (Fintype.card ↥B)) : List Bool :=
  thresholdWord (boardBase B) (x ∘ port.symm) k

theorem board_ksat_iff_threshold (B : Finset Triple)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3) (x : ↥B → Bool)
    (k : Pulse (Fintype.card ↥B)) :
    boardThresholdWord B x k ∈ Search.KSAT 3 ↔
      ∃ y : ↥B → Bool, ProofComplexity.Satisfies y (perfectCNF B) ∧ k.val+1 ≤ boardScore B x y := by
  unfold boardThresholdWord
  rw [ksat_iff_threshold (width_boardBase B degree) (x ∘ port.symm) k]
  constructor
  · rintro ⟨y, good, cap⟩
    refine ⟨y ∘ port, (holds_boardBase B y).mp good, ?_⟩
    simpa only [boardScore, Function.comp_def, Equiv.apply_symm_apply] using cap
  · rintro ⟨y, good, cap⟩
    refine ⟨y ∘ port.symm, (holds_boardBase B _).mpr ?_, cap⟩
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using good

theorem board_word_projection (B : Finset Triple) (x : ↥B → Bool)
    (k : Pulse (Fintype.card ↥B)) :
    (wordLayout (boardBase B)).map (Sum.elim id (queryBits (x ∘ port.symm) k)) =
      boardThresholdWord B x k :=
  word_projection (boardBase B) (x ∘ port.symm) k

private noncomputable def queryAddress {B : Finset Triple}
    (k : Pulse (Fintype.card ↥B)) : Bool ⊕ Tags (Fintype.card ↥B) → Bool ⊕ ↥B
  | .inl b => .inl b
  | .inr (.inl i) => .inr (port.symm i)
  | .inr (.inr j) => .inl (decide (j = k))

/-- A threshold query word needs only constant wires and raw board-weight bits. -/
noncomputable def boardProjection (B : Finset Triple) (k : Pulse (Fintype.card ↥B)) :
    List (Bool ⊕ ↥B) :=
  (wordLayout (boardBase B)).map (queryAddress k)

theorem boardProjection_length (B : Finset Triple) (k : Pulse (Fintype.card ↥B)) :
    (boardProjection B k).length = (wordLayout (boardBase B)).length := by
  simp only [boardProjection, List.length_map]

theorem boardProjection_word (B : Finset Triple) (x : ↥B → Bool)
    (k : Pulse (Fintype.card ↥B)) :
    (boardProjection B k).map (Sum.elim id x) = boardThresholdWord B x k := by
  rw [boardProjection, List.map_map, ← board_word_projection B x k]
  have same : (Sum.elim id x) ∘ queryAddress k =
      Sum.elim id (queryBits (x ∘ port.symm) k) := by
    funext address
    cases address with
    | inl b => rfl
    | inr tag => cases tag <;> rfl
  rw [same]

theorem thresholdFormula_length {n} (F : Formula (Fin n)) (x : Fin n → Bool) (k : Pulse n) :
    (thresholdFormula F x k).length = F.length + 24*n^2 + 12*n + 1 := by
  simp only [thresholdFormula, fixed, pins, mapVars, blocks, andCNF, orCNF, unit,
    List.length_map, List.length_append, List.length_flatten, List.map_ofFn, Function.comp_def,
    List.length_cons, List.length_nil, List.ofFn_const, List.sum_replicate_nat]
  ring

theorem thresholdLiteral_lt {n} {F : Formula (Fin n)} {x : Fin n → Bool} {k : Pulse n}
    {c : Search.Clause} {l : Search.Literal} (hc : c ∈ thresholdFormula F x k) (hl : l ∈ c) :
    l.1 < 8*n^2 + 9*n + 1 := by
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hc
  obtain ⟨L, _, rfl⟩ := List.mem_map.mp hl
  have count : Fintype.card (Var n) = 8*n^2 + 9*n + 1 := by
    simp only [Var, Position, Pulse, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  change address L.1 < _
  rw [← count]
  exact (Fintype.equivFin (Var n) L.1).isLt

theorem boardBase_length_le (B : Finset Triple) :
    (boardBase B).length ≤ 3*Fintype.card ↥B + (Fintype.card ↥B)^2 := by
  classical
  let positive (p : Fin 3 × ↥B) : ProofComplexity.Clause ↥B :=
    (Finset.univ.filter fun t : ↥B => t.val p.1 = p.2.val p.1).image fun t => (t,true)
  let negative (p : ↥B × ↥B) : ProofComplexity.Clause ↥B := {(p.1,false), (p.2,false)}
  let left := Finset.univ.image positive
  let right := Finset.univ.image negative
  have subset : boardClauses B ⊆ left ∪ right := by
    intro C hC
    have member := mem_boardClauses.mp hC
    change ∃ p : Fin 3 × ℕ, C ∈ fiberClauses
      (Finset.univ.filter (fun t : ↥B => t.val p.1 = p.2)) (PerfectCover.incident B p) at member
    obtain ⟨p, member⟩ := member
    rcases member with ⟨present, rfl⟩ | ⟨absent, t, inFiber, rfl⟩ | ⟨t, _, u, _, _, rfl⟩
    · obtain ⟨t, inBoard, coordinate⟩ := present
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(p.1,⟨t,inBoard⟩), Finset.mem_univ _, by
        simp only [positive, coordinate]⟩
    · exact (absent ⟨t.val,t.property,(Finset.mem_filter.mp inFiber).2⟩).elim
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem negative (Finset.mem_univ (t,u)))
  have leftBound : left.card ≤ 3*Fintype.card ↥B :=
    Finset.card_image_le.trans (by simp [Fintype.card_prod])
  have rightBound : right.card ≤ (Fintype.card ↥B)^2 :=
    Finset.card_image_le.trans (by simp [Fintype.card_prod, pow_two])
  calc
    (boardBase B).length = (boardClauses B).card := by simp [boardBase]
    _ ≤ (left ∪ right).card := Finset.card_le_card subset
    _ ≤ left.card + right.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add leftBound rightBound

end PEqualNP.ResolutionCover.RationalSimulation.ThresholdCNF

#print axioms PEqualNP.ResolutionCover.RationalSimulation.ThresholdCNF.board_ksat_iff_threshold
#print axioms PEqualNP.ResolutionCover.RationalSimulation.ThresholdCNF.boardProjection_word
