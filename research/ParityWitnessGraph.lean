import LayeredCutGraph
import CriticalParityPath
import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator.ParityWitnessGraph

open PEqualNP.Outside.L_lib_823 (cnt cnt_succ cnt_zero)

abbrev bankWidth (b : ℕ) := b + (b + 1)
abbrev width (b : ℕ) := bankWidth b + bankWidth b

@[simp] theorem width_eq (b : ℕ) : width b = 4 * b + 2 := by
  unfold width bankWidth
  omega

theorem width_even (b : ℕ) : Even (width b) := ⟨bankWidth b, rfl⟩

variable {b : ℕ}

def prefixParity (x : LayeredWord b) (j : Fin (b + 1)) : Bool :=
  decide (cnt x j.val % 2 = 1)

def even (x : LayeredWord b) : Bool := !(prefixParity x (Fin.last b))

theorem even_eq_weight (x : LayeredWord b) :
    even x = decide (hammingWeight x % 2 = 0) := by
  have full : cnt x b = hammingWeight x := by
    unfold cnt hammingWeight
    congr 1
    ext i
    simp
  unfold even prefixParity
  change (!decide (cnt x b % 2 = 1)) = decide (hammingWeight x % 2 = 0)
  rw [full]
  rcases Nat.mod_two_eq_zero_or_one (hammingWeight x) with h | h <;> simp [h]

@[simp] theorem prefixParity_zero (x : LayeredWord b) : prefixParity x 0 = false := by
  simp [prefixParity, cnt_zero]

theorem prefixParity_step (x : LayeredWord b) (i : Fin b) :
    prefixParity x i.succ = xor (prefixParity x i.castSucc) (x i) := by
  unfold prefixParity
  change decide (cnt x (i.val + 1) % 2 = 1) = xor (decide (cnt x i.val % 2 = 1)) (x i)
  rw [cnt_succ x i.val i.isLt]
  change decide ((cnt x i.val + (if x i = true then 1 else 0)) % 2 = 1) =
    xor (decide (cnt x i.val % 2 = 1)) (x i)
  cases x i
  · simp
  · rcases Nat.mod_two_eq_zero_or_one (cnt x i.val) with h | h
    · have next : (cnt x i.val + 1) % 2 = 1 := by omega
      simp [h, next]
    · have next : (cnt x i.val + 1) % 2 = 0 := by omega
      simp [h, next]

/-- A witness records the running XOR of the input bits. -/
def Witness (odd : Bool) (x : LayeredWord b) (w : LayeredWord (b + 1)) : Prop :=
  w 0 = false ∧ w (Fin.last b) = odd ∧
    ∀ i : Fin b, w i.succ = xor (w i.castSucc) (x i)

theorem Witness.unique {odd : Bool} {x : LayeredWord b} {w : LayeredWord (b + 1)}
    (valid : Witness odd x w) : w = prefixParity x := by
  funext j
  induction j using Fin.induction with
  | zero => simp [valid.1]
  | succ i ih => rw [valid.2.2 i, prefixParity_step, ih]

theorem Witness.even_eq {odd : Bool} {x : LayeredWord b} {w : LayeredWord (b + 1)}
    (valid : Witness odd x w) : even x = !odd := by
  have final : prefixParity x (Fin.last b) = odd := by
    rw [← valid.unique, valid.2.1]
  simp only [even, final]

theorem exists_witness_iff (odd : Bool) (x : LayeredWord b) :
    (∃ w, Witness odd x w) ↔ even x = !odd := by
  constructor
  · rintro ⟨w, valid⟩
    exact valid.even_eq
  · intro equal
    have final : prefixParity x (Fin.last b) = odd := by
      simpa [even] using congrArg Bool.not equal
    exact ⟨prefixParity x, prefixParity_zero x, final, prefixParity_step x⟩

private def bankPort (right : Bool) (i : Fin (bankWidth b)) : Fin (width b) :=
  if right then i.natAdd (bankWidth b) else i.castAdd (bankWidth b)

def dataPort (right : Bool) (i : Fin b) : Fin (width b) :=
  bankPort right (i.castAdd (b + 1))

def witnessPort (right : Bool) (j : Fin (b + 1)) : Fin (width b) :=
  bankPort right (j.natAdd b)

def readData (right : Bool) (x : LayeredWord (width b)) : LayeredWord b :=
  fun i => x (dataPort right i)

def readWitness (right : Bool) (x : LayeredWord (width b)) : LayeredWord (b + 1) :=
  fun j => x (witnessPort right j)

def pack (x : LayeredWord b) (u : LayeredWord (b + 1))
    (y : LayeredWord b) (v : LayeredWord (b + 1)) : LayeredWord (width b) :=
  Fin.addCases (Fin.addCases x u) (Fin.addCases y v)

@[simp] theorem readData_pack_left (x : LayeredWord b) (u) (y) (v) :
    readData false (pack x u y v) = x := by
  funext i
  simp [readData, dataPort, bankPort, pack]

@[simp] theorem readData_pack_right (x : LayeredWord b) (u) (y) (v) :
    readData true (pack x u y v) = y := by
  funext i
  change Fin.addCases (Fin.addCases x u) (Fin.addCases y v)
    ((i.castAdd (b + 1)).natAdd (bankWidth b)) = y i
  rw [Fin.addCases_right, Fin.addCases_left]

@[simp] theorem readWitness_pack_left (x : LayeredWord b) (u) (y) (v) :
    readWitness false (pack x u y v) = u := by
  funext i
  simp [readWitness, witnessPort, bankPort, pack]

@[simp] theorem readWitness_pack_right (x : LayeredWord b) (u) (y) (v) :
    readWitness true (pack x u y v) = v := by
  funext i
  change Fin.addCases (Fin.addCases x u) (Fin.addCases y v)
    ((i.natAdd b).natAdd (bankWidth b)) = v i
  rw [Fin.addCases_right, Fin.addCases_right]

def dataWord (x : LayeredWord b) : LayeredWord (width b) :=
  pack x (fun _ => false) (fun _ => false) (fun _ => false)

@[simp] theorem readData_dataWord (x : LayeredWord b) : readData false (dataWord x) = x :=
  readData_pack_left _ _ _ _

/-- A wiring of the canonical data state using only input bits and false. -/
def dataWordInput (b : ℕ) : Fin (width b) → Bool ⊕ Fin b :=
  Fin.addCases (Fin.addCases Sum.inr (fun _ => Sum.inl false)) (fun _ => Sum.inl false)

theorem dataWord_eq_wiring (x : LayeredWord b) :
    dataWord x = fun i => (dataWordInput b i).elim id x := by
  funext i
  induction i using Fin.addCases with
  | left j =>
      induction j using Fin.addCases <;>
        simp only [dataWord, pack, dataWordInput, Fin.addCases_left, Fin.addCases_right,
          Sum.elim_inl, Sum.elim_inr, id]
  | right j =>
      simp only [dataWord, pack, dataWordInput, Fin.addCases_right, Sum.elim_inl, id]
      induction j using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right]

private def edgeProp (i : Fin 6) (x y : LayeredWord (width b)) : Prop :=
  match i.val with
  | 1 => Witness false (readData false x) (readWitness false x) ∧ readData false x = readData false y
  | 2 => Witness true (readData false y) (readWitness false y) ∧ readData false y = readData false x
  | 3 => Witness false (readData true x) (readWitness true x) ∧ readData true x = readData false y
  | 4 => Witness true (readData false y) (readWitness false y) ∧ readData false y = readData false x
  | _ => True

/-- The two witness banks at layer 3 allow every odd layer-2 state
to reach every even layer-4 state. -/
noncomputable def graph (b : ℕ) : LayeredCutGraph (width b) 6 := by
  classical
  exact ⟨fun _ => true, fun _ => true, fun i x y => decide (edgeProp i x y)⟩

private theorem edge_iff (i : Fin 6) (x y : LayeredWord (width b)) :
    (graph b).edge i x y = true ↔ edgeProp i x y := by simp [graph]

private theorem witness_conflict {x y z : LayeredWord b} {u v : LayeredWord (b + 1)}
    (left : Witness false x u ∧ x = z) (right : Witness true y v ∧ y = z) : False := by
  have e := left.1.even_eq
  have o := right.1.even_eq
  simp only [left.2, right.2, Bool.not_false, Bool.not_true] at e o
  rw [e] at o
  contradiction

private theorem no_edge_pair_left {x y z : LayeredWord (width b)}
    (a : (graph b).edge 1 x y = true) (d : (graph b).edge 2 y z = true) : False :=
  witness_conflict ((edge_iff _ _ _).mp a) ((edge_iff _ _ _).mp d)

private theorem no_edge_pair_right {x y z : LayeredWord (width b)}
    (a : (graph b).edge 3 x y = true) (d : (graph b).edge 4 y z = true) : False :=
  witness_conflict ((edge_iff _ _ _).mp a) ((edge_iff _ _ _).mp d)

theorem noFullPath (b : ℕ) : ¬ (graph b).HasFullPath := by
  rintro ⟨path, valid⟩
  exact no_edge_pair_left (valid.edges 1) (valid.edges 2)

/-- Individual layers have constant separators for prefix- and suffix-reachability. -/
def layerSeparator (i : Fin 7) (_ : LayeredWord (width b)) : Bool :=
  decide (i.val ≤ 2)

theorem layerSeparator_correct (b : ℕ) :
    (∀ i x, (graph b).Reaches i x → layerSeparator i x = true) ∧
    (∀ i x, (graph b).ReachesFinish i x → layerSeparator i x = false) := by
  constructor
  · rintro i x ⟨path, _, _, edges⟩
    apply decide_eq_true
    by_contra late
    exact no_edge_pair_left (edges 1 (by change 1 < i.val; omega))
      (edges 2 (by change 2 < i.val; omega))
  · rintro i x ⟨path, _, _, edges⟩
    apply decide_eq_false
    intro early
    exact no_edge_pair_right (edges 3 (by change i.val ≤ 3; omega))
      (edges 4 (by change i.val ≤ 4; omega))

variable {c : Fin 7 → LayeredWord (width b) → Bool}

private theorem cut_accepts_even (cut : LayeredGraphCut (graph b) c)
    (x : LayeredWord (width b)) (pos : even (readData false x) = true) : c 2 x = true := by
  obtain ⟨w, witness⟩ := (exists_witness_iff false _).mpr pos
  let u := pack (readData false x) w (fun _ => false) (fun _ => false)
  have start : c 0 u = true := cut.accepts u rfl
  have first : c 0 u ≤ c 1 u := cut.step 0 ((edge_iff _ _ _).mpr trivial)
  have second : c 1 u ≤ c 2 x := cut.step 1 ((edge_iff _ _ _).mpr (by
    change Witness false (readData false u) (readWitness false u) ∧ readData false u = readData false x
    simpa [u] using witness))
  exact (Bool.le_iff_imp.mp second) ((Bool.le_iff_imp.mp first) start)

private theorem cut_rejects_odd (cut : LayeredGraphCut (graph b) c)
    (x : LayeredWord (width b)) (neg : even (readData false x) = false) : c 4 x = false := by
  obtain ⟨w, witness⟩ := (exists_witness_iff true _).mpr neg
  let u := pack (readData false x) w (fun _ => false) (fun _ => false)
  have finish : c 6 u = false := cut.rejects u rfl
  have first : c 4 x ≤ c 5 u := cut.step 4 ((edge_iff _ _ _).mpr (by
    change Witness true (readData false u) (readWitness false u) ∧ readData false u = readData false x
    simpa [u] using witness))
  have second : c 5 u ≤ c 6 u := cut.step 5 ((edge_iff _ _ _).mpr trivial)
  apply Bool.eq_false_of_not_eq_true
  intro accepted
  have endAccepted := (Bool.le_iff_imp.mp second) ((Bool.le_iff_imp.mp first) accepted)
  simp [finish] at endAccepted

private theorem cut_bridge (cut : LayeredGraphCut (graph b) c)
    (x y : LayeredWord (width b)) (neg : even (readData false x) = false)
    (pos : even (readData false y) = true) : c 2 x ≤ c 4 y := by
  obtain ⟨u, oddWitness⟩ := (exists_witness_iff true _).mpr neg
  obtain ⟨v, evenWitness⟩ := (exists_witness_iff false _).mpr pos
  let z := pack (readData false x) u (readData false y) v
  have first : c 2 x ≤ c 3 z := cut.step 2 ((edge_iff _ _ _).mpr (by
    change Witness true (readData false z) (readWitness false z) ∧ readData false z = readData false x
    simpa [z] using oddWitness))
  have second : c 3 z ≤ c 4 y := cut.step 3 ((edge_iff _ _ _).mpr (by
    change Witness false (readData true z) (readWitness true z) ∧ readData true z = readData false y
    simpa [z] using evenWitness))
  exact first.trans second

theorem cut_parity_dichotomy (cut : LayeredGraphCut (graph b) c) :
    (∀ x, c 2 x = even (readData false x)) ∨ (∀ x, c 4 x = even (readData false x)) := by
  classical
  by_cases oddAccepted : ∃ x, even (readData false x) = false ∧ c 2 x = true
  · obtain ⟨x, odd, accepted⟩ := oddAccepted
    right
    intro y
    cases parity : even (readData false y)
    · exact cut_rejects_odd cut y parity
    · exact (Bool.le_iff_imp.mp (cut_bridge cut x y odd parity)) accepted
  · left
    intro x
    cases parity : even (readData false x)
    · apply Bool.eq_false_of_not_eq_true
      exact fun accepted => oddAccepted ⟨x, parity, accepted⟩
    · exact cut_accepts_even cut x parity

theorem cut_even_on_data_layer (cut : LayeredGraphCut (graph b) c) :
    ∃ i : Fin 7, (i = 2 ∨ i = 4) ∧ ∀ x, c i (dataWord x) = even x := by
  rcases cut_parity_dichotomy cut with left | right
  · exact ⟨2, Or.inl rfl, fun x => by simpa using left (dataWord x)⟩
  · exact ⟨4, Or.inr rfl, fun x => by simpa using right (dataWord x)⟩

abbrev CNF (V : Type) := List (List (V × Bool))

def Holds {V : Type} (x : V → Bool) (F : CNF V) : Prop :=
  ∀ C ∈ F, ∃ l ∈ C, x l.1 = l.2

private theorem holds_nil {V : Type} (x : V → Bool) : Holds x [] ↔ True := by
  simp [Holds]

private theorem holds_cons {V : Type} (x : V → Bool) (C : List (V × Bool)) (F : CNF V) :
    Holds x (C :: F) ↔ (∃ l ∈ C, x l.1 = l.2) ∧ Holds x F := by
  simp only [Holds, List.mem_cons, or_imp, forall_and, forall_eq]

private theorem literal_exists_cons {V : Type} (x : V → Bool) (l : V × Bool)
    (C : List (V × Bool)) :
    (∃ k ∈ l :: C, x k.1 = k.2) ↔ x l.1 = l.2 ∨ ∃ k ∈ C, x k.1 = k.2 := by
  constructor
  · rintro ⟨k, hk, value⟩
    rcases List.mem_cons.mp hk with rfl | member
    · exact Or.inl value
    · exact Or.inr ⟨k, member, value⟩
  · rintro (value | ⟨k, member, value⟩)
    · exact ⟨l, List.mem_cons_self, value⟩
    · exact ⟨k, List.mem_cons_of_mem l member, value⟩

private theorem holds_append {V : Type} (x : V → Bool) (A B : CNF V) :
    Holds x (A ++ B) ↔ Holds x A ∧ Holds x B := by
  simp [Holds, List.mem_append, or_imp, forall_and]

private def clausesFor {V : Type} {n : ℕ} (f : Fin n → CNF V) : CNF V :=
  (List.finRange n).flatMap f

private theorem holds_clausesFor {V : Type} {n : ℕ} (x : V → Bool) (f : Fin n → CNF V) :
    Holds x (clausesFor f) ↔ ∀ i, Holds x (f i) := by
  constructor
  · intro all i C member
    exact all C (List.mem_flatMap.mpr ⟨i, by simp, member⟩)
  · intro all C member
    obtain ⟨i, _, hc⟩ := List.mem_flatMap.mp member
    exact all i C hc

private theorem clausesFor_width {V : Type} {n : ℕ} (f : Fin n → CNF V)
    (small : ∀ i C, C ∈ f i → C.length ≤ 3) :
    ∀ C ∈ clausesFor f, C.length ≤ 3 := by
  intro C member
  obtain ⟨i, _, hc⟩ := List.mem_flatMap.mp member
  exact small i C hc

private theorem clausesFor_count {V : Type} {n k : ℕ} (f : Fin n → CNF V)
    (count : ∀ i, (f i).length = k) : (clausesFor f).length = n * k := by
  simp [clausesFor, List.length_flatMap, count]

private def xorCNF {V : Type} (a b out : V) : CNF V :=
  [[(a,true),(b,true),(out,false)], [(a,true),(b,false),(out,true)],
   [(a,false),(b,true),(out,true)], [(a,false),(b,false),(out,false)]]

private theorem holds_xorCNF {V : Type} (x : V → Bool) (a b out : V) :
    Holds x (xorCNF a b out) ↔ x out = xor (x a) (x b) := by
  simp only [xorCNF, holds_cons, literal_exists_cons, List.mem_nil_iff, false_and, exists_false,
    or_false, holds_nil, and_true]
  cases x a <;> cases x b <;> cases x out <;> simp

private theorem xorCNF_width {V : Type} (a b out : V) :
    ∀ C ∈ xorCNF a b out, C.length ≤ 3 := by
  simp [xorCNF]

private def equalCNF {V : Type} (a b : V) : CNF V :=
  [[(a,false),(b,true)], [(a,true),(b,false)]]

private theorem holds_equalCNF {V : Type} (x : V → Bool) (a b : V) :
    Holds x (equalCNF a b) ↔ x a = x b := by
  simp only [equalCNF, holds_cons, literal_exists_cons, List.mem_nil_iff, false_and, exists_false,
    or_false, holds_nil, and_true]
  cases x a <;> cases x b <;> simp

private theorem equalCNF_width {V : Type} (a b : V) :
    ∀ C ∈ equalCNF a b, C.length ≤ 3 := by
  simp [equalCNF]

/-- Two unit clauses fix the endpoints and four clauses verify each XOR. -/
def witnessCNF {V : Type} (data : Fin b → V) (state : Fin (b + 1) → V) (odd : Bool) : CNF V :=
  [[(state 0,false)],[(state (Fin.last b),odd)]] ++
    clausesFor (fun i => xorCNF (state i.castSucc) (data i) (state i.succ))

theorem holds_witnessCNF {V : Type} (x : V → Bool)
    (data : Fin b → V) (state : Fin (b + 1) → V) (odd : Bool) :
    Holds x (witnessCNF data state odd) ↔ Witness odd (x ∘ data) (x ∘ state) := by
  have units : Holds x [[(state 0,false)],[(state (Fin.last b),odd)]] ↔
      x (state 0) = false ∧ x (state (Fin.last b)) = odd := by
    simp [Holds]
  simp only [witnessCNF, holds_append, units, holds_clausesFor, holds_xorCNF, Witness,
    Function.comp_apply, and_assoc]

theorem witnessCNF_width {V : Type} (data : Fin b → V) (state : Fin (b + 1) → V) (odd : Bool) :
    ∀ C ∈ witnessCNF data state odd, C.length ≤ 3 := by
  intro C member
  rcases List.mem_append.mp member with first | rest
  · rcases List.mem_cons.mp first with rfl | first
    · simp
    · obtain rfl := List.mem_singleton.mp first
      simp
  · exact clausesFor_width _ (fun i => xorCNF_width _ _ _) C rest

private def testCNF {V : Type} (data peer : Fin b → V) (state : Fin (b + 1) → V)
    (odd : Bool) : CNF V :=
  witnessCNF data state odd ++ clausesFor (fun i => equalCNF (data i) (peer i))

private theorem holds_testCNF {V : Type} (x : V → Bool) (data peer : Fin b → V)
    (state : Fin (b + 1) → V) (odd : Bool) :
    Holds x (testCNF data peer state odd) ↔
      Witness odd (x ∘ data) (x ∘ state) ∧ x ∘ data = x ∘ peer := by
  simp [testCNF, holds_append, holds_witnessCNF, holds_clausesFor, holds_equalCNF, funext_iff]

private theorem testCNF_width {V : Type} (data peer : Fin b → V)
    (state : Fin (b + 1) → V) (odd : Bool) : ∀ C ∈ testCNF data peer state odd, C.length ≤ 3 := by
  intro C member
  rcases List.mem_append.mp member with check | equal
  · exact witnessCNF_width _ _ _ C check
  · exact clausesFor_width _ (fun i => equalCNF_width _ _) C equal

private theorem testCNF_count {V : Type} (data peer : Fin b → V)
    (state : Fin (b + 1) → V) (odd : Bool) : (testCNF data peer state odd).length = 6 * b + 2 := by
  simp only [testCNF, witnessCNF, List.length_append, List.length_cons, List.length_nil]
  rw [clausesFor_count _ (k:=4) (fun _ => rfl), clausesFor_count _ (k:=2) (fun _ => rfl)]
  omega

/-- The edge formula reads the source and destination state words. -/
def edgeCNF (b : ℕ) (i : Fin 6) : CNF (Fin (width b) ⊕ Fin (width b)) :=
  match i.val with
  | 1 => testCNF (Sum.inl ∘ dataPort false) (Sum.inr ∘ dataPort false)
      (Sum.inl ∘ witnessPort false) false
  | 2 => testCNF (Sum.inr ∘ dataPort false) (Sum.inl ∘ dataPort false)
      (Sum.inr ∘ witnessPort false) true
  | 3 => testCNF (Sum.inl ∘ dataPort true) (Sum.inr ∘ dataPort false)
      (Sum.inl ∘ witnessPort true) false
  | 4 => testCNF (Sum.inr ∘ dataPort false) (Sum.inl ∘ dataPort false)
      (Sum.inr ∘ witnessPort false) true
  | _ => []

theorem edge_iff_holds_edgeCNF (i : Fin 6) (x y : LayeredWord (width b)) :
    (graph b).edge i x y = true ↔ Holds (Sum.elim x y) (edgeCNF b i) := by
  rw [edge_iff]
  fin_cases i <;>
    simp [edgeCNF, edgeProp, holds_nil, holds_testCNF, Function.comp_def] <;> rfl

theorem edgeCNF_width (i : Fin 6) : ∀ C ∈ edgeCNF b i, C.length ≤ 3 := by
  fin_cases i
  · simp [edgeCNF]
  · exact testCNF_width _ _ _ _
  · exact testCNF_width _ _ _ _
  · exact testCNF_width _ _ _ _
  · exact testCNF_width _ _ _ _
  · simp [edgeCNF]

theorem edgeCNF_count (i : Fin 6) : (edgeCNF b i).length ≤ 6 * b + 2 := by
  fin_cases i <;> simp [edgeCNF, testCNF_count]

end PEqualNP.ResolutionCover.SliceComparator.ParityWitnessGraph
