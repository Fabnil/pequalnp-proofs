namespace ClauseSearchRealize

open PEqualNP.CircuitLowerBounds PEqualNP.ProofComplexity PEqualNP.MetaComplexity.NestedCover
open ClauseSearchProgram ClauseSearchScanner

variable {V : Type} [Fintype V] [DecidableEq V] {e b : ℕ}

def inputs (order : V ≃ Fin e) (x : V → Bool) : List Bool :=
  [false,true] ++ List.ofFn (fun i : Fin e => x (order.symm i))

omit [Fintype V] [DecidableEq V] in
theorem inputsLength (order : V ≃ Fin e) (x : V → Bool) : (inputs order x).length = 2+e := by
  rw [inputs, List.length_append, List.length_ofFn]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem inputsOne (order : V ≃ Fin e) (x : V → Bool) : (inputs order x).getD 1 false = true := rfl

def inputWire (order : V ≃ Fin e) (v : V) : Fin (2+e) := ⟨2+(order v).val, by
  have := (order v).isLt
  omega⟩

theorem inputValue (order : V ≃ Fin e) (x : V → Bool) (v : V) :
    (inputs order x).getD (inputWire order v).val false = x v := by
  change ([false,true] ++ List.ofFn (fun i : Fin e => x (order.symm i))).getD (2+(order v).val) false = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  have sub : 2 + (order v).val - [false,true].length = (order v).val := by simp
  rw [sub]
  simp [(order v).isLt]

noncomputable def clauseTest (order : V ≃ Fin e) (cl : Clause V) : List (Fin (2+e) × Bool) :=
  cl.toList.map (fun l => (inputWire order l.1, l.2))

omit [Fintype V] [DecidableEq V] in
theorem clauseTestWidth (order : V ≃ Fin e) (cl : Clause V) : (clauseTest order cl).length = cl.card := by
  simp [clauseTest]

theorem clauseTestCorrect (order : V ≃ Fin e) (cl : Clause V) (x : V → Bool) :
    testLiterals (clauseTest order cl) (inputs order x) = true ↔ ¬ ClauseSat x cl := by
  have bit (l : Literal V) : (!( (inputs order x).getD (inputWire order l.1).val false == l.2)) = true ↔
      x l.1 ≠ l.2 := by
    rw [inputValue]
    cases x l.1 <;> cases l.2 <;> decide
  constructor
  · intro value sat
    obtain ⟨l, mem, eq⟩ := sat
    have hit : (inputWire order l.1, l.2) ∈ clauseTest order cl :=
      List.mem_map.mpr ⟨l, Finset.mem_toList.mpr mem, rfl⟩
    exact ((bit l).mp (List.all_eq_true.mp value _ hit)) eq
  · intro noSat
    apply List.all_eq_true.mpr
    intro p mem
    obtain ⟨l, member, rfl⟩ := List.mem_map.mp mem
    exact (bit l).mpr (fun eq => noSat ⟨l, Finset.mem_toList.mp member, eq⟩)

def code (order : V ≃ Fin e) (H : Circuit) (pick : Fin b → Fin (2+e+H.size)) (x : V → Bool) :
    Fin b → ZMod 2 := fun j => ((H.wires (inputs order x)).getD (pick j).val false).toNat

/-- A circuit and decoder which detect all violations of a given test set.
The decoder can return extra clauses from the ambient formula. -/
def Compiled (order : V ≃ Fin e) (F : Set (Clause V)) (work : Finset (Clause V))
    (S : Finset (Fin b → ZMod 2)) (cap : (Fin b → ZMod 2) → ℕ) (T : ℕ) : Prop :=
  ∃ (H : Circuit) (pick : Fin b → Fin (2+e+H.size)) (out : (Fin b → ZMod 2) → Finset (Clause V)),
    ReadsBack (2+e) H ∧ (∀ g ∈ H.gates, Shape g) ∧ cost H.gates ≤ T ∧
    (∀ y ∈ S, (out y).card ≤ cap y ∧ ∀ cl ∈ out y, cl ∈ F) ∧
    ∀ x, code order H pick x ∈ S ∧
      ((∀ cl ∈ out (code order H pick x), ClauseSat x cl) → ∀ cl ∈ work, ClauseSat x cl)

theorem compileConstant (order : V ≃ Fin e) (F : Set (Clause V)) (work : Finset (Clause V))
    (subset : ∀ cl ∈ work, cl ∈ F) (S : Finset (Fin b → ZMod 2)) (cap : (Fin b → ZMod 2) → ℕ)
    (nonempty : S.Nonempty) (room : work.card ≤ S.sup cap) (T : ℕ) : Compiled order F work S cap T := by
  classical
  obtain ⟨word, allowed, capacity⟩ := Finset.exists_mem_eq_sup S nonempty cap
  obtain ⟨H, pick, empty, reads, hw⟩ := ClauseSearchUpper.constantMessage (n := 2+e) (by omega) word
  let out (y : Fin b → ZMod 2) := if y = word then work else ∅
  have fixed (x : V → Bool) : code order H pick x = word :=
    funext (hw (inputs order x) (by simp [inputs]) (inputsOne order x))
  refine ⟨H, pick, out, reads, ?_, ?_, ?_, ?_⟩
  · simp [empty]
  · simp [empty, cost]
  · intro y hy
    by_cases eq : y = word
    · subst y
      simpa [out, ← capacity] using And.intro room subset
    · simp [out, eq]
  · intro x
    rw [fixed]
    exact ⟨allowed, by simp [out]⟩

private theorem parityFree (gs : List Gate) (only : ∀ g ∈ gs, g.op = .mod 2) : cost gs = 0 := by
  unfold cost
  rw [List.countP_eq_zero]
  intro g hg
  simp [nonlinear, only g hg]

def variablesUsed (work : Finset (Clause V)) : Finset V :=
  work.biUnion (fun cl => cl.image Prod.fst)

private theorem variablesBound (work : Finset (Clause V)) (w : ℕ)
    (width : ∀ cl ∈ work, cl.card ≤ w) : (variablesUsed work).card ≤ w*work.card := by
  unfold variablesUsed
  calc
    _ ≤ ∑ cl ∈ work, (cl.image Prod.fst).card := Finset.card_biUnion_le
    _ ≤ ∑ _cl ∈ work, w := Finset.sum_le_sum (fun cl hc => Finset.card_image_le.trans (width cl hc))
    _ = _ := by simp [Nat.mul_comm]

private theorem satReplays (work : Finset (Clause V)) {x z : V → Bool}
    (agree : ∀ v ∈ variablesUsed work, x v = z v) {cl : Clause V} (mem : cl ∈ work)
    (sat : ClauseSat x cl) : ClauseSat z cl := by
  obtain ⟨l, hl, val⟩ := sat
  have relevant : l.1 ∈ variablesUsed work := Finset.mem_biUnion.mpr ⟨cl, mem, Finset.mem_image_of_mem _ hl⟩
  exact ⟨l, hl, (agree l.1 relevant).symm.trans val⟩

/-- If the code set contains a sufficiently large affine subspace, encode
all used input bits there and let the decoder select one violated clause. -/
theorem compileAffine (order : V ≃ Fin e) (F : Set (Clause V)) (work : Finset (Clause V))
    (subset : ∀ cl ∈ work, cl ∈ F) (w : ℕ) (width : ∀ cl ∈ work, cl.card ≤ w)
    (S : Finset (Fin b → ZMod 2)) (cap : (Fin b → ZMod 2) → ℕ)
    (positive : ∀ y ∈ S, 1 ≤ cap y) (U : Submodule (ZMod 2) (Fin b → ZMod 2))
    (origin : Fin b → ZMod 2) (allowed : ∀ u ∈ U, origin + u ∈ S)
    (room : w*work.card ≤ Module.finrank (ZMod 2) U) (T : ℕ) : Compiled order F work S cap T := by
  classical
  let vars := variablesUsed work
  let basis := Module.finBasis (ZMod 2) U
  obtain ⟨index⟩ : Nonempty (vars ↪ Fin (Module.finrank (ZMod 2) U)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_coe, Fintype.card_fin]
      exact (variablesBound work w width).trans room)
  let packed (x : V → Bool) : U := ∑ v : vars, ((x v.val).toNat : ZMod 2) • basis (index v)
  let word (x : V → Bool) := origin + (packed x).val
  have sameBits (x z : V → Bool) (same : word x = word z) (v : vars) : x v.val = z v.val := by
    have samePack : packed x = packed z := Subtype.ext (add_left_cancel same)
    have unpack (x : V → Bool) : basis.coord (index v) (packed x) = ((x v.val).toNat : ZMod 2) := by
      rw [show packed x = ∑ q : vars, ((x q.val).toNat : ZMod 2) • basis (index q) from rfl, map_sum]
      rw [Finset.sum_eq_single v]
      · simp [Module.Basis.coord_apply]
      · intro j _ diff
        have ne : index v ≠ index j := fun same => diff (index.injective same).symm
        simp [Module.Basis.coord_apply, Finsupp.single_apply, ne]
      · intro h
        exact (h (Finset.mem_univ v)).elim
    have bits := congrArg (basis.coord (index v)) samePack
    rw [unpack x, unpack z] at bits
    have injectiveBit : ∀ a z : Bool, (a.toNat : ZMod 2) = (z.toNat : ZMod 2) → a = z := by decide
    exact injectiveBit _ _ bits
  let idx := Fintype.equivFin vars
  let raw (i : Fin (Fintype.card vars)) : Fin (2+e+([ ] : List Gate).length) := inputWire order (idx.symm i).val
  let coeff (j : Fin b) (i : Fin (Fintype.card vars)) := (basis (index (idx.symm i))).val j
  obtain ⟨tail, pick, reads, only, eval⟩ := appendAffineEncoder (n := 2+e) (by omega) [] (emptyLegal _).1 raw origin coeff
  let H : Circuit := ⟨[]++tail,0⟩
  have encode (x : V → Bool) : code order H pick x = word x := by
    funext j
    have h := eval (inputs order x) (inputsLength order x) (inputsOne order x) j
    change code order H pick x j = origin j + ∑ i, coeff j i *
      (((inputs order x).getD (inputWire order (idx.symm i).val).val false).toNat : ZMod 2) at h
    rw [h]
    simp_rw [inputValue]
    change origin j + ∑ i, coeff j i * ((x (idx.symm i).val).toNat : ZMod 2) = origin j + (packed x).val j
    congr 1
    have right : (packed x).val j = ∑ v : vars, (basis (index v)).val j * ((x v.val).toNat : ZMod 2) := by
      simp [packed, Finset.sum_apply, mul_comm]
    rw [right]
    exact Equiv.sum_comp idx.symm (fun v : vars => (basis (index v)).val j * ((x v.val).toNat : ZMod 2))
  let bad (y : Fin b → ZMod 2) := ∃ cl ∈ work, ∃ x, word x = y ∧ ¬ ClauseSat x cl
  let out (y : Fin b → ZMod 2) : Finset (Clause V) := if h : bad y then {Classical.choose h} else ∅
  refine ⟨H, pick, out, reads, ?_, ?_, ?_, ?_⟩
  · intro g hg
    exact Or.inr (Or.inl (only g hg))
  · change cost tail ≤ T
    rw [parityFree tail only]
    exact Nat.zero_le _
  · intro y hy
    by_cases h : bad y
    · have one := positive y hy
      have inside := subset _ (Classical.choose_spec h).1
      simp [out, h, one, inside]
    · simp [out, h]
  · intro x
    rw [encode]
    refine ⟨allowed (packed x).val (packed x).property, ?_⟩
    intro sat cl member
    by_contra missing
    have someBad : bad (word x) := ⟨cl, member, x, rfl, missing⟩
    obtain ⟨inside, z, sameCode, falsified⟩ := Classical.choose_spec someBad
    have chosen : Classical.choose someBad ∈ out (word x) := by simp [out, someBad]
    exact falsified (satReplays work (fun v hv => sameBits x z sameCode.symm ⟨v,hv⟩) inside (sat _ chosen))

private theorem mappedEntry {A B : Type} (items : List A) (f : A → B) (i : Fin items.length) (d : B) :
    (items.map f).getD i.val d = f (items.get i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt]
  rfl

/-- Use a linear number of nonlinear gates to find the first violated
test and encode the label of its output list. -/
theorem compileNonlinear (order : V ≃ Fin e) (F : Set (Clause V)) (work : Finset (Clause V))
    (subset : ∀ cl ∈ work, cl ∈ F) (w : ℕ) (width : ∀ cl ∈ work, cl.card ≤ w)
    (S : Finset (Fin b → ZMod 2)) (cap : (Fin b → ZMod 2) → ℕ)
    (nonempty : S.Nonempty) (totalRoom : work.card ≤ ∑ y ∈ S, cap y)
    (T : ℕ) (gateRoom : (w+2)*work.card ≤ T) : Compiled order F work S cap T := by
  classical
  obtain ⟨startWord, startOK⟩ := nonempty
  obtain ⟨assign, out, assigns, inside, budgets⟩ := ClauseSearchUpper.assignLists work S cap totalRoom
  let items := work.toList
  let tests := items.map (clauseTest order)
  let run := scan (2+e) tests [] 1
  obtain ⟨_, legal, listLength, earlier, counted, eval⟩ :=
    scanCorrect (n := 2+e) (by omega) tests [] 1 (emptyLegal _) (by change 1 < 2+e; omega)
  have count : run.2.length = items.length := by simpa only [tests, List.length_map] using listLength
  let get (i : Fin items.length) : work := ⟨items.get i, Finset.mem_toList.mp (List.get_mem items i)⟩
  let atFlag (i : Fin items.length) : Fin run.2.length := Fin.cast count.symm i
  let wire (i : Fin items.length) : Fin (2+e+run.1.length) :=
    ⟨run.2.get (atFlag i), earlier _ (List.get_mem _ (atFlag i))⟩
  let target (i : Fin items.length) := assign (get i)
  let coeff (j : Fin b) (i : Fin items.length) := target i j - startWord j
  obtain ⟨tail, pick, reads, only, hCode⟩ :=
    appendAffineEncoder (n := 2+e) (by omega) run.1 legal.1 wire startWord coeff
  let H : Circuit := ⟨run.1++tail, 0⟩
  let bits (x : V → Bool) := tests.map (fun t => testLiterals t (inputs order x))
  have size (x : V → Bool) : (bits x).length = items.length := by simp [bits, tests]
  have fails (x : V → Bool) (i : Fin items.length) :
      (bits x).getD i.val false = true ↔ ¬ ClauseSat x (get i).val := by
    have h : (bits x).getD i.val false = testLiterals (clauseTest order (items.get i)) (inputs order x) := by
      dsimp [bits, tests]
      rw [List.map_map]
      exact mappedEntry items _ i false
    rw [h]
    exact clauseTestCorrect order _ x
  have flag (x : V → Bool) (i : Fin items.length) :
      (wiresOf run.1 (inputs order x)).getD (wire i).val false = (firstFlags true (bits x)).getD i.val false := by
    have h := eval (inputs order x) (inputsLength order x) (inputsOne order x)
    change run.2.map (fun a => (wiresOf run.1 (inputs order x)).getD a false) = firstFlags true (bits x) at h
    have value := congrArg (fun l : List Bool => l.getD (atFlag i).val false) h
    rw [mappedEntry run.2 _ (atFlag i) false] at value
    exact value
  have expands (x : V → Bool) (j : Fin b) : code order H pick x j = startWord j +
      ∑ i : Fin items.length, coeff j i * (((firstFlags true (bits x)).getD i.val false).toNat : ZMod 2) := by
    have h := hCode (inputs order x) (inputsLength order x) (inputsOne order x) j
    change code order H pick x j = _ at h
    simpa only [flag x] using h
  refine ⟨H, pick, out, reads, ?_, ?_, ?_, ?_⟩
  · intro g mem
    rcases List.mem_append.mp mem with mid | extra
    · exact legal.2 _ mid
    · exact Or.inr (Or.inl (only _ extra))
  · change cost (run.1++tail) ≤ T
    have firstCost : cost (run.1++tail) = cost run.1 := by
      have zero := parityFree tail only
      unfold cost at *
      rw [List.countP_append, zero, Nat.add_zero]
    rw [firstCost]
    have amount : (tests.map (fun t => t.length+2)).sum = ∑ cl ∈ work, ((clauseTest order cl).length+2) := by
      simpa only [tests, items, List.map_map, Function.comp_def] using
        sumListOfFinset work (fun cl => (clauseTest order cl).length+2)
    have bound : cost run.1 ≤ (w+2)*work.card := calc
      _ = ∑ cl ∈ work, ((clauseTest order cl).length+2) := by simpa [cost, amount] using counted
      _ ≤ ∑ _cl ∈ work, (w+2) := Finset.sum_le_sum (fun cl mem => by
        rw [clauseTestWidth]; exact Nat.add_le_add_right (width cl mem) _)
      _ = _ := by simp [Nat.mul_comm]
    exact bound.trans gateRoom
  · intro y mem
    exact ⟨budgets y mem, fun cl hit => subset _ (inside y hit)⟩
  · intro x
    rcases firstFlagsCases (bits x) with none | ⟨k, hk, selected, others⟩
    · have word : code order H pick x = startWord := by
        funext j
        rw [expands]
        have off (i : Fin items.length) : (firstFlags true (bits x)).getD i.val false = false :=
          (none i.val (by rw [size]; exact i.isLt)).2
        simp only [off, Bool.toNat_false, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
      refine ⟨word.symm ▸ startOK, fun _ cl hc => ?_⟩
      by_contra h
      obtain ⟨i, eq⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hc : cl ∈ items)
      have no : ¬ ClauseSat x (get i).val := by
        change ¬ ClauseSat x (items.get i)
        rw [eq]
        exact h
      have hit := (fails x i).mpr no
      exact Bool.noConfusion ((none i.val (by rw [size]; exact i.isLt)).1.symm.trans hit)
    · let q : Fin items.length := ⟨k, by rwa [size] at hk⟩
      have word : code order H pick x = target q := by
        funext j
        rw [expands, Finset.sum_eq_single q]
        · rw [others k hk]
          simp only [decide_true, Bool.toNat_true, Nat.cast_one, mul_one, coeff]
          abel
        · intro i _ diff
          have ne : i.val ≠ k := fun equal => diff (Fin.ext equal)
          rw [others i.val (by rw [size]; exact i.isLt)]
          simp [ne]
        · intro miss
          exact (miss (Finset.mem_univ q)).elim
      have violated : ¬ ClauseSat x (get q).val := (fails x q).mp selected
      rw [word]
      exact ⟨(assigns (get q)).1, fun sat => (violated (sat _ (assigns (get q)).2)).elim⟩

end ClauseSearchRealize

#print axioms ClauseSearchRealize.compileConstant
#print axioms ClauseSearchRealize.compileAffine
#print axioms ClauseSearchRealize.compileNonlinear
