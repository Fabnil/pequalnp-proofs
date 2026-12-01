import VerifierPairBounds

namespace PEqualNP.ResolutionCover.SliceComparator.TwoEdgeVerifierCut

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {n a b : ℕ}

abbrev width (n a b : ℕ) := n+(a+b)

abbrev State (n a b : ℕ) := LayeredWord (width n a b)

def datum (x : State n a b) : LayeredWord n := fun i => x (i.castAdd (a+b))

def leftWitness (x : State n a b) : LayeredWord a := fun i => x ((i.castAdd b).natAdd n)

def rightWitness (x : State n a b) : LayeredWord b := fun i => x ((i.natAdd a).natAdd n)

def pack (x : LayeredWord n) (u : LayeredWord a) (v : LayeredWord b) : State n a b :=
  Fin.addCases x (Fin.addCases u v)

@[simp] theorem datum_pack (x : LayeredWord n) (u : LayeredWord a) (v : LayeredWord b) :
    datum (pack x u v) = x := by
  funext i
  simp only [datum, pack, Fin.addCases_left]

@[simp] theorem leftWitness_pack (x : LayeredWord n) (u : LayeredWord a) (v : LayeredWord b) :
    leftWitness (pack x u v) = u := by
  funext i
  simp only [leftWitness, pack, Fin.addCases_right, Fin.addCases_left]

@[simp] theorem rightWitness_pack (x : LayeredWord n) (u : LayeredWord a) (v : LayeredWord b) :
    rightWitness (pack x u v) = v := by
  funext i
  simp only [rightWitness, pack, Fin.addCases_right]

def pivot (a b : ℕ) (x : LayeredWord n) : State n a b := pack x (fun _ => false) (fun _ => false)

@[simp] theorem datum_pivot (x : LayeredWord n) : datum (pivot a b x) = x := datum_pack _ _ _

/-- Each edge checks the witness held at its outer endpoint and preserves
only the public datum. The middle witness slots are free. -/
def graph (U : FiniteVerifier n a) (V : FiniteVerifier n b) : LayeredCutGraph (width n a b) 2 where
  start := fun _ => true
  finish := fun _ => true
  edge i x y :=
    (if i = 0 then U (datum x) (leftWitness x) else V (datum y) (rightWitness y)) &&
      decide (datum x = datum y)

theorem edge_zero_true_iff (U : FiniteVerifier n a) (V : FiniteVerifier n b) (x y : State n a b) :
    (graph U V).edge 0 x y = true ↔ U (datum x) (leftWitness x) = true ∧ datum x = datum y := by
  simp [graph]

theorem edge_one_true_iff (U : FiniteVerifier n a) (V : FiniteVerifier n b) (x y : State n a b) :
    (graph U V).edge 1 x y = true ↔ V (datum y) (rightWitness y) = true ∧ datum x = datum y := by
  simp [graph, show (1 : Fin 2) ≠ 0 by decide]

variable (U : FiniteVerifier n a) (V : FiniteVerifier n b)

theorem safe_iff_disjoint : ¬ (graph U V).HasFullPath ↔ VerifiersDisjoint U V := by
  constructor
  · intro safe x u v yes no
    let lo := pack x u (fun _ : Fin b => false)
    let hi := pack x (fun _ : Fin a => false) v
    let path : Fin 3 → State n a b := ![lo, pivot a b x, hi]
    have first : (graph U V).edge 0 lo (pivot a b x) = true :=
      (edge_zero_true_iff U V _ _).mpr (by simpa [lo] using yes)
    have second : (graph U V).edge 1 (pivot a b x) hi = true :=
      (edge_one_true_iff U V _ _).mpr (by simpa [hi] using no)
    refine safe ⟨path,⟨rfl,rfl,?_⟩⟩
    intro i
    fin_cases i
    · exact first
    · exact second
  · rintro separate ⟨path,valid⟩
    obtain ⟨yes,eq0⟩ := (edge_zero_true_iff U V _ _).mp (valid.edges 0)
    obtain ⟨no,eq1⟩ := (edge_one_true_iff U V _ _).mp (valid.edges 1)
    have same : datum (path 0) = datum (path 2) := eq0.trans eq1
    exact separate (datum (path 0)) (leftWitness (path 0)) (rightWitness (path 2)) yes
      (by rw [same]; exact no)

def cutOfSeparator (d : LayeredWord n → Bool) (i : Fin 3) (x : State n a b) : Bool :=
  match i.val with
  | 0 => true
  | 1 => d (datum x)
  | _ => false

def separatorOfCut (c : Fin 3 → State n a b → Bool) (x : LayeredWord n) : Bool :=
  c 1 (pivot a b x)

theorem cutOfSeparator_valid {d : LayeredWord n → Bool} (separates : VerifierSeparator U V d) :
    LayeredGraphCut (graph U V) (cutOfSeparator d) := by
  constructor
  · intro x _
    rfl
  · intro x _
    rfl
  · intro i x y passed
    fin_cases i
    · obtain ⟨accept,equal⟩ := (edge_zero_true_iff U V _ _).mp passed
      apply Bool.le_iff_imp.mpr
      intro _
      change d (datum y) = true
      rw [← equal]
      exact separates.1 _ _ accept
    · obtain ⟨reject,equal⟩ := (edge_one_true_iff U V _ _).mp passed
      change d (datum x) ≤ false
      rw [equal, separates.2 _ _ reject]

theorem separatorOfCut_valid {c : Fin 3 → State n a b → Bool} (cut : LayeredGraphCut (graph U V) c) :
    VerifierSeparator U V (separatorOfCut c) := by
  constructor
  · intro x u accept
    let lo := pack x u (fun _ : Fin b => false)
    have passed : (graph U V).edge 0 lo (pivot a b x) = true :=
      (edge_zero_true_iff U V _ _).mpr (by simpa [lo] using accept)
    exact (Bool.le_iff_imp.mp (cut.step 0 passed)) (cut.accepts lo rfl)
  · intro x v reject
    let hi := pack x (fun _ : Fin a => false) v
    have passed : (graph U V).edge 1 (pivot a b x) hi = true :=
      (edge_one_true_iff U V _ _).mpr (by simpa [hi] using reject)
    apply Bool.eq_false_of_not_eq_true
    intro accepted
    have beyond := (Bool.le_iff_imp.mp (cut.step 1 passed)) accepted
    exact Bool.false_ne_true ((cut.rejects hi rfl).symm.trans beyond)

theorem exists_cut_iff_separator :
    (∃ c, LayeredGraphCut (graph U V) c) ↔ ∃ d, VerifierSeparator U V d := by
  constructor
  · rintro ⟨c,cut⟩
    exact ⟨separatorOfCut c, separatorOfCut_valid U V cut⟩
  · rintro ⟨d,separates⟩
    exact ⟨cutOfSeparator d, cutOfSeparator_valid U V separates⟩

theorem cb_cutOfSeparator {g : ℕ} {d : LayeredWord n → Bool} (source : Cb (Fin n) g d) (i : Fin 3) :
    Cb (Fin (width n a b)) (max g 1) (cutOfSeparator d i) := by
  fin_cases i
  · exact (Cb.const true).mono (le_max_right g 1)
  · exact (Cmp.sel (fun j : Fin n => j.castAdd (a+b)) source).mono (le_max_left g 1)
  · exact (Cb.const false).mono (le_max_right g 1)

private def pivotWires (n a b : ℕ) : Fin (width n a b) → Fin n ⊕ Unit :=
  Fin.addCases Sum.inl (fun _ => Sum.inr ())

private theorem cmp_pivot (n a b : ℕ) : Cmp (Fin n) (Fin (width n a b)) 1 (pivot a b) := by
  have seeds := (Cmp.wire (fun i : Fin n => i)).pair (Cb.const (ι:=Fin n) false)
  apply (seeds.comp (Cmp.wire (pivotWires n a b))).congr
  intro x i
  induction i using Fin.addCases with
  | left j => simp [pivot, pack, pivotWires]
  | right j =>
      simp only [pivot, pack, pivotWires, Fin.addCases_right, Sum.elim_inr]
      induction j using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right]

theorem cb_separatorOfCut {g : ℕ} {c : Fin 3 → State n a b → Bool}
    (source : Cb (Fin (width n a b)) g (c 1)) : Cb (Fin n) (g+1) (separatorOfCut c) :=
  (Cb.comp (cmp_pivot n a b) source).mono (by omega)

theorem compiled_separator_into_cut {g : ℕ} {d : LayeredWord n → Bool}
    (separates : VerifierSeparator U V d) (source : Cb (Fin n) g d) :
    ∃ c, LayeredGraphCut (graph U V) c ∧ ∀ i, Cb (Fin (width n a b)) (max g 1) (c i) :=
  ⟨cutOfSeparator d, cutOfSeparator_valid U V separates, cb_cutOfSeparator source⟩

theorem compiled_cut_into_separator {g : ℕ} {c : Fin 3 → State n a b → Bool}
    (cut : LayeredGraphCut (graph U V) c) (source : Cb (Fin (width n a b)) g (c 1)) :
    ∃ d, VerifierSeparator U V d ∧ Cb (Fin n) (g+1) d :=
  ⟨separatorOfCut c, separatorOfCut_valid U V cut, cb_separatorOfCut source⟩

private abbrev EdgePorts (n a b : ℕ) := Fin (width n a b) ⊕ Fin (width n a b)

private theorem cb_datum_eq (n a b : ℕ) :
    Cb (EdgePorts n a b) (6*n+1)
      (fun X => decide (datum (X ∘ Sum.inl) = datum (X ∘ Sum.inr))) := by
  let eqBit (j : Fin n) (X : EdgePorts n a b → Bool) :=
    !(xor (X (.inl (j.castAdd (a+b)))) (X (.inr (j.castAdd (a+b)))))
  have each (j : Fin n) : Cb (EdgePorts n a b) 5 (eqBit j) :=
    ((Cb.var (ι:=EdgePorts n a b) (.inl (j.castAdd (a+b)))).xor
      (Cb.var (.inr (j.castAdd (a+b))))).not
  have all := Cb.bigAnd each
  rw [Fintype.card_fin] at all
  apply (all.mono (S':=6*n+1) (by omega)).congr
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [funext_iff]
  have test (x y : Bool) : (!(xor x y)) = true ↔ x = y := by cases x <;> cases y <;> decide
  simp only [eqBit, test, datum, Function.comp_apply]

theorem cb_graph_start : Cb (Fin (width n a b)) 1 (graph U V).start := Cb.const true

theorem cb_graph_finish : Cb (Fin (width n a b)) 1 (graph U V).finish := Cb.const true

def edgeBudget (n g h : ℕ) : ℕ := max g h+6*n+2

theorem cb_graph_edge {g h : ℕ}
    (left : Cb (Fin n ⊕ Fin a) g (verifierCircuit U))
    (right : Cb (Fin n ⊕ Fin b) h (verifierCircuit V)) (i : Fin 2) :
    Cb (EdgePorts n a b) (edgeBudget n g h)
      (fun X => (graph U V).edge i (X ∘ Sum.inl) (X ∘ Sum.inr)) := by
  let leftPorts : Fin n ⊕ Fin a → EdgePorts n a b :=
    Sum.elim (fun j => .inl (j.castAdd (a+b))) (fun j => .inl ((j.castAdd b).natAdd n))
  let rightPorts : Fin n ⊕ Fin b → EdgePorts n a b :=
    Sum.elim (fun j => .inr (j.castAdd (a+b))) (fun j => .inr ((j.natAdd a).natAdd n))
  have first : Cb (EdgePorts n a b) g
      (fun X => U (datum (X ∘ Sum.inl)) (leftWitness (X ∘ Sum.inl))) := Cmp.sel leftPorts left
  have second : Cb (EdgePorts n a b) h
      (fun X => V (datum (X ∘ Sum.inr)) (rightWitness (X ∘ Sum.inr))) := Cmp.sel rightPorts right
  have equal := cb_datum_eq n a b
  fin_cases i
  · exact ((first.and equal).mono (S':=edgeBudget n g h) (by unfold edgeBudget; omega)).congr
      (fun X => by simp [graph])
  · exact ((second.and equal).mono (S':=edgeBudget n g h) (by unfold edgeBudget; omega)).congr
      (fun X => by simp [graph, show (1 : Fin 2) ≠ 0 by decide])

end PEqualNP.ResolutionCover.SliceComparator.TwoEdgeVerifierCut
