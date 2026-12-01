import TwoEdgeVerifierCut

namespace PEqualNP.ResolutionCover.SliceComparator.FourEdgeVerifierCut

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open TwoEdgeVerifierCut (width State datum leftWitness rightWitness pack pivot)

variable {n a b : ℕ} (U : FiniteVerifier n a) (V : FiniteVerifier n b)

/-- An even edge checks the next state's datum. An odd edge checks the current state's datum. -/
def graph : LayeredCutGraph (width n a b) 4 where
  start := fun _ => true
  finish := fun _ => true
  edge i x y := if i.val % 2 = 0 then U (datum y) (leftWitness x)
    else V (datum x) (rightWitness y)

private theorem no_reach_ge_two (disjoint : VerifiersDisjoint U V)
    {i : Fin 5} (late : 2 ≤ i.val) {x : State n a b} :
    ¬ (graph U V).Reaches i x := by
  rintro ⟨path, _, _, steps⟩
  have yes := steps 0 (by omega)
  have no := steps 1 (by omega)
  change U (datum (path 1)) (leftWitness (path 0)) = true at yes
  change V (datum (path 1)) (rightWitness (path 2)) = true at no
  exact disjoint _ _ _ yes no

private theorem no_finish_le_two (disjoint : VerifiersDisjoint U V)
    {i : Fin 5} (early : i.val ≤ 2) {x : State n a b} :
    ¬ (graph U V).ReachesFinish i x := by
  rintro ⟨path, _, _, steps⟩
  have yes := steps 2 (by omega)
  have no := steps 3 (by omega)
  change U (datum (path 3)) (leftWitness (path 2)) = true at yes
  change V (datum (path 3)) (rightWitness (path 4)) = true at no
  exact disjoint _ _ _ yes no

theorem safe_iff_disjoint : ¬ (graph U V).HasFullPath ↔ VerifiersDisjoint U V := by
  constructor
  · intro safe x u v yes no
    refine safe ⟨fun _ => pack x u v, ⟨rfl, rfl, ?_⟩⟩
    intro i
    simp [graph, yes, no]
  · rintro disjoint ⟨path, valid⟩
    exact no_reach_ge_two U V disjoint (i := 2) (by decide)
      ⟨path, valid.starts, rfl, fun j _ => valid.edges j⟩

def layerSeparator (i : Fin 5) (_ : State n a b) : Bool := decide (i.val < 2)

theorem layerSeparator_valid (disjoint : VerifiersDisjoint U V) (i : Fin 5) :
    (∀ x, (graph U V).Reaches i x → layerSeparator i x = true) ∧
      ∀ x, (graph U V).ReachesFinish i x → layerSeparator i x = false := by
  constructor
  · intro x reaches
    apply decide_eq_true
    exact Nat.lt_of_not_ge (fun late => no_reach_ge_two U V disjoint late reaches)
  · intro x reaches
    apply decide_eq_false
    intro early
    exact no_finish_le_two U V disjoint (by omega) reaches

theorem cb_layerSeparator (i : Fin 5) :
    Cb (Fin (width n a b)) 1 (layerSeparator i) := Cb.const _

def cutOfSeparator (d : LayeredWord n → Bool) (i : Fin 5) (x : State n a b) : Bool :=
  match i.val with
  | 0 => true
  | 1 => d (datum x)
  | 3 => d (datum x)
  | _ => false

theorem cutOfSeparator_valid {d : LayeredWord n → Bool} (separates : VerifierSeparator U V d) :
    LayeredGraphCut (graph U V) (cutOfSeparator d) := by
  constructor
  · intro x _
    rfl
  · intro x _
    rfl
  · intro i x y passed
    fin_cases i
    · change true ≤ d (datum y)
      exact Bool.le_iff_imp.mpr fun _ => separates.1 _ _ passed
    · change d (datum x) ≤ false
      rw [separates.2 _ _ passed]
    · exact Bool.false_le _
    · change d (datum x) ≤ false
      rw [separates.2 _ _ passed]

/-- One of the two intermediate cut labels is an exact verifier separator. -/
theorem separator_of_cut {c : Fin 5 → State n a b → Bool}
    (cut : LayeredGraphCut (graph U V) c) :
    VerifierSeparator U V (fun x => c 1 (pivot a b x)) ∨
      VerifierSeparator U V (fun x => c 3 (pivot a b x)) := by
  have acceptsOne (x : LayeredWord n) (u : LayeredWord a) (yes : U x u = true) :
      c 1 (pivot a b x) = true := by
    let lo := pack x u (fun _ : Fin b => false)
    have tested : (graph U V).edge 0 lo (pivot a b x) = true := by
      change U (datum (pivot a b x)) (leftWitness lo) = true
      simpa [lo] using yes
    exact Bool.le_iff_imp.mp (cut.step 0 tested) (cut.accepts lo rfl)
  have rejectsThree (x : LayeredWord n) (v : LayeredWord b) (no : V x v = true) :
      c 3 (pivot a b x) = false := by
    let hi := pack x (fun _ : Fin a => false) v
    have tested : (graph U V).edge 3 (pivot a b x) hi = true := by
      change V (datum (pivot a b x)) (rightWitness hi) = true
      simpa [hi] using no
    apply Bool.eq_false_of_not_eq_true
    intro accepted
    have beyond := Bool.le_iff_imp.mp (cut.step 3 tested) accepted
    exact Bool.false_ne_true ((cut.rejects hi rfl).symm.trans beyond)
  have through (x y : LayeredWord n) (u : LayeredWord a) (v : LayeredWord b)
      (yes : U y u = true) (no : V x v = true) :
      c 1 (pivot a b x) ≤ c 3 (pivot a b y) := by
    let mid := pack x u v
    have incoming : (graph U V).edge 1 (pivot a b x) mid = true := by
      change V (datum (pivot a b x)) (rightWitness mid) = true
      simpa [mid] using no
    have outgoing : (graph U V).edge 2 mid (pivot a b y) = true := by
      change U (datum (pivot a b y)) (leftWitness mid) = true
      simpa [mid] using yes
    exact le_trans (cut.step 1 incoming) (cut.step 2 outgoing)
  classical
  by_cases rejectsOne : ∀ x v, V x v = true → c 1 (pivot a b x) = false
  · exact Or.inl ⟨acceptsOne, rejectsOne⟩
  · have witness : ∃ x v, V x v = true ∧ c 1 (pivot a b x) = true := by
      by_contra absent
      apply rejectsOne
      intro x v no
      exact Bool.eq_false_of_not_eq_true (fun selected => absent ⟨x, v, no, selected⟩)
    obtain ⟨x, v, no, selected⟩ := witness
    exact Or.inr ⟨fun y u yes => Bool.le_iff_imp.mp (through x y u v yes no) selected,
      rejectsThree⟩

theorem cb_cutOfSeparator {g : ℕ} {d : LayeredWord n → Bool} (source : Cb (Fin n) g d)
    (i : Fin 5) : Cb (Fin (width n a b)) (max g 1) (cutOfSeparator d i) := by
  have test := (Cmp.sel (fun j : Fin n => j.castAdd (a+b)) source).mono (le_max_left g 1)
  have cst (bit : Bool) := (Cb.const (ι := Fin (width n a b)) bit).mono (le_max_right g 1)
  fin_cases i
  · exact cst true
  · exact test
  · exact cst false
  · exact test
  · exact cst false

theorem compiled_separator_into_cut {g : ℕ} {d : LayeredWord n → Bool}
    (separates : VerifierSeparator U V d) (source : Cb (Fin n) g d) :
    ∃ c, LayeredGraphCut (graph U V) c ∧ ∀ i, Cb (Fin (width n a b)) (max g 1) (c i) :=
  ⟨cutOfSeparator d, cutOfSeparator_valid U V separates, cb_cutOfSeparator source⟩

theorem compiled_cut_into_separator {g : ℕ} {c : Fin 5 → State n a b → Bool}
    (cut : LayeredGraphCut (graph U V) c)
    (atOne : Cb (Fin (width n a b)) g (c 1)) (atThree : Cb (Fin (width n a b)) g (c 3)) :
    ∃ d, VerifierSeparator U V d ∧ Cb (Fin n) (g+1) d := by
  rcases separator_of_cut U V cut with first | last
  · exact ⟨_, first, TwoEdgeVerifierCut.cb_separatorOfCut (c := fun _ => c 1) atOne⟩
  · exact ⟨_, last, TwoEdgeVerifierCut.cb_separatorOfCut (c := fun _ => c 3) atThree⟩

theorem cb_graph_start : Cb (Fin (width n a b)) 1 (graph U V).start := Cb.const true

theorem cb_graph_finish : Cb (Fin (width n a b)) 1 (graph U V).finish := Cb.const true

theorem cb_graph_edge {g h : ℕ}
    (left : Cb (Fin n ⊕ Fin a) g (verifierCircuit U))
    (right : Cb (Fin n ⊕ Fin b) h (verifierCircuit V)) (i : Fin 4) :
    Cb (Fin (width n a b) ⊕ Fin (width n a b)) (max g h)
      (fun X => (graph U V).edge i (X ∘ Sum.inl) (X ∘ Sum.inr)) := by
  let leftPorts : Fin n ⊕ Fin a → Fin (width n a b) ⊕ Fin (width n a b) :=
    Sum.elim (fun j => .inr (j.castAdd (a+b))) (fun j => .inl ((j.castAdd b).natAdd n))
  let rightPorts : Fin n ⊕ Fin b → Fin (width n a b) ⊕ Fin (width n a b) :=
    Sum.elim (fun j => .inl (j.castAdd (a+b))) (fun j => .inr ((j.natAdd a).natAdd n))
  have first : Cb (Fin (width n a b) ⊕ Fin (width n a b)) g
      (fun X => U (datum (X ∘ Sum.inr)) (leftWitness (X ∘ Sum.inl))) :=
    Cmp.sel leftPorts left
  have second : Cb (Fin (width n a b) ⊕ Fin (width n a b)) h
      (fun X => V (datum (X ∘ Sum.inl)) (rightWitness (X ∘ Sum.inr))) :=
    Cmp.sel rightPorts right
  by_cases even : i.val % 2 = 0
  · simpa [graph, even] using first.mono (le_max_left g h)
  · simpa [graph, even] using second.mono (le_max_right g h)

end PEqualNP.ResolutionCover.SliceComparator.FourEdgeVerifierCut
