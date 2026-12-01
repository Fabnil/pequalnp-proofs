import CbEssentialSupport
import CutInterfaceAbstraction
import VerifierPairBounds

namespace PEqualNP.ResolutionCover.SliceComparator.MonotoneHornCut

open PEqualNP.Outside.L_lib_823 (Cb Cmp)
open CutInterfaceAbstraction (Supported)

variable {n k : ℕ}

abbrev State (n k : ℕ) := LayeredWord (n+k)

def datum (X : State n k) : LayeredWord n := fun i => X (i.castAdd k)

def witness (X : State n k) : LayeredWord k := fun i => X (i.natAdd n)

def pack (x : LayeredWord n) (z : LayeredWord k) : State n k := Fin.addCases x z

@[simp] theorem datum_pack (x : LayeredWord n) (z : LayeredWord k) :
    datum (pack x z) = x := by
  funext i
  simp only [datum,pack,Fin.addCases_left]

@[simp] theorem witness_pack (x : LayeredWord n) (z : LayeredWord k) :
    witness (pack x z) = z := by
  funext i
  simp only [witness,pack,Fin.addCases_right]

abbrev ones (n : ℕ) : LayeredWord n := fun _ => true

def graph (V : FiniteVerifier n k) : LayeredCutGraph (n+k) 2 where
  start := fun _ => true
  finish := fun _ => true
  edge i X Y := if i = 0 then decide (datum Y = ones n) else V (datum X) (witness Y)

variable (V : FiniteVerifier n k) (f : LayeredWord n → Bool)

/-- The projected negative inputs are precisely the false inputs of f. -/
def ProjectsFalse : Prop := ∀ x, (∃ z, V x z = true) ↔ f x = false

@[simp] theorem edge_zero_iff (X Y : State n k) :
    (graph V).edge 0 X Y = true ↔ datum Y = ones n := by
  simp [graph]

@[simp] theorem edge_one_iff (X Y : State n k) :
    (graph V).edge 1 X Y = true ↔ V (datum X) (witness Y) = true := by
  simp [graph, show (1 : Fin 2) ≠ 0 by decide]

theorem safe_iff (proj : ProjectsFalse V f) :
    ¬ (graph V).HasFullPath ↔ f (ones n) = true := by
  constructor
  · intro safe
    apply Bool.eq_true_of_not_eq_false
    intro no
    obtain ⟨z,hz⟩ := (proj (ones n)).mpr no
    let p := pack (ones n) (fun _ : Fin k => false)
    let q := pack (ones n) z
    let path : Fin 3 → State n k := ![p,p,q]
    refine safe ⟨path,⟨rfl,rfl,?_⟩⟩
    intro i
    fin_cases i
    · change (graph V).edge 0 p p = true
      exact (edge_zero_iff V _ _).mpr (datum_pack _ _)
    · change (graph V).edge 1 p q = true
      apply (edge_one_iff V _ _).mpr
      simpa [p,q] using hz
  · rintro yes ⟨path,valid⟩
    have first : datum (path 1) = ones n := (edge_zero_iff V _ _).mp (valid.edges 0)
    have last : V (datum (path 1)) (witness (path 2)) = true :=
      (edge_one_iff V _ _).mp (valid.edges 1)
    rw [first] at last
    exact Bool.false_ne_true (yes.symm.trans ((proj (ones n)).mp ⟨_,last⟩)).symm

def characteristic (A : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ A)

def selected (A : Finset (Fin n)) (x : LayeredWord n) : Bool :=
  decide (∀ i ∈ A, x i = true)

private theorem selected_one (A : Finset (Fin n)) : selected A (ones n) = true := by
  simp [selected]

private theorem selected_below (A : Finset (Fin n)) {x : LayeredWord n}
    (yes : selected A x = true) : characteristic A ≤ x := by
  intro j
  apply Bool.le_iff_imp.mpr
  intro hj
  exact (of_decide_eq_true yes) j (of_decide_eq_true hj)

private theorem selected_support (A : Finset (Fin n)) {X Y : LayeredWord n}
    (agrees : ∀ i ∈ A, X i = Y i) : selected A X = selected A Y := by
  apply Bool.eq_iff_iff.mpr
  simp only [selected,decide_eq_true_eq]
  constructor
  · intro all i hi
    exact (agrees i hi).symm.trans (all i hi)
  · intro all i hi
    exact (agrees i hi).trans (all i hi)

private theorem cb_selected_nonempty {A : Finset (Fin n)} (nonempty : A.Nonempty) :
    Cb (Fin n) (A.card-1) (selected A) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty nonempty).elim
  | @insert i A fresh ih =>
    by_cases prior : A.Nonempty
    · have cap : 0+(A.card-1)+1 ≤ (insert i A).card-1 := by
        rw [Finset.card_insert_of_notMem fresh]
        have yes := Finset.card_pos.mpr prior
        omega
      apply (((Cb.var i).and (ih prior)).mono cap).congr
      intro x
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, selected, decide_eq_true_eq, Finset.mem_insert]
      constructor
      · rintro ⟨first,rest⟩ j (rfl | h)
        · exact first
        · exact rest j h
      · intro all
        exact ⟨all i (Or.inl rfl),fun _ h => all _ (Or.inr h)⟩
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp prior
      simpa only [Finset.insert_empty, Finset.card_singleton, Nat.sub_self] using
        (Cb.var (ι := Fin n) i).congr (fun x => Bool.eq_iff_iff.mpr (by simp [selected]))

theorem cb_selected (A : Finset (Fin n)) :
    Cb (Fin n) (max 1 (A.card-1)) (selected A) := by
  by_cases yes : A.Nonempty
  · exact (cb_selected_nonempty yes).mono (le_max_right _ _)
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp yes
    exact ((Cb.const true).mono (le_max_left _ _)).congr (fun x => by simp [selected])

private def cutOf (A : Finset (Fin n)) (i : Fin 3) (X : State n k) : Bool :=
  if i = 0 then true else if i = 1 then selected A (datum X) else false

private theorem cutOf_valid (proj : ProjectsFalse V f) (mono : Monotone f)
    {A : Finset (Fin n)} (satisfies : f (characteristic A) = true) :
    LayeredGraphCut (graph V) (cutOf A) := by
  constructor
  · intro X _
    rfl
  · intro X _
    rfl
  · intro i X Y edge
    fin_cases i
    · change true ≤ selected A (datum Y)
      rw [(edge_zero_iff V _ _).mp edge,selected_one]
    · change selected A (datum X) ≤ false
      apply Bool.le_iff_imp.mpr
      intro yes
      have accept := Bool.le_iff_imp.mp (mono (selected_below A yes)) satisfies
      have reject := (proj (datum X)).mp ⟨witness Y,(edge_one_iff V _ _).mp edge⟩
      rw [reject] at accept
      exact accept

private theorem cb_cutOf {s : ℕ} (pos : 1 ≤ s) {A : Finset (Fin n)}
    (cap : A.card ≤ s+1) (i : Fin 3) : Cb (Fin (n+k)) s (cutOf A i) := by
  fin_cases i
  · exact (Cb.const true).mono pos
  · exact (Cmp.sel (fun j : Fin n => j.castAdd k) (cb_selected A)).mono (by omega)
  · exact (Cb.const false).mono pos

private def rawSupport (S : Finset (Fin (n+k))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.castAdd k ∈ S)

private theorem rawSupport_card (S : Finset (Fin (n+k))) :
    (rawSupport S).card ≤ S.card :=
  Finset.card_le_card_of_injOn (fun i : Fin n => i.castAdd k)
    (fun _ hi => (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ e => Fin.ext (congrArg (fun i : Fin (n+k) => i.val) e))

private theorem restrict_agrees (S : Finset (Fin (n+k))) :
    ∀ i ∈ S, pack (characteristic (rawSupport S)) (fun _ : Fin k => false) i =
      pack (ones n) (fun _ : Fin k => false) i := by
  intro i hi
  induction i using Fin.addCases with
  | left j => simp [pack,characteristic,rawSupport,hi]
  | right j => simp [pack]

theorem witness_of_supported_cut (proj : ProjectsFalse V f)
    {c : Fin 3 → State n k → Bool} (valid : LayeredGraphCut (graph V) c)
    {S : Finset (Fin (n+k))}
    (depends : ∀ X Y, (∀ i ∈ S, X i = Y i) → c 1 X = c 1 Y) :
    ∃ A : Finset (Fin n), A.card ≤ S.card ∧ f (characteristic A) = true := by
  refine ⟨rawSupport S,rawSupport_card S,?_⟩
  apply Bool.eq_true_of_not_eq_false
  intro falseAt
  obtain ⟨z,hz⟩ := (proj (characteristic (rawSupport S))).mpr falseAt
  let P := pack (ones n) (fun _ : Fin k => false)
  let Q := pack (characteristic (rawSupport S)) (fun _ : Fin k => false)
  let R := pack (ones n) z
  have edge0 : (graph V).edge 0 P P = true := by simp [P]
  have edge1 : (graph V).edge 1 Q R = true := by simp [Q,R,hz]
  have yes := (Bool.le_iff_imp.mp (valid.step 0 edge0)) (valid.accepts P rfl)
  have equal := depends Q P (restrict_agrees S)
  have finishes := (Bool.le_iff_imp.mp (valid.step 1 edge1)) (equal.trans yes)
  exact Bool.false_ne_true (finishes.symm.trans (valid.rejects R rfl)).symm

theorem support_budget_iff (proj : ProjectsFalse V f) (mono : Monotone f) (s : ℕ) :
    (∃ c : Fin 3 → State n k → Bool, ∃ S : Fin 3 → Finset (Fin (n+k)),
      LayeredGraphCut (graph V) c ∧ Supported S c ∧ (∀ i, (S i).card ≤ s)) ↔
      ∃ A : Finset (Fin n), A.card ≤ s ∧ f (characteristic A) = true := by
  constructor
  · rintro ⟨c, S, valid, depends, size⟩
    obtain ⟨A, small, works⟩ := witness_of_supported_cut V f proj valid (depends 1)
    exact ⟨A,small.trans (size 1),works⟩
  · rintro ⟨A, size, works⟩
    let I : Fin n ↪ Fin (n+k) :=
      ⟨fun i => i.castAdd k, fun _ _ e => Fin.ext (congrArg (fun i : Fin (n+k) => i.val) e)⟩
    let S : Fin 3 → Finset (Fin (n+k)) := fun i => if i = 1 then A.map I else ∅
    refine ⟨cutOf A,S,cutOf_valid V f proj mono works, ?_,?_⟩
    · intro i X Y agrees
      fin_cases i
      · rfl
      · apply selected_support A
        intro j hj
        exact agrees (I j) (by simp [S,hj])
      · rfl
    · intro i
      by_cases same : i = 1 <;> simp [S,same,size]

theorem compiled_cut_iff (proj : ProjectsFalse V f) (mono : Monotone f)
    {s : ℕ} (pos : 1 ≤ s) :
    (∃ c : Fin 3 → State n k → Bool, LayeredGraphCut (graph V) c ∧ ∀ i, Cb (Fin (n+k)) s (c i)) ↔
      ∃ A : Finset (Fin n), A.card ≤ s+1 ∧ f (characteristic A) = true := by
  constructor
  · rintro ⟨c,valid,cb⟩
    obtain ⟨S, size, depends⟩ := cb_essential_support (cb 1)
    obtain ⟨A, small, works⟩ := witness_of_supported_cut V f proj valid depends
    exact ⟨A,small.trans size,works⟩
  · rintro ⟨A, size, works⟩
    exact ⟨cutOf A,cutOf_valid V f proj mono works,cb_cutOf pos size⟩

end PEqualNP.ResolutionCover.SliceComparator.MonotoneHornCut
