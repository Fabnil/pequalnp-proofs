import VarCost
import Witness

namespace PEqualNP.SparseTriples

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible BitCircuit)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs
open PEqualNP.Outside.L_meta_61135.Scan

variable {v m : Nat} {len : Fin m → Nat}

noncomputable def WireList (C : Circuit) (tap : Triple v len → Fin (v+2+C.size))
    (X : Fin v → Bool) : Finset (Triple v len) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun t => (C.wires (input X)).getD (tap t).val false = true)

theorem mem_wireList {C : Circuit} {tap : Triple v len → Fin (v+2+C.size)}
    {X : Fin v → Bool} {t : Triple v len} :
    t ∈ WireList C tap X ↔ (C.wires (input X)).getD (tap t).val false = true := by
  unfold WireList
  simp only [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_univ, true_and]

def ListCircuit (U : Finset (Fin v)) (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (g : Nat) : Prop :=
  ∃ C, Admissible v g C ∧ ∃ tap : Triple v len → Fin (v+2+C.size),
    ∀ X, Solves U F X (f X) (WireList C tap X)

theorem lists_to_bits {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat}
    (h : ListCircuit U F f g) : BitCircuit f g := by
  obtain ⟨C, ok, tap, hsolves⟩ := h
  refine ⟨C, ok, fun i => tap (cycleTrip F (.inl i) true), fun X i => ?_⟩
  exact Bool.eq_iff_iff.mpr (mem_wireList.symm.trans ((hsolves X).2.2 i).symm)

private def sign (s : Sig v) (b : Bool) : Sig v := if b then s else bnt s

private theorem sign_true (s : Sig v) (b : Bool) (X : Fin v → Bool) :
    sign s b X = true ↔ b = s X := by
  cases b <;> cases hs : s X <;> simp [sign, bnt, hs]

private def signs (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  Set.range (fun i => bnt (raw i)) ∪ Set.range (fun i => bnt (assigned f i))

private def signedBasis (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  basis f ∪ signs f

private theorem signs_plan (f : (Fin v → Bool) → Fin v → Bool) :
    Build (basis f) (signs f) (2*v) := by
  have a := finG (fun i : Fin v => bnt (raw i)) 1
    (fun i => notG (A := basis f) (Or.inl ⟨i,rfl⟩))
  have b := finG (fun i : Fin v => bnt (assigned f i)) 1
    (fun i => notG (A := basis f ∪ Set.range (fun i => bnt (raw i)))
      (Or.inl (Or.inr (Or.inl ⟨i,rfl⟩))))
  exact relax (seq a b) le_rfl le_rfl (by omega)

private theorem raw_sign (f : (Fin v → Bool) → Fin v → Bool) (i : Fin v) (b : Bool) :
    sign (raw i) b ∈ signedBasis f := by
  cases b
  · exact Or.inr (Or.inl ⟨i,rfl⟩)
  · exact Or.inl (Or.inl ⟨i,rfl⟩)

private theorem assigned_sign (f : (Fin v → Bool) → Fin v → Bool) (i : Fin v) (b : Bool) :
    sign (assigned f i) b ∈ signedBasis f := by
  cases b
  · exact Or.inr (Or.inr ⟨i,rfl⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨i,rfl⟩))

private def litSignal (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool)
    (h : Fin m) (j : Fin (len h)) : Sig v := sign (assigned f (F h j).1) (F h j).2

private theorem lit_true (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool)
    (h : Fin m) (j : Fin (len h)) (X : Fin v → Bool) :
    litSignal F f h j X = true ↔ literal F h j (f X (F h j).1) = true := by
  rw [litSignal, sign_true]
  simp [assigned, literal, eq_comm]

private def scans (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  ⋃ h, sparsePrefixes (litSignal F f h)

private def stock (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool) : Set (Sig v) :=
  signedBasis f ∪ scans F f

private theorem scans_plan (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool) :
    Build (signedBasis f) (scans F f) (2 * occurrences len) :=
  sparseScans len (litSignal F f) (fun h j => assigned_sign f (F h j).1 (F h j).2)
    (Or.inl (Or.inr (Or.inr ⟨false,rfl⟩)))

private def pinSignal (f : (Fin v → Bool) → Fin v → Bool)
    (a : Fin v × Bool × Bool) : Sig v :=
  ban (sign (raw a.1) a.2.1) (sign (assigned f a.1) a.2.2)

private def clauseSignal (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool)
    (a : Occurrence len × Bool × Bool) : Sig v :=
  let h := a.1.1
  let j := a.1.2
  let p := prefixSignal (litSignal F f h) j.val
  ban (sign (assigned f (F h j).1) a.2.1) (sign p a.2.2)

private noncomputable def flag {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (t : Triple v len) (X : Fin v → Bool) : Bool :=
  @decide (t ∈ selected F (hs X)) (Classical.propDecidable _)

private theorem flag_true {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (t : Triple v len) (X : Fin v → Bool) :
    flag F hs t X = true ↔ t ∈ selected F (hs X) := by
  unfold flag
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private def flags {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X)) : Set (Sig v) :=
  {s | ∃ t ∈ Board U F, s = flag F hs t}

private theorem cycle_flag {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (s : Slot v len) (y : Bool) :
    flag F hs (cycleTrip F s y) = sign (assigned f (owner F s)) y := by
  funext X
  apply Bool.eq_iff_iff.mpr
  simp only [flag_true, selected_cycle_mem F (hs X), sign_true, assigned]

private theorem pin_flag {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (i : Fin v) (z y : Bool) :
    flag F hs (pinTrip i z y) = pinSignal f (i,z,y) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [flag_true, selected_pin_mem F (hs X)]
  simp only [pinSignal, ban, Bool.and_eq_true, sign_true, raw, assigned]

private theorem clause_flag {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X))
    (h : Fin m) (j a : Fin (len h)) (y : Bool)
    (valid : PEqualNP.Outside.L_meta_61134.Clause.Allowed (fun _ => literal F h j y) j a.val) :
    flag F hs (clauseTrip h j a y) = clauseSignal F f (⟨h,j⟩,y,decide (0 < j.val ∧ a.val = j.val)) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [flag_true, selected_clause_mem F (hs X) h j a y valid]
  have pref : prefixSignal (litSignal F f h) j.val X = true ↔
      ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (f X (F h k).1) = true := by
    simp only [prefix_true, lit_true]
  have prefNeg : bnt (prefixSignal (litSignal F f h) j.val) X = true ↔
      ¬ ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (f X (F h k).1) = true := by
    change (!(prefixSignal (litSignal F f h) j.val X)) = true ↔ _
    rw [Bool.not_eq_true']
    constructor
    · intro falseValue hit
      have trueValue := pref.mpr hit
      rw [falseValue] at trueValue
      contradiction
    · intro miss
      cases value : prefixSignal (litSignal F f h) j.val X with
      | false => rfl
      | true => exact (miss (pref.mp value)).elim
  have assignedBit : sign (assigned f (F h j).1) y X = true ↔ y = f X (F h j).1 :=
    sign_true (assigned f (F h j).1) y X
  have earlier : sign (prefixSignal (litSignal F f h) j.val) true X = true ↔
      ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (f X (F h k).1) = true := pref
  have noEarlier : sign (prefixSignal (litSignal F f h) j.val) false X = true ↔
      ¬ ∃ k : Fin (len h), k.val < j.val ∧ literal F h k (f X (F h k).1) = true := prefNeg
  by_cases stay : 0 < j.val ∧ a.val = j.val
  · have guard : decide (0 < j.val ∧ a.val = j.val) = true := by simp [stay]
    simp only [ite_eq_left stay, clauseSignal, ban, Bool.and_eq_true, assignedBit, guard, earlier]
  · have guard : decide (0 < j.val ∧ a.val = j.val) = false := by simp [stay]
    simp only [ite_eq_right stay, clauseSignal, ban, Bool.and_eq_true, assignedBit, guard, noEarlier]

private theorem flags_plan {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X)) :
    Build (stock F f) (flags F hs) (4 * slots v len) := by
  classical
  let A := stock F f
  have pins : Build A (Set.range (pinSignal f)) (4*v) := by
    refine relax (image_flags (A := A) (pinSignal f) 1 (fun ⟨i,z,y⟩ => ?_)) le_rfl le_rfl ?_
    · exact andG (Or.inl (raw_sign f i z)) (Or.inl (assigned_sign f i y))
    · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      omega
  have clauses : Build A (Set.range (clauseSignal F f)) (4*occurrences len) := by
    refine relax (image_flags (A := A) (clauseSignal F f) 1 (fun ⟨⟨h,j⟩,y,b⟩ => ?_)) le_rfl le_rfl ?_
    · apply andG (Or.inl (assigned_sign f (F h j).1 y))
      apply Or.inr
      apply Set.mem_iUnion.mpr
      refine ⟨h,?_⟩
      cases b
      · exact Or.inr ⟨j,rfl⟩
      · exact Or.inl ⟨j,rfl⟩
    · simp only [Fintype.card_prod, Fintype.card_bool, card_occurrences]
      omega
  have filled := seq pins (relax clauses (C := A ∪ Set.range (pinSignal f))
    Set.subset_union_left le_rfl le_rfl)
  have keep : Build A A 0 := idle le_rfl
  refine relax (seq keep (relax filled (C := A ∪ A) Set.subset_union_left le_rfl le_rfl))
    le_rfl ?_ (by unfold slots; omega)
  rintro _ ⟨t,ht,rfl⟩
  rcases mem_board.mp ht with ⟨s,y,rfl⟩ | ⟨i,z,y,_,rfl⟩ | ⟨h,j,a,y,valid,rfl⟩
  · rw [cycle_flag]
    exact Or.inl (Or.inl (assigned_sign f (owner F s) y))
  · rw [pin_flag]
    exact Or.inr (Or.inl ⟨(i,z,y),rfl⟩)
  · rw [clause_flag F hs h j a y valid]
    exact Or.inr (Or.inr ⟨_,rfl⟩)

private theorem transfer_plan {U : Finset (Fin v)} (F : Formula v m len)
    {f : (Fin v → Bool) → Fin v → Bool} (hs : ∀ X, Satisfies U F X (f X)) :
    Build (basis f) (flags F hs) (6 * slots v len) := by
  have prebuilt := seq (signs_plan f) (scans_plan F f)
  have last := relax (flags_plan F hs)
    (show stock F f ⊆ basis f ∪ (signs f ∪ scans F f) by
      rw [stock, signedBasis, Set.union_assoc]) le_rfl le_rfl
  exact relax (seq prebuilt last) le_rfl Set.subset_union_right (by unfold slots; omega)

theorem bits_to_lists {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat}
    (hs : ∀ X, Satisfies U F X (f X)) (h : BitCircuit f g) :
    ListCircuit U F f (g+6*slots v len) := by
  classical
  obtain ⟨C,ok,tap,he⟩ := h
  have seeded := seed ok tap he
  obtain ⟨cost,hcost,gs,hgs,back,fan,signals⟩ := (transfer_plan F hs).run seeded le_rfl
  let C' : Circuit := ⟨gs,0⟩
  have hsize : C'.size = C.size + cost := hgs
  have ad : Admissible v (g+6*slots v len) C' := by
    have hg := ok.2.2.2
    refine ⟨fan,back,?_,?_⟩
    · change 0 < v+2+C'.size
      omega
    · omega
  have representative (t : Triple v len) : ∃ w : Fin (v+2+C'.size),
      ∀ X, (C'.wires (input X)).getD w.val false = flag F hs t X := by
    by_cases ht : t ∈ Board U F
    · obtain ⟨i,hi,correct⟩ := signals (flag F hs t) (Or.inr ⟨t,ht,rfl⟩)
      exact ⟨⟨i,by omega⟩,correct⟩
    · have constant : constSignal (v:=v) false ∈ basis f := Or.inr (Or.inr ⟨false,rfl⟩)
      obtain ⟨i,hi,correct⟩ := signals _ (Or.inl constant)
      refine ⟨⟨i,by omega⟩,fun X => (correct X).trans ?_⟩
      change false = flag F hs t X
      cases hval : flag F hs t X
      · rfl
      · exact (ht ((selected_solves F (hs X)).1 ((flag_true F hs t X).mp hval))).elim
  choose wires hw using representative
  refine ⟨C',ad,wires,fun X => ?_⟩
  have eq : WireList C' wires X = selected F (hs X) := by
    ext t
    rw [mem_wireList,hw t X,flag_true]
  rw [eq]
  exact selected_solves F (hs X)

end PEqualNP.SparseTriples
