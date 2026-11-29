import PackedDegree
import DegreeTransfer

namespace PEqualNP.SparseDegree

open PEqualNP.SparseTriples
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible BitCircuit)
open PEqualNP.Outside.L_meta_61135.Compiler (input)
open PEqualNP.Outside.L_meta_61135.Inputs (wire_prefix)
open PEqualNP.Outside.L_meta_61142_aux

variable {v m : Nat} {len : Fin m → Nat}

abbrev DegreeRow (U : Finset (Fin v)) (F : Formula v m len) :=
  {t : Fin 3 → Nat // t ∈ degreeBoard U F}

def DegreeListCircuit (U : Finset (Fin v)) (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (g : Nat) : Prop :=
  ∃ C : Circuit, Admissible v g C ∧ ∃ tap : DegreeRow U F → Fin (v+2+C.size),
    ∀ X, ∃ W : Finset (Fin 3 → Nat), DegreeSolves U F X (f X) W ∧ ∀ t : DegreeRow U F,
      (C.wires (input X)).getD (tap t).val false = true ↔ t.val ∈ W

theorem degree_circuit_mono {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g g' : Nat} (le : g ≤ g')
    (fit : DegreeListCircuit U F f g) : DegreeListCircuit U F f g' := by
  obtain ⟨C,⟨fan,back,out,size⟩,tap,eval⟩ := fit
  exact ⟨C,⟨fan,back,out,size.trans le⟩,tap,eval⟩

theorem degree_to_bits {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat} (fit : DegreeListCircuit U F f g) :
    BitCircuit f g := by
  obtain ⟨C,ok,tap,eval⟩ := fit
  refine ⟨C,ok,fun i => tap ⟨readTrip U F i,readTrip_mem U F i⟩,fun X i => ?_⟩
  obtain ⟨W,sol,hw⟩ := eval X
  apply Bool.eq_iff_iff.mpr
  exact (hw ⟨readTrip U F i,readTrip_mem U F i⟩).trans (sol.2.2 i).symm

theorem lists_to_degree {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat} (fit : ListCircuit U F f g) :
    DegreeListCircuit U F f (g + 6*count U F) := by
  classical
  obtain ⟨C,ok,tap,eval⟩ := fit
  let S (X : Fin v → Bool) := toIndex U F (WireList C tap X)
  have fS : FlagCircuit S g := by
    refine ⟨C,ok,fun r => tap (enum U F r).val,fun X r => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [pick_true]
    change _ ↔ r ∈ toIndex U F (WireList C tap X)
    rw [mem_toIndex,mem_wireList]
  obtain ⟨C',ok',tap',eval'⟩ := lift_flags (E U F) S fS
  refine ⟨C',ok',fun t => tap' t.val,fun X => ?_⟩
  refine ⟨lifted (E U F) S X, ?_, fun t => ?_⟩
  · exact lift_solves U F (eval X)
  · rw [eval' X]
    exact pick_true _ _ _

private theorem diagonal_mem {U : Finset (Fin v)} {F : Formula v m len}
    (r : Fin (count U F)) : extF (width v len) (count U F) r ∈ degreeBoard U F :=
  (mem_BF_iff (width v len) (count U F) (E U F) _).mpr (Or.inl ⟨r,rfl⟩)

theorem degree_to_lists {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat} (fit : DegreeListCircuit U F f g) :
    ListCircuit U F f g := by
  classical
  obtain ⟨C,ok,tap,eval⟩ := fit
  let backtap (t : Triple v len) : Fin (v+2+C.size) :=
    if ht : t ∈ Board U F then
      let r := (enum U F).symm ⟨t,ht⟩
      tap ⟨extF (width v len) (count U F) r, diagonal_mem r⟩
    else ⟨v,by omega⟩
  refine ⟨C,ok,backtap,fun X => ?_⟩
  obtain ⟨W,sol,hw⟩ := eval X
  obtain ⟨W',oldSol,eqW⟩ := recover_degree_solves U F sol
  have equal : WireList C backtap X = W' := by
    ext t
    rw [mem_wireList]
    by_cases ht : t ∈ Board U F
    · let r := (enum U F).symm ⟨t,ht⟩
      have read := hw ⟨extF (width v len) (count U F) r,diagonal_mem r⟩
      rw [eqW, (lift_subset_and_ext (width v len) (count U F) (E U F) _).2 r,
        mem_toIndex] at read
      have hr : (enum U F r).val = t := congrArg Subtype.val ((enum U F).apply_symm_apply ⟨t,ht⟩)
      rw [hr] at read
      simpa [backtap, ht, r] using read
    · have no : t ∉ W' := fun mem => ht (oldSol.1 mem)
      have before : v < (input X).length := by simp [input]
      have zero : (C.wires (input X)).getD v false = false := by
        rw [wire_prefix _ _ before]
        simp [input]
      simp only [backtap, dite_eq_right ht, zero, Bool.false_eq_true, no]
  rw [equal]
  exact oldSol

theorem bits_to_degree {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {g : Nat}
    (total : ∀ X, Satisfies U F X (f X)) (fit : BitCircuit f g) :
    DegreeListCircuit U F f (g + 42*slots v len) := by
  have count_le : count U F ≤ 6 * slots v len := board_card U F
  apply degree_circuit_mono (g := g + 6*slots v len + 6*count U F) (by omega)
  exact lists_to_degree (bits_to_lists total fit)

theorem degree_board_bound (U : Finset (Fin v)) (F : Formula v m len) :
    (degreeBoard U F).card = 7 * count U F ∧
    (degreeBoard U F).card ≤ 42 * slots v len ∧
    (∀ t ∈ degreeBoard U F, ∀ i, t i < 21*v + 20*occurrences len + m) ∧
    ∀ i j, ((degreeBoard U F).filter (fun t => t i = j)).card ≤ (if j < width v len then 1 else 3) := by
  have hsize : (degreeBoard U F).card = 7*count U F := BF_card (width v len) (count U F) (E U F)
  have hcount : count U F ≤ 6 * slots v len := board_card U F
  refine ⟨hsize,by omega,?_,BF_deg (width v len) (count U F) (E U F)⟩
  intro t ht i
  have hl := BF_bound (width v len) (count U F) (E U F) t ht i
  unfold width at hl
  unfold slots at hcount
  omega

end PEqualNP.SparseDegree
