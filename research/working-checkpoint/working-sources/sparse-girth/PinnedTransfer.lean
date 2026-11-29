import PinnedGirth
import GirthTransfer

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples
open PEqualNP.Outside.L_meta_61145
open PEqualNP.SparseDegree (count width enum E menu toIndex mem_toIndex from_to pick pick_true FlagCircuit)
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible BitCircuit)
open PEqualNP.Outside.L_meta_61135.Compiler (input)

variable {h s v m k : Nat} {len : Fin m → Nat}

abbrev GirthRow (hs : 0 < s) (K : Switch h s) (U : Finset (Fin v)) (F : Formula v m len) :=
  {t : Fin 3 → Nat // t ∈ girthBoard hs K U F}

def GirthListCircuit (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : GirthRow hs K U F → Fin (v+2+C.size),
    ∀ X, ∃ W : Finset (Fin 3 → Nat), GirthSolves hs K U F X (f X) W ∧ ∀ t,
      (C.wires (input X)).getD (tap t).val false = true ↔ t.val ∈ W

theorem girth_circuit_mono {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len}
    {f : (Fin v → Bool) → Fin v → Bool} {k' : Nat} (le : k ≤ k')
    (fit : GirthListCircuit hs K U F f k) : GirthListCircuit hs K U F f k' := by
  obtain ⟨C,⟨fan,back,out,size⟩,tap,eval⟩ := fit
  exact ⟨C,⟨fan,back,out,size.trans le⟩,tap,eval⟩

theorem girth_to_bits {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {f : (Fin v → Bool) → Fin v → Bool}
    (fit : GirthListCircuit hs K U F f k) : BitCircuit f k := by
  obtain ⟨C,ok,tap,eval⟩ := fit
  let bitRow (i : Fin v) : GirthRow hs K U F := ⟨bitTriple U F i,bitTriple_mem hs K U F i⟩
  refine ⟨C,ok,fun i => tap (bitRow i),fun X i => ?_⟩
  obtain ⟨W,sol,wires⟩ := eval X
  exact Bool.eq_iff_iff.mpr ((wires (bitRow i)).trans (sol.2 i).symm)

theorem lists_to_girth (hs : 0 < s) (K : Switch h s)
    {U : Finset (Fin v)} {F : Formula v m len} {f : (Fin v → Bool) → Fin v → Bool}
    (fit : ListCircuit U F f k) :
    GirthListCircuit hs K U F f (k+6*count U F) := by
  classical
  obtain ⟨C,ok,tap,eval⟩ := fit
  let R (X : Fin v → Bool) := toIndex U F (WireList C tap X)
  have flags : FlagCircuit R k := by
    refine ⟨C,ok,fun r => tap (enum U F r).val,fun X r => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [pick_true]
    change _ ↔ r ∈ toIndex U F (WireList C tap X)
    rw [mem_toIndex,mem_wireList]
  obtain ⟨C',ok',tap',eval'⟩ := high_girth_flags (E := E U F) hs K R flags
  refine ⟨C',ok',fun t => tap' t.val,fun X => ?_⟩
  have old : Old (E U F) (menu X) (R X) := by
    apply (PEqualNP.SparseDegree.old_iff U F X _).mpr
    change Covers X (PEqualNP.SparseDegree.fromIndex U F (toIndex U F (WireList C tap X)))
    rw [from_to U F _ (eval X).1]
    exact (eval X).2.1
  let mode := fun a => modeSignal (E U F) (pick R) a X
  have route : RouteValid (E U F) (menu X) (R X) mode :=
    mode_valid (E U F) (pick R) (menu X) (R X) old X (fun r => pick_true R r X)
  refine ⟨liftedFlags (E := E U F) hs K R X,⟨⟨lifted_subset_board hs K _ mode,
    lifted_board_valid hs K route⟩,fun i => ?_⟩,fun t => ?_⟩
  · rw [bitTriple_mem_iff,decoded]
    change _ ↔ cycleTrip F (.inl i) true ∈ PEqualNP.SparseDegree.fromIndex U F
      (readBoard (width v len) (count U F) (lifted hs K (R X) mode))
    rw [lifted_read]
    change _ ↔ cycleTrip F (.inl i) true ∈ PEqualNP.SparseDegree.fromIndex U F
      (toIndex U F (WireList C tap X))
    rw [from_to U F _ (eval X).1]
    exact (eval X).2.2 i
  · rw [eval' X]
    exact pick_true _ _ _

theorem bits_to_girth (hs : 0 < s) (K : Switch h s)
    {U : Finset (Fin v)} {F : Formula v m len} {f : (Fin v → Bool) → Fin v → Bool}
    (total : ∀ X, Satisfies U F X (f X)) (fit : BitCircuit f k) :
    GirthListCircuit hs K U F f (k+42*slots v len) := by
  have cap : count U F ≤ 6 * slots v len := PEqualNP.SparseTriples.board_card U F
  apply girth_circuit_mono (k := k+6*slots v len+6*count U F) (by omega)
  exact lists_to_girth hs K (bits_to_lists total fit)

theorem girth_cover_card {hs : 0 < s} {K : Switch h s}
    {U : Finset (Fin v)} {F : Formula v m len} {X : Fin v → Bool}
    {W : Finset (Fin 3 → Nat)} (ok : GirthCover hs K U F X W) :
    W.card = 3*s*count U F+2*slots v len := by
  classical
  let R := readBoard (width v len) (count U F) W
  rw [(girth_cover_read ok).2]
  have cap := cover_card ((PEqualNP.SparseDegree.old_iff U F X R).mp (girth_cover_read ok).1)
  have same : (PEqualNP.SparseDegree.fromIndex U F R).card = R.card := by
    unfold PEqualNP.SparseDegree.fromIndex
    exact Finset.card_image_of_injective _ (fun _ _ eq => (enum U F).injective (Subtype.ext eq))
  rw [same] at cap
  exact congrArg (fun a => 3*s*count U F+a) cap

theorem sparse_girth_geometry (hs : 0 < s) (K : Switch h s)
    (U : Finset (Fin v)) (F : Formula v m len) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (girthBoard hs K U F).card ≤ 6*(6*s+1)*slots v len ∧
    NoShort h (girthBoard hs K U F) ∧
    (∀ t ∈ girthBoard hs K U F, ∀ i, t i < width v len+18*s*slots v len) ∧
    ∀ i j, ((girthBoard hs K U F).filter (fun t => t i=j)).card ≤ 3 := by
  classical
  have cap : count U F ≤ 6*slots v len := PEqualNP.SparseTriples.board_card U F
  obtain ⟨size,long,range,deg⟩ := girth_board_properties (E := E U F) hs K
  refine ⟨?_,long,?_,?_⟩
  · calc
      (girthBoard hs K U F).card = (6*s+1)*count U F := size
      _ ≤ (6*s+1)*(6*slots v len) := Nat.mul_le_mul_left _ cap
      _ = 6*(6*s+1)*slots v len := by ring
  · intro t ht i
    apply (range t ht i).trans_le
    rw [show 18*s*slots v len = (3*s)*(6*slots v len) by ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _
  · intro i j
    have bound := deg i j
    by_cases old : j < width v len
    · rw [ite_eq_left old] at bound
      exact bound.trans (by decide : 1 ≤ 3)
    · rw [ite_eq_right old] at bound
      exact bound

/-- For each pinned assignment the sparse lift has exactly one solution or none. -/
theorem sparse_high_girth_reduction (h : Nat) (hg : 2 ≤ h)
    (U : Finset (Fin v)) (F : Formula v m len) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ (s : Nat) (hs : 0 < s) (K : Switch h s), s ≤ 8*2^h ∧
      (girthBoard hs K U F).card ≤ 6*(6*s+1)*slots v len ∧
      NoShort h (girthBoard hs K U F) ∧
      (∀ i j, ((girthBoard hs K U F).filter (fun t => t i=j)).card ≤ 3) ∧
      (∀ X Y, ((girthBoard hs K U F).powerset.filter (GirthSolves hs K U F X Y)).card =
        if Satisfies U F X Y then 1 else 0) ∧
      ∀ f : (Fin v → Bool) → Fin v → Bool, (∀ X, Satisfies U F X (f X)) → ∀ k,
        (GirthListCircuit hs K U F f k → BitCircuit f k) ∧
        (BitCircuit f k → GirthListCircuit hs K U F f (k+42*slots v len)) := by
  classical
  obtain ⟨s,hs,cap,⟨K⟩⟩ := switch_exists h hg
  obtain ⟨size,long,_,deg⟩ := sparse_girth_geometry hs K U F
  exact ⟨s,hs,K,cap,size,long,deg,girth_solution_count hs K U F,
    fun _ total _ => ⟨girth_to_bits,bits_to_girth hs K total⟩⟩

end PEqualNP.SparseGirth
