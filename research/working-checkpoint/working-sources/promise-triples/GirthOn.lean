import PinnedTransfer
import GuardedGirth

namespace PEqualNP.SparseGirth

open PEqualNP.SparseTriples
open PEqualNP.Outside.L_meta_61145 (Switch Old RouteValid readBoard)
open PEqualNP.SparseDegree (count width enum E menu toIndex fromIndex
  mem_toIndex from_to old_iff pick pick_true FlagCircuit)
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler (input Sig)

variable {v m k h s : Nat} {len : Fin m → Nat}

theorem lifted_flags_solves_at (hs : 0 < s) (K : Switch h s)
    {U : Finset (Fin v)} {F : Formula v m len} {X Y : Fin v → Bool}
    {W : Finset (PEqualNP.SparseTriples.Triple v len)}
    (R : (Fin v → Bool) → Finset (Fin (count U F)))
    (ok : Solves U F X Y W) (read : R X = toIndex U F W) :
    GirthSolves hs K U F X Y (liftedFlags (E := E U F) hs K R X) := by
  have old : Old (E U F) (menu X) (R X) := by
    apply (old_iff U F X _).mpr
    rw [read,from_to U F W ok.1]
    exact ok.2.1
  let mode := fun a => modeSignal (E U F) (pick R) a X
  have route : RouteValid (E U F) (menu X) (R X) mode :=
    mode_valid (E U F) (pick R) (menu X) (R X) old X (fun r => pick_true R r X)
  refine ⟨⟨lifted_subset_board hs K _ mode,lifted_board_valid hs K route⟩,fun i => ?_⟩
  rw [bitTriple_mem_iff,decoded]
  change _ ↔ cycleTrip F (.inl i) true ∈ fromIndex U F
    (readBoard (width v len) (count U F) (lifted hs K (R X) mode))
  rw [lifted_read,read,from_to U F W ok.1]
  exact ok.2.2 i

def GirthListOn (hs : 0 < s) (K : Switch h s) (U : Finset (Fin v)) (F : Formula v m len)
    (P : Set (Fin v → Bool)) (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : GirthRow hs K U F → Fin (v+2+C.size),
    ∀ X ∈ P, ∃ W, GirthSolves hs K U F X (f X) W ∧
      ∀ t, (C.wires (input X)).getD (tap t).val false = true ↔ t.val ∈ W

theorem girth_to_bits_on {hs : 0 < s} {K : Switch h s} {U : Finset (Fin v)}
    {F : Formula v m len} {P : Set (Fin v → Bool)} {f : (Fin v → Bool) → Fin v → Bool}
    (fit : GirthListOn hs K U F P f k) :
    SelectorOn P f k := by
  obtain ⟨C,ok,tap,eval⟩ := fit
  let bit (i : Fin v) : GirthRow hs K U F := ⟨bitTriple U F i,bitTriple_mem hs K U F i⟩
  refine ⟨C,ok,fun i => tap (bit i),fun X hx i => ?_⟩
  obtain ⟨W,sol,wires⟩ := eval X hx
  exact Bool.eq_iff_iff.mpr ((wires (bit i)).trans (sol.2 i).symm)

private theorem enum_flag {C : Circuit} (U : Finset (Fin v)) (F : Formula v m len)
    (tap : PEqualNP.SparseTriples.Triple v len → Fin (v+2+C.size))
    (X : Fin v → Bool) (r : Fin (count U F)) :
    (C.wires (input X)).getD (tap (enum U F r).val).val false =
      pick (fun X => toIndex U F (WireList C tap X)) r X := by
  apply Bool.eq_iff_iff.mpr
  rw [pick_true,mem_toIndex,mem_wireList]

theorem bits_to_girth_on (hs : 0 < s) (K : Switch h s) {U : Finset (Fin v)}
    {F : Formula v m len} {P : Set (Fin v → Bool)} {f : (Fin v → Bool) → Fin v → Bool}
    (sat : ∀ X ∈ P, Satisfies U F X (f X)) (fit : SelectorOn P f k) :
    GirthListOn hs K U F P f (k+42*slots v len) := by
  obtain ⟨C,ok,tap,valid⟩ := bits_to_sparse_on sat fit
  let R (X : Fin v → Bool) := toIndex U F (WireList C tap X)
  have flags : FlagCircuit R (k+6*slots v len) :=
    ⟨C,ok,fun r => tap (enum U F r).val,enum_flag U F tap⟩
  obtain ⟨D,⟨fd,bd,od,sd⟩,wired,eval⟩ := high_girth_flags (E := E U F) hs K R flags
  have bound : count U F ≤ 6*slots v len := PEqualNP.SparseTriples.board_card U F
  refine ⟨D,⟨fd,bd,od,by omega⟩,fun t => wired t.val,fun X hx => ?_⟩
  refine ⟨liftedFlags (E := E U F) hs K R X,lifted_flags_solves_at hs K R (valid X hx) rfl,fun t => ?_⟩
  rw [eval X]
  exact pick_true _ _ _

/-- One circuit supplies a guard and the selector on inputs passing the guard. -/
def SelectorWithGuard (A : Sig v) (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : Fin v → Fin (v+2+C.size),
    ∃ guard : Fin (v+2+C.size),
      (∀ X, (C.wires (input X)).getD guard.val false = A X) ∧
      ∀ X, A X = true → ∀ i, (C.wires (input X)).getD (tap i).val false = f X i

def GuardedGirthList (hs : 0 < s) (K : Switch h s) (U : Finset (Fin v)) (F : Formula v m len)
    (A : Sig v) (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : GirthRow hs K U F → Fin (v+2+C.size),
    ∃ guard : Fin (v+2+C.size), (∀ X, (C.wires (input X)).getD guard.val false = A X) ∧
      ∀ X, ∃ W, (if A X then GirthSolves hs K U F X (f X) W else W = ∅) ∧
        ∀ t, (C.wires (input X)).getD (tap t).val false = true ↔ t.val ∈ W

theorem guarded_bits_to_girth (hs : 0 < s) (K : Switch h s) {U : Finset (Fin v)}
    {F : Formula v m len} {A : Sig v} {f : (Fin v → Bool) → Fin v → Bool}
    (sat : ∀ X, A X = true → Satisfies U F X (f X)) (fit : SelectorWithGuard A f k) :
    GuardedGirthList hs K U F A f (k+66*slots v len) := by
  obtain ⟨C,ok,bits,guard,evalG,evalB⟩ := fit
  let g (X : Fin v → Bool) (i : Fin v) := (C.wires (input X)).getD (bits i).val false
  obtain ⟨C',ok',tap,keep,keepA,cover⟩ :=
    compile_sparse_on ok U F g A bits guard (fun _ _ => rfl) evalG
  let R (X : Fin v → Bool) := toIndex U F (WireList C' tap X)
  have flag : FlagCircuitWithGuard A R (k+6*slots v len) :=
    ⟨C',ok',fun r => tap (enum U F r).val,keep,keepA,enum_flag U F tap⟩
  obtain ⟨D,⟨fd,bd,od,sd⟩,wired,check,checkA,eval⟩ :=
    high_girth_flags_guarded (E := E U F) hs K A R flag
  have bound : count U F ≤ 6*slots v len := PEqualNP.SparseTriples.board_card U F
  refine ⟨D,⟨fd,bd,od,by omega⟩,fun t => wired t.val,check,checkA,fun X => ?_⟩
  refine ⟨guardedSet A (liftedFlags (E := E U F) hs K R) X,?_ ,fun t => ?_⟩
  · cases enabled : A X
    · simp [guardedSet,enabled]
    · have eq : g X = f X := funext (evalB X enabled)
      have okX := cover X (eq.symm ▸ sat X enabled)
      have lifted := lifted_flags_solves_at hs K R okX rfl
      simpa only [eq,guardedSet,enabled,Bool.true_eq,ite_true] using lifted
  · rw [eval X]
    exact pick_true _ _ _

theorem guarded_girth_read (hs : 0 < s) (K : Switch h s) {U : Finset (Fin v)}
    {F : Formula v m len} {A : Sig v} {f : (Fin v → Bool) → Fin v → Bool}
    (fit : GuardedGirthList hs K U F A f k) :
    ∃ C : Circuit, Admissible v k C ∧ ∃ bits : Fin v → Fin (v+2+C.size),
      ∃ guard : Fin (v+2+C.size),
        (∀ X, (C.wires (input X)).getD guard.val false = A X) ∧
        ∀ X i, (C.wires (input X)).getD (bits i).val false = (A X && f X i) := by
  obtain ⟨C,ok,tap,guard,evalG,eval⟩ := fit
  let bit (i : Fin v) : GirthRow hs K U F := ⟨bitTriple U F i,bitTriple_mem hs K U F i⟩
  refine ⟨C,ok,fun i => tap (bit i),guard,evalG,fun X i => ?_⟩
  obtain ⟨W,valid,flags⟩ := eval X
  apply Bool.eq_iff_iff.mpr
  cases enabled : A X
  · have empty : W = ∅ := by simpa [enabled] using valid
    rw [flags (bit i),empty]
    simp
  · have sol : GirthSolves hs K U F X (f X) W := by simpa [enabled] using valid
    simpa only [Bool.true_and] using (flags (bit i)).trans (sol.2 i).symm

end PEqualNP.SparseGirth
