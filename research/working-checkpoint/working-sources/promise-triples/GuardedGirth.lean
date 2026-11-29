import GirthTransfer

namespace PEqualNP.SparseGirth

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs (constSignal wire_prefix)
open PEqualNP.Outside.L_meta_61145
open PEqualNP.SparseDegree (pick pick_true)
open PEqualNP.SparseTriples (image_flags)

variable {v h s n p k : Nat} {E : Fin p → Fin 3 → Fin n}

def guardedSet {T : Type} (A : Sig v) (R : (Fin v → Bool) → Finset T)
    (X : Fin v → Bool) : Finset T := if A X then R X else ∅

def FlagCircuitWithGuard {T : Type} (A : Sig v) (R : (Fin v → Bool) → Finset T)
    (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : T → Fin (v+2+C.size),
    ∃ guard : Fin (v+2+C.size), (∀ X, (C.wires (input X)).getD guard.val false = A X) ∧
      ∀ X t, (C.wires (input X)).getD (tap t).val false = pick R t X

theorem pick_guarded {T : Type} (A : Sig v) (R : (Fin v → Bool) → Finset T) (t : T) :
    pick (guardedSet A R) t = ban A (pick R t) := by
  funext X
  apply Bool.eq_iff_iff.mpr
  cases onGuard : A X <;> simp [pick_true, guardedSet, ban, onGuard]

theorem mode_guarded (E : Fin p → Fin 3 → Fin n) (A : Sig v)
    (R : (Fin v → Bool) → Finset (Fin p)) (a : Gadget E) :
    modeSignal E (pick (guardedSet A R)) a = ban A (modeSignal E (pick R) a) := by
  obtain ⟨i,⟨j,r⟩⟩ := a
  funext X
  apply Bool.eq_iff_iff.mpr
  cases onGuard : A X <;> simp [mode_true, pick_true, guardedSet, ban, onGuard]

private noncomputable def initialStock {T : Type} (A : Sig v)
    (R : (Fin v → Bool) → Finset T) : Set (Sig v) :=
  (Set.range (pick R) ∪ {constSignal false}) ∪ {A}

private theorem seed_guarded {T : Type} {A : Sig v} {R : (Fin v → Bool) → Finset T}
    {C : Circuit} (ok : Admissible v k C) (tap : T → Fin (v+2+C.size))
    (guard : Fin (v+2+C.size)) (evalGuard : ∀ X, (C.wires (input X)).getD guard.val false = A X)
    (eval : ∀ X t, (C.wires (input X)).getD (tap t).val false = pick R t X) :
    Scheduled v C.size (initialStock A R) := by
  refine ⟨C.gates,rfl,ok.2.1,ok.1,?_⟩
  intro f hf
  rcases hf with (⟨t,rfl⟩ | constant) | guarded
  · exact ⟨(tap t).val,(tap t).isLt,fun X => eval X t⟩
  · obtain rfl := Set.mem_singleton_iff.mp constant
    refine ⟨v,by omega,fun X => ?_⟩
    change (C.wires (input X)).getD v false = false
    rw [wire_prefix _ _ (by simp [input])]
    simp [input]
  · obtain rfl := Set.mem_singleton_iff.mp guarded
    exact ⟨guard.val,guard.isLt,evalGuard⟩

private theorem passive_gate (A B : Sig v) : ban A (bnt B) = ban A (bnt (ban A B)) := by
  funext X
  cases a : A X <;> cases b : B X <;> simp [ban,bnt,a,b]

private theorem gadget_card (E : Fin p → Fin 3 → Fin n) :
    Fintype.card (Gadget E) = 3*p := by
  have each (i : Fin 3) : Fintype.card (Position E i) = p := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (positions E i)
  simp [Gadget, Fintype.card_sigma, each, Nat.mul_comm]

theorem high_girth_flags_guarded (hs : 0 < s) (K : Switch h s) (A : Sig v)
    (R : (Fin v → Bool) → Finset (Fin p)) (fit : FlagCircuitWithGuard A R k) :
    FlagCircuitWithGuard A (guardedSet A (liftedFlags (E := E) hs K R)) (k+10*p) := by
  classical
  obtain ⟨C,ok,tap,cguard,evalGuard,eval⟩ := fit
  let stock := initialStock A R
  let Q := guardedSet A R
  let guardedRows := Set.range (pick Q)
  let active := modeSignal E (pick Q)
  let modes := Set.range active ∪ Set.range (fun a => bnt (active a))
  let passive := Set.range (fun a => ban A (bnt (active a)))
  have inGuard : A ∈ stock := Or.inr rfl
  have inFalse : constSignal (v := v) false ∈ stock := Or.inl (Or.inr rfl)
  have guardRows : Build stock guardedRows p := by
    refine relax (finG (pick Q) 1 (fun r => ?_)) le_rfl le_rfl (by omega)
    change Build stock {pick (guardedSet A R) r} 1
    rw [pick_guarded]
    exact andG inGuard (Or.inl (Or.inl ⟨r,rfl⟩))
  have scan : Build (stock ∪ guardedRows) modes (6*p) :=
    mode_plan E (pick Q) (fun r => Or.inr ⟨r,rfl⟩) (Or.inl inFalse)
  have guardPassive : Build (stock ∪ (guardedRows ∪ modes)) passive (3*p) := by
    refine relax (image_flags (fun a => ban A (bnt (active a))) 1 (fun a => ?_))
      le_rfl le_rfl ?_
    · exact andG (Or.inl inGuard) (Or.inr (Or.inr (Or.inr ⟨a,rfl⟩)))
    · simpa only [gadget_card E, Nat.mul_one] using (le_rfl : 3*p ≤ 3*p)
  have plan : Build stock ((guardedRows ∪ modes) ∪ passive) (10*p) :=
    relax (seq (seq guardRows scan) guardPassive) le_rfl le_rfl (by omega)
  obtain ⟨cost,hcost,gs,hgs,back,fan,signals⟩ :=
    plan.run (seed_guarded ok tap cguard evalGuard eval) le_rfl
  let D : Circuit := ⟨gs,0⟩
  have hsize : D.size = C.size+cost := hgs
  have admission : Admissible v (k+10*p) D := by
    have hk := ok.2.2.2
    exact ⟨fan,back,by change 0 < v+2+D.size; omega,by omega⟩
  have allFlags (t : Triple) :
      pick (guardedSet A (liftedFlags (E := E) hs K R)) t ∈
        stock ∪ ((guardedRows ∪ modes) ∪ passive) := by
    by_cases onBoard : t ∈ boardOf (encodeEmb (E := E) hs K)
    · obtain ⟨tag,_,rfl⟩ := Finset.mem_map.mp onBoard
      rcases tag with ⟨a,u⟩ | r
      · change pick (guardedSet A (liftedFlags (E := E) hs K R)) (piece hs K a u) ∈ _
        rw [pick_guarded]
        unfold liftedFlags
        rw [flag_lifted_piece]
        cases phase : switchPhase K u
        · change ban A (bnt (modeSignal E (pick R) a)) ∈ _
          rw [passive_gate, ← mode_guarded]
          exact Or.inr (Or.inr ⟨a,rfl⟩)
        · change ban A (modeSignal E (pick R) a) ∈ _
          rw [← mode_guarded]
          exact Or.inr (Or.inl (Or.inr (Or.inl ⟨a,rfl⟩)))
      · change pick (guardedSet A (liftedFlags (E := E) hs K R)) (diagonal n r) ∈ _
        rw [pick_guarded]
        unfold liftedFlags
        rw [flag_lifted_diag, ← pick_guarded]
        exact Or.inr (Or.inl (Or.inl ⟨r,rfl⟩))
    · rw [pick_guarded]
      unfold liftedFlags
      rw [flag_lifted_outside hs K R _ t onBoard]
      have zero : ban A (fun _ => false) = constSignal false := by
        funext X
        exact Bool.and_false _
      rw [zero]
      exact Or.inl inFalse
  obtain ⟨guard,hguard,eGuard⟩ := signals A (Or.inl inGuard)
  choose wire hwire hw using fun t => signals _ (allFlags t)
  exact ⟨D,admission,fun t => ⟨wire t,by have := hwire t; omega⟩,
    ⟨guard,by omega⟩,eGuard,fun X t => hw t X⟩

end PEqualNP.SparseGirth
