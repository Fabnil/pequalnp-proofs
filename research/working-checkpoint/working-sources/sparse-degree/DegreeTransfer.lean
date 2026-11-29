import DegreeBase
import Suffix

namespace PEqualNP.SparseDegree

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs
open PEqualNP.Outside.L_meta_61142_aux

noncomputable def pick {v : Nat} {T : Type} (S : (Fin v → Bool) → Finset T)
    (t : T) : Sig v :=
  fun X => @decide (t ∈ S X) (Classical.propDecidable _)

theorem pick_true {v : Nat} {T : Type} (S : (Fin v → Bool) → Finset T)
    (t : T) (X : Fin v → Bool) : pick S t X = true ↔ t ∈ S X :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Membership flags have fixed taps, with repeated taps and the two constant inputs allowed. -/
def FlagCircuit {v : Nat} {T : Type} (S : (Fin v → Bool) → Finset T) (g : Nat) : Prop :=
  ∃ C : Circuit, Admissible v g C ∧ ∃ tap : T → Fin (v+2+C.size),
    ∀ X t, (C.wires (input X)).getD (tap t).val false = pick S t X

theorem reuse_taps {v g : Nat} {A B : Type} {S : (Fin v → Bool) → Finset A}
    {T : (Fin v → Bool) → Finset B} (index : B → A)
    (eq : ∀ X b, b ∈ T X ↔ index b ∈ S X) (fit : FlagCircuit S g) : FlagCircuit T g := by
  obtain ⟨C,ok,tap,sound⟩ := fit
  refine ⟨C,ok,tap ∘ index,fun X t => (sound X (index t)).trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [pick_true, pick_true, eq X t]

theorem flags_mono {v g g' : Nat} {T : Type} {S : (Fin v → Bool) → Finset T}
    (le : g ≤ g') (fit : FlagCircuit S g) : FlagCircuit S g' := by
  obtain ⟨C,⟨fan,back,out,size⟩,tap,eval⟩ := fit
  exact ⟨C,⟨fan,back,out,size.trans le⟩,tap,eval⟩

private theorem seed_flags {v g : Nat} {T : Type} {S : (Fin v → Bool) → Finset T}
    {C : Circuit} {tap : T → Fin (v+2+C.size)}
    (ok : Admissible v g C)
    (eval : ∀ X t, (C.wires (input X)).getD (tap t).val false = pick S t X) :
    Scheduled v C.size (Set.range (pick S) ∪ {constSignal false}) := by
  refine ⟨C.gates,rfl,ok.2.1,ok.1,?_⟩
  intro s hs
  rcases hs with ⟨t,rfl⟩ | hfalse
  · exact ⟨(tap t).val,(tap t).isLt,fun X => eval X t⟩
  · obtain rfl := Set.mem_singleton_iff.mp hfalse
    refine ⟨v,by omega,fun X => ?_⟩
    have before : v < (input X).length := by simp [input]
    change (C.wires (input X)).getD v false = false
    rw [wire_prefix _ _ before]
    simp [input]

noncomputable def lifted {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (X : Fin v → Bool) :
    Finset (Fin 3 → Nat) := liftF n m E (S X)

theorem unlift_flags {v n m g : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (fit : FlagCircuit (lifted E S) g) :
    FlagCircuit S g :=
  reuse_taps (extF n m) (fun X r => ((lift_subset_and_ext n m E (S X)).2 r).symm) fit

private noncomputable def hit {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (h : Fin 3) (r : Fin m) : Sig v :=
  suffixSignal (fun s => E s h) (pick S) r

private theorem hit_true {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (h : Fin 3) (r : Fin m) (X : Fin v → Bool) :
    hit E S h r X = true ↔ ∃ s ∈ S X, r ≤ s ∧ E s h = E r h := by
  rw [hit, suffix_true]
  simp only [pick_true]
  constructor
  · rintro ⟨s,hr,eq,mem⟩
    exact ⟨s,mem,hr,eq⟩
  · rintro ⟨s,mem,hr,eq⟩
    exact ⟨s,hr,eq,mem⟩

private theorem ext_pick {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (r : Fin m) :
    pick (lifted E S) (extF n m r) = pick S r := by
  funext X
  exact Bool.eq_iff_iff.mpr ((pick_true _ _ _).trans
    (((lift_subset_and_ext n m E (S X)).2 r).trans (pick_true _ _ _).symm))

private theorem link_pick {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (h : Fin 3) (r : Fin m) (b : Bool) :
    pick (lifted E S) (linkF n m E h r b) = (if b then bnt (hit E S h r) else hit E S h r) := by
  classical
  funext X
  apply Bool.eq_iff_iff.mpr
  rw [pick_true, lifted, mem_lift_link_iff]
  have complement : (decide (¬ ∃ s ∈ S X, r ≤ s ∧ E s h = E r h)) = !(hit E S h r X) := by
    cases value : hit E S h r X
    · have miss : ¬ ∃ s ∈ S X, r ≤ s ∧ E s h = E r h := by
        intro yes
        have impossible := (hit_true E S h r X).mpr yes
        rw [value] at impossible
        cases impossible
      simp [miss]
    · have yes := (hit_true E S h r X).mp value
      simp [yes]
  rw [complement]
  cases b <;> cases value : hit E S h r X <;> simp [value,bnt]

private noncomputable def scheduleStock {v m : Nat} (S : (Fin v → Bool) → Finset (Fin m)) : Set (Sig v) :=
  Set.range (pick S) ∪ {constSignal false}

private noncomputable def both {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (h : Fin 3) : Set (Sig v) :=
  Set.range (hit E S h) ∪ Set.range (fun r => bnt (hit E S h r))

private theorem lift_plan {v n m : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) :
    Build (scheduleStock S) (⋃ h, both E S h) (6*m) := by
  have one (h : Fin 3) : Build (scheduleStock S) (both E S h) (2*m) :=
    suffixes_with_negations (fun r => E r h) (pick S)
      (fun r => Or.inl ⟨r,rfl⟩) (Or.inr rfl)
  simpa only [← Nat.mul_assoc] using finSets (both E S) (2*m) one

/-- The degree-three lift needs only two suffix signals per occurrence and bank. -/
theorem lift_flags {v n m g : Nat} (E : Fin m → Fin 3 → Fin n)
    (S : (Fin v → Bool) → Finset (Fin m)) (fit : FlagCircuit S g) :
    FlagCircuit (lifted E S) (g+6*m) := by
  classical
  obtain ⟨C,ok,tap,eval⟩ := fit
  obtain ⟨cost,hle,gs,hgs,back,fan,signals⟩ :=
    (lift_plan E S).run (seed_flags ok eval) le_rfl
  let C' : Circuit := ⟨gs,0⟩
  have hsize : C'.size = C.size+cost := hgs
  have admitted : Admissible v (g+6*m) C' := by
    have hg := ok.2.2.2
    refine ⟨fan,back,?_ ,?_⟩
    · change 0 < v+2+C'.size
      omega
    · omega
  have allFlags (t : Fin 3 → Nat) :
      pick (lifted E S) t ∈ scheduleStock S ∪ (⋃ h, both E S h) := by
    by_cases inside : t ∈ BF n m E
    · rcases (mem_BF_iff n m E t).mp inside with ⟨r,rfl⟩ | ⟨h,r,b,rfl⟩
      · rw [ext_pick]
        exact Or.inl (Or.inl ⟨r,rfl⟩)
      · rw [link_pick]
        apply Or.inr
        apply Set.mem_iUnion.mpr
        refine ⟨h,?_⟩
        cases b
        · exact Or.inl ⟨r,rfl⟩
        · exact Or.inr ⟨r,rfl⟩
    · have zero : pick (lifted E S) t = constSignal false := by
        funext X
        cases value : pick (lifted E S) t X
        · rfl
        · exact (inside ((lift_subset_and_ext n m E (S X)).1 ((pick_true _ _ _).mp value))).elim
      exact Or.inl (Or.inr zero)
  choose wire hwire hw using fun t => signals (pick (lifted E S) t) (allFlags t)
  exact ⟨C',admitted,fun t => ⟨wire t,by have := hwire t; omega⟩,fun X t => hw t X⟩

end PEqualNP.SparseDegree
