namespace PEqualNP.SparseTriples

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_61135 (Admissible)
open PEqualNP.Outside.L_meta_61135.Compiler
open PEqualNP.Outside.L_meta_61135.Inputs
open PEqualNP.Outside.L_meta_61135.Scan

variable {v m k : Nat} {len : Fin m → Nat}

/-- A partial selector need only match its specified values on the promise. -/
def SelectorOn (P : Set (Fin v → Bool)) (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : Fin v → Fin (v+2+C.size),
    ∀ X ∈ P, ∀ i, (C.wires (input X)).getD (tap i).val false = f X i

def SparseListOn (U : Finset (Fin v)) (F : Formula v m len) (P : Set (Fin v → Bool))
    (f : (Fin v → Bool) → Fin v → Bool) (k : Nat) : Prop :=
  ∃ C : Circuit, Admissible v k C ∧ ∃ tap : Triple v len → Fin (v+2+C.size),
    ∀ X ∈ P, Solves U F X (f X) (WireList C tap X)

private theorem seedExtra {C : Circuit} {f : (Fin v → Bool) → Fin v → Bool} {a : Sig v}
    (ok : Admissible v k C) (tap : Fin v → Fin (v+2+C.size)) (keep : Fin (v+2+C.size))
    (bits : ∀ X i, (C.wires (input X)).getD (tap i).val false = f X i)
    (guard : ∀ X, (C.wires (input X)).getD keep.val false = a X) :
    Scheduled v C.size (basis f ∪ {a}) := by
  refine ⟨C.gates,rfl,ok.2.1,ok.1,?_⟩
  intro signal m
  rcases m with existing | extra
  · exact seed_basis_wires tap bits signal existing
  · obtain rfl := Set.mem_singleton_iff.mp extra
    exact ⟨keep.val,keep.isLt,guard⟩

private theorem candidate_schedule (F : Formula v m len) (f : (Fin v → Bool) → Fin v → Bool) :
    Build (basis f) (stock F f ∪ (Set.range (pinSignal f) ∪ Set.range (clauseSignal F f)))
      (6*slots v len) := by
  have first := seq (signs_plan f) (scans_plan F f)
  have last := relax (candidate_plan F f)
    (show stock F f ⊆ basis f ∪ (signs f ∪ scans F f) by
      rw [stock,signedBasis,Set.union_assoc]) le_rfl le_rfl
  exact relax (seq first last) le_rfl Set.subset_union_right (by unfold slots; omega)

private theorem prefix_sign_true (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (X : Fin v → Bool) (h : Fin m)
    (j : Fin (len h)) (b : Bool) :
    sign (prefixSignal (litSignal F f h) j.val) b X = true ↔
      if b then (∃ q : Fin (len h), q.val < j.val ∧ literal F h q (f X (F h q).1) = true)
      else ¬ (∃ q : Fin (len h), q.val < j.val ∧ literal F h q (f X (F h q).1) = true) := by
  have pref : prefixSignal (litSignal F f h) j.val X = true ↔
      ∃ q : Fin (len h), q.val < j.val ∧ literal F h q (f X (F h q).1) = true := by
    simp only [prefix_true,lit_true]
  cases b
  · change (!(prefixSignal (litSignal F f h) j.val X)) = true ↔ _
    rw [Bool.not_eq_true']
    cases value : prefixSignal (litSignal F f h) j.val X <;> simp_all
  · exact pref

private theorem row_signal (U : Finset (Fin v)) (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (t : Triple v len) :
    ∃ s ∈ stock F f ∪ (Set.range (pinSignal f) ∪ Set.range (clauseSignal F f)),
      ∀ X (sat : Satisfies U F X (f X)), s X = true ↔ t ∈ selected F sat := by
  classical
  by_cases ht : t ∈ Board U F
  · rcases mem_board.mp ht with ⟨q,y,rfl⟩ | ⟨i,z,y,_,rfl⟩ | ⟨h,j,a,y,valid,rfl⟩
    · refine ⟨_,Or.inl (Or.inl (assigned_sign f (owner F q) y)),fun X sat => ?_⟩
      rw [sign_true,selected_cycle_mem F sat]
      rfl
    · refine ⟨pinSignal f (i,z,y),Or.inr (Or.inl ⟨(i,z,y),rfl⟩),fun X sat => ?_⟩
      rw [selected_pin_mem F sat]
      simp only [pinSignal,ban,Bool.and_eq_true,sign_true,raw,assigned]
    · let b : Bool := decide (0 < j.val ∧ a.val = j.val)
      refine ⟨clauseSignal F f (⟨h,j⟩,y,b),Or.inr (Or.inr ⟨_,rfl⟩),fun X sat => ?_⟩
      rw [selected_clause_mem F sat h j a y valid]
      change (sign (assigned f (F h j).1) y X &&
        sign (prefixSignal (litSignal F f h) j.val) b X) = true ↔ _
      rw [Bool.and_eq_true,sign_true (assigned f (F h j).1) y X,prefix_sign_true F f X h j b]
      by_cases stay : 0 < j.val ∧ a.val = j.val
      · have enabled : b = true := by simpa only [b,decide_eq_true_eq] using stay
        simp [enabled,stay,assigned]
      · have disabled : b = false := by simpa only [b,decide_eq_false_iff_not] using stay
        simp [disabled,stay,assigned]
  · refine ⟨constSignal false,Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨false,rfl⟩)))),?_⟩
    intro X sat
    have absent : t ∉ selected F sat := fun hm => ht ((selected_solves F sat).1 hm)
    simp [constSignal,absent]

/-- Compile the actual tap values. The covering statement is pointwise in their satisfiability. -/
theorem compile_sparse_on {C : Circuit} (ok : Admissible v k C)
    (U : Finset (Fin v)) (F : Formula v m len)
    (f : (Fin v → Bool) → Fin v → Bool) (a : Sig v)
    (bits : Fin v → Fin (v+2+C.size)) (guard : Fin (v+2+C.size))
    (evalBits : ∀ X i, (C.wires (input X)).getD (bits i).val false = f X i)
    (evalGuard : ∀ X, (C.wires (input X)).getD guard.val false = a X) :
    ∃ C' : Circuit, Admissible v (k+6*slots v len) C' ∧
      ∃ tap : Triple v len → Fin (v+2+C'.size), ∃ guard' : Fin (v+2+C'.size),
        (∀ X, (C'.wires (input X)).getD guard'.val false = a X) ∧
        ∀ X, Satisfies U F X (f X) → Solves U F X (f X) (WireList C' tap X) := by
  classical
  obtain ⟨cost,hcost,gs,hgs,back,fan,wires⟩ :=
    (candidate_schedule F f).run (seedExtra ok bits guard evalBits evalGuard) Set.subset_union_left
  let C' : Circuit := ⟨gs,0⟩
  have size : C'.size = C.size+cost := hgs
  have admission : Admissible v (k+6*slots v len) C' := by
    have bound := ok.2.2.2
    exact ⟨fan,back,by change 0 < v+2+C'.size; omega,by omega⟩
  obtain ⟨ia,hai,checkA⟩ := wires a (Or.inl (Or.inr rfl))
  have candidate (t : Triple v len) :
      ∃ w : Fin (v+2+C'.size), ∀ X (sat : Satisfies U F X (f X)),
        (C'.wires (input X)).getD w.val false = true ↔ t ∈ selected F sat := by
    obtain ⟨s,hs,eval⟩ := row_signal U F f t
    obtain ⟨i,hi,this⟩ := wires s (Or.inr hs)
    refine ⟨⟨i,by omega⟩,fun X sat => ?_⟩
    rw [show (C'.wires (input X)).getD i false = s X from this X]
    exact eval X sat
  choose tap ht using candidate
  refine ⟨C',admission,tap,⟨ia,by omega⟩,checkA,fun X sat => ?_⟩
  have equal : WireList C' tap X = selected F sat := by
    ext t
    exact mem_wireList.trans (ht t X sat)
  rw [equal]
  exact selected_solves F sat

theorem bits_to_sparse_on {U : Finset (Fin v)} {F : Formula v m len}
    {P : Set (Fin v → Bool)} {f : (Fin v → Bool) → Fin v → Bool}
    (sat : ∀ X ∈ P, Satisfies U F X (f X)) (fit : SelectorOn P f k) :
    SparseListOn U F P f (k+6*slots v len) := by
  obtain ⟨C,ok,bits,onP⟩ := fit
  let read (i : Fin (v+2+C.size)) : Sig v := fun X => (C.wires (input X)).getD i.val false
  let g (X : Fin v → Bool) (i : Fin v) := read (bits i) X
  let keep : Fin (v+2+C.size) := ⟨0,by omega⟩
  obtain ⟨C',ok',tap,_,_,sound⟩ :=
    compile_sparse_on ok U F g (read keep) bits keep (fun _ _ => rfl) (fun _ => rfl)
  refine ⟨C',ok',tap,fun X hx => ?_⟩
  have eq : g X = f X := funext (onP X hx)
  exact eq ▸ sound X (eq.symm ▸ sat X hx)

theorem sparse_to_bits_on {U : Finset (Fin v)} {F : Formula v m len}
    {P : Set (Fin v → Bool)} {f : (Fin v → Bool) → Fin v → Bool}
    (fit : SparseListOn U F P f k) : SelectorOn P f k := by
  obtain ⟨C,ok,tap,sound⟩ := fit
  refine ⟨C,ok,fun i => tap (cycleTrip F (.inl i) true),fun X hx i => ?_⟩
  exact Bool.eq_iff_iff.mpr (mem_wireList.symm.trans ((sound X hx).2.2 i).symm)

end PEqualNP.SparseTriples
