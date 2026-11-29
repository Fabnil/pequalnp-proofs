namespace PEqualNP.Outside.L_meta_61135.Model

open Core

variable {v m : Nat} {U : Finset (Fin v)} {L : Fin m → Fin v → Bool → Bool}
variable {f : (Fin v → Bool) → Fin v → Bool}

def lit (L : Fin m → Fin v → Bool → Bool) (f : (Fin v → Bool) → Fin v → Bool)
    (h : Fin m) (i : Fin v) (X : Fin v → Bool) : Bool :=
  L h i (f X i)

noncomputable def loc (hs : ∀ X, Sat U L X (f X)) (X : Fin v → Bool) (h : Fin m) :
    Fin v → Fin v :=
  Clause.loc ((hs X).2 h)

noncomputable def selected (hs : ∀ X, Sat U L X (f X)) (X : Fin v → Bool) :
    Finset (Trip v m) :=
  Construction.witness X (f X) (loc hs X)

theorem selected_solves (hs : ∀ X, Sat U L X (f X)) (X : Fin v → Bool) :
    Solves U L X (f X) (selected hs X) :=
  witness_solves (hs X).1 (fun h => Clause.loc_injective ((hs X).2 h))
    (fun h i => Clause.loc_allowed ((hs X).2 h) i)

theorem mem_cycle (hs : ∀ X, Sat U L X (f X)) (X : Fin v → Bool)
    (i : Fin v) (j : Fin (m+1)) (p : Bool) :
    cyc i j p ∈ selected hs X ↔ p = f X i := by
  constructor
  · intro ht
    have eq := cover_inj (selected_solves hs X).1.2 0 ht
      (Construction.cyc_mem X (f X) (loc hs X) i j)
      (Fin.ext ((cyc_coords i j p).1.trans (cyc_coords i j (f X i)).1.symm))
    have hc := congrArg (fun t : Trip v m => (t 2).val) eq
    rw [(cyc_coords i j p).2.2,(cyc_coords i j (f X i)).2.2] at hc
    have hn := (bank2_eq j.isLt j.isLt hc).2.2
    cases p <;> cases hb : f X i <;> simp only [hb, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false] at hn ⊢
  · intro h
    simpa only [h,selected] using Construction.cyc_mem X (f X) (loc hs X) i j

theorem mem_pin (hs : ∀ X, Sat U L X (f X)) (X : Fin v → Bool)
    (i : Fin v) (z y : Bool) :
    pinTrip (m:=m) i z y ∈ selected hs X ↔ z = X i ∧ y = f X i := by
  constructor
  · intro ht
    have cov := (selected_solves hs X).1.2
    have hz := sign_eq cov ht
    have eq := cover_inj cov 1 ht (Construction.pin_mem X (f X) (loc hs X) i)
      (Fin.ext ((pin_coords (m:=m) i z y).2.1.trans (pin_coords (m:=m) i (X i) (f X i)).2.1.symm))
    have hc := congrArg (fun t : Trip v m => (t 2).val) eq
    rw [(pin_coords (m:=m) i z y).2.2,(pin_coords (m:=m) i (X i) (f X i)).2.2] at hc
    exact ⟨hz, (bank2_eq (Nat.succ_pos m) (Nat.succ_pos m) hc).2.2⟩
  · rintro ⟨hz,hy⟩
    simpa only [hz,hy,selected] using Construction.pin_mem X (f X) (loc hs X) i

theorem mem_clause (hs : ∀ X, Sat U L X (f X)) (X : Fin v → Bool)
    (h : Fin m) (i a : Fin v) (y : Bool) :
    clauseTrip h i a y ∈ selected hs X ↔ y = f X i ∧ a = loc hs X h i := by
  constructor
  · intro ht
    have cov := (selected_solves hs X).1.2
    by_cases hy : y = f X i
    · have other := Construction.clause_mem X (f X) (loc hs X) h i
      have eq := cover_inj cov 2 ht other (Fin.ext (by
        rw [(clause_coords h i a y).2.2,(clause_coords h i (loc hs X h i) (f X i)).2.2,hy]))
      have hc := congrArg (fun t : Trip v m => (t 0).val) eq
      rw [(clause_coords h i a y).1,(clause_coords h i (loc hs X h i) (f X i)).1] at hc
      exact ⟨hy,(low_inj hc).2⟩
    · have opp : y = !(f X i) := by cases y <;> cases hf : f X i <;> simp_all
      have other := Construction.cyc_mem X (f X) (loc hs X) i (clauseSlot h)
      have eq := cover_inj cov 2 ht other (Fin.ext (by
        rw [(clause_coords h i a y).2.2,(cyc_coords i (clauseSlot h) (f X i)).2.2,opp]
        rfl))
      have hc := congrArg (fun t : Trip v m => (t 0).val) eq
      rw [(clause_coords h i a y).1,(cyc_coords i (clauseSlot h) (f X i)).1] at hc
      have hlow := low_lt (clauseSlot h) a
      omega
  · rintro ⟨hy,ha⟩
    simpa only [ha,hy,selected] using Construction.clause_mem X (f X) (loc hs X) h i

noncomputable def flag (hs : ∀ X, Sat U L X (f X)) (t : Trip v m) (X : Fin v → Bool) : Bool :=
  @decide (t ∈ selected hs X) (Classical.propDecidable _)

theorem flag_true (hs : ∀ X, Sat U L X (f X)) (t : Trip v m) (X : Fin v → Bool) :
    flag hs t X = true ↔ t ∈ selected hs X := by
  unfold flag
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

end PEqualNP.Outside.L_meta_61135.Model
