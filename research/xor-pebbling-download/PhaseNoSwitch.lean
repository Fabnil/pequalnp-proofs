import PhasePredecessor

/-- In a majority-closed relation on state bits and XOR rail pairs, a switch of
predecessor between opposite phases forces a nonconstant interior phase. -/
theorem phase_majority_no_predecessor_switch :
    ∀ k m : ℕ,
      let S := Fin k → Bool
      let E := Fin m → Bool
      let T := S × E × E
      let phi := fun (x : T) (i : Fin m) => x.2.1 i ^^ x.2.2 i
      let b := fun (a c d : Bool) => if a = c then a else d
      let med := fun (x y z : T) =>
        (fun i => b (x.1 i) (y.1 i) (z.1 i),
         fun i => b (x.2.1 i) (y.2.1 i) (z.2.1 i),
         fun i => b (x.2.2 i) (y.2.2 i) (z.2.2 i))
      ∀ (R : Set T) (x y z w : T) (out : Fin m) (j : Fin k) (sign : Bool),
      (∀ x y z, x ∈ R → y ∈ R → z ∈ R → med x y z ∈ R) →
      x ∈ R → y ∈ R → z ∈ R → w ∈ R →
      phi x = phi y → phi z = phi w →
      x.2.1 out ≠ y.2.1 out → phi x out ≠ phi z out →
      x.1 j = y.1 j → z.2.1 out ≠ w.2.1 out →
      (∀ t ∈ R, phi t = phi z → t.2.1 out = (t.1 j ^^ sign)) →
      (∀ s t, s ∈ R → t ∈ R → phi s = phi t → phi s ≠ phi x → phi s ≠ phi z →
        s.2.1 out = t.2.1 out) → False := by
  intro k m S E T phi b med R x y z w out j sign closed hx hy hz hw
    source target opposing changes sameInput oppositeTargets targetRule interior
  let wrap (r : T) : PhasePredecessor.Raw (Fin k) (Fin m) := ⟨r.1, r.2.1, r.2.2⟩
  let unwrap (r : PhasePredecessor.Raw (Fin k) (Fin m)) : T := (r.state, r.left, r.right)
  let models : Set (PhasePredecessor.Raw (Fin k) (Fin m)) := {r | unwrap r ∈ R}
  exact PhasePredecessor.no_switch_with_constant_interior
    models (fun a d f ha hd hf => closed (unwrap a) (unwrap d) (unwrap f) ha hd hf)
    (wrap x) (wrap y) (wrap z) (wrap w) hx hy hz hw source target out j sign
    opposing changes sameInput oppositeTargets
    (fun t ht atTarget => targetRule (unwrap t) ht atTarget)
    (fun a d ha hd equal offSource offTarget =>
      interior (unwrap a) (unwrap d) ha hd equal offSource offTarget)
