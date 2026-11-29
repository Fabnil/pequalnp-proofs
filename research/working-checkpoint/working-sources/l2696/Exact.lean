open PEqualNP.Outside.L_lib_2696 in
theorem PEqualNP.Outside.L_lib_2696 :
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let host := fun (n D k e : Nat) (m : Finset (Fin n) → Nat) =>
    ∃ (d : Nat) (E : Finset (Fin d × Fin d)) (left : Finset (Fin d))
        (p : Fin n → Fin d),
      d ≤ k ∧ E.card ≤ e ∧ (∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left) ∧
      (∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D) ∧
      Function.Injective p ∧ ∀ X : Finset (Fin n),
        let cover := fun (T : Finset (Fin d)) => ∀ z ∈ E, z.1 ∈ T ∨ z.2 ∈ T
        ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
          cover T ∧ (Finset.univ.filter (fun i => p i ∉ T)) = X ∧
          ∀ V, cover V → T.card ≤ V.card)).card = m X
  ∀ (n D k e : Nat) (m : Finset (Fin n) → Nat), (∀ X, 0 < m X) →
    (host n D k e m ↔
      ∃ (t : Nat) (R : Fin t → Fin t → Prop) (p : Fin n → Fin t)
          (flip : Finset (Fin n)) (b : Fin t → Nat),
        let all := (Finset.univ : Finset (Fin t))
        let H := (Finset.univ : Finset (Fin t × Fin t)).filter (fun z =>
          z.1 ≠ z.2 ∧ R z.1 z.2 ∧
          ∀ u, R z.1 u → R u z.2 → u = z.1 ∨ u = z.2)
        let inside := fun i => b i + (if b i = 1 then 0 else b i)
        (∀ i, R i i) ∧ (∀ i j u, R i j → R j u → R i u) ∧
        (∀ i j, R i j → R j i → i = j) ∧ Function.Injective p ∧
        (∀ i j, R (p i) (p j) → i = j) ∧ (∀ i, 0 < b i) ∧
        2 * all.sum b ≤ k ∧ all.sum inside + H.card ≤ e ∧
        (∀ i, inside i + (H.filter (fun z => z.1 = i)).card ≤ D * b i ∧
          inside i + (H.filter (fun z => z.2 = i)).card ≤ D * b i) ∧
        ∀ X : Finset (Fin n),
          ((Finset.univ : Finset (Finset (Fin t))).filter (fun T =>
            (∀ i j, R i j → j ∈ T → i ∈ T) ∧
            (Finset.univ.filter (fun i => (p i ∈ T ↔ i ∉ flip))) = X)).card = m X) := by
  classical
  dsimp only
  intro n D k e m hm
  have proof : Base.Host n D k e m ↔ Base.PosetData n D k e m :=
    ⟨Forward.forward hm, Backward.backward⟩
  simpa only [Base.Host, Base.PosetData, Base.coverCount, Base.coverPattern, Base.idealCount,
    Base.idealPattern, Base.inside, Base.cover, Base.ideal, Base.boundary,
    Base.filter_classical, Base.ite_classical] using proof
