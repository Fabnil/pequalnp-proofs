open PEqualNP.Outside.L_meta_61162 in
theorem PEqualNP.Outside.L_meta_61162 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n r M d t : Nat), 2 ≤ M → M ∣ d.factorial →
  (∀ k : Nat, k < d → ¬ M ∣ k.factorial) → r + d ≤ n →
  let I := Fin n
  let J := Fin (n+t)
  let B := Finset (I × I)
  let Y := Finset (J × J)
  let rook := fun (D : B) => ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b
  let count := fun (D : B) (y : Y) => (Finset.univ.filter
    (fun π : Equiv.Perm J => ∀ i : J,
      if i.val < n ∧ (π i).val < n then
        ∀ a ∈ D, i.val ≠ a.1.val ∨ (π i).val ≠ a.2.val
      else (i,π i) ∈ y)).card % M
  ∀ D E : B, rook D → rook E → D.card = r → E.card = r →
    ((∀ y, count D y = count E y) ↔
      if r+d ≤ n-t then True
      else if n-t = r+d-1 then
        D.image Prod.fst = E.image Prod.fst ∧ D.image Prod.snd = E.image Prod.snd
      else D = E) ∧
    (r+d ≤ n-t → ∀ y, count D y = 0) := by
  classical
  dsimp only
  intro n r M d t hM hd hmin room D E hD hE cardD cardE
  change ((∀ y, Embedding.readCount t M D y = Embedding.readCount t M E y) ↔ _) ∧
    (r + d ≤ n-t → ∀ y, Embedding.readCount t M D y = 0)
  simp_rw [Embedding.readCount_eq]
  have h := Classify.classify (Embedding.block n t)
    (Embedding.rook_lift t hD) (Embedding.rook_lift t hE)
    (Embedding.in_block t D) (Embedding.in_block t E)
    ((Embedding.card_lift t D).trans cardD) ((Embedding.card_lift t E).trans cardE)
    hM hd hmin (by simpa only [Embedding.card_block] using room)
  have cutoff : n + n - (n+t) = n-t := by omega
  rw [Embedding.card_block,cutoff] at h
  refine ⟨h.1.trans ?_,h.2⟩
  by_cases large : r + d ≤ n-t
  · simp only [ite_eq_left large]
  · simp only [ite_eq_right large]
    by_cases boundary : n-t = r+d-1
    · simpa only [ite_eq_left boundary,Base.rows,Base.cols,Embedding.image_classical] using
        Embedding.projections_iff t D E
    · simp only [ite_eq_right boundary]
      exact ⟨fun eq => Embedding.lift_inj eq,congrArg (Embedding.lift t)⟩
