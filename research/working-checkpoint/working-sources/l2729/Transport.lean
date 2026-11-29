namespace PEqualNP.Outside.L_lib_2729.Transport

open Base Det

variable {l r u : Nat}

abbrev Index (G : Finset (Edge l r u)) :=
  (Fin l ⊕ Fin r) ⊕ Fin (2*(u+G.card))

noncomputable def hidIndex (G : Finset (Edge l r u)) : Hid G ≃ Fin (2*(u+G.card)) :=
  (Fintype.equivFin (Hid G)).trans (finCongr (by
    simp [Hid,Fintype.card_prod,Fintype.card_sum]))

noncomputable def worldIndex (G : Finset (Edge l r u)) : World G ≃ Index G :=
  Equiv.sumCongr (Equiv.refl _) (hidIndex G)

noncomputable def matrix (G : Finset (Edge l r u)) : Matrix (Index G) (Index G) Bool :=
  fun i j => @decide (Adj ((worldIndex G).symm i) ((worldIndex G).symm j))
    (Classical.propDecidable _)

def Used {k : Nat} (S : Finset (Fin l)) (T : Finset (Fin r)) (H : Finset (Fin k)) :
    (Fin l ⊕ Fin r) ⊕ Fin k → Prop :=
  Sum.elim (Sum.elim (fun i => i ∈ S) (fun j => j ∈ T)) (fun h => h ∈ H)

theorem matrix_true (G : Finset (Edge l r u)) (i j : Index G) :
    matrix G i j = true ↔ Adj ((worldIndex G).symm i) ((worldIndex G).symm j) := by
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem used_index (G : Finset (Edge l r u)) (S : Finset (Fin l)) (T : Finset (Fin r))
    (H : Finset (Fin (2*(u+G.card)))) (w : World G) :
    Used S T H (worldIndex G w) ↔ Use S T (H.map (hidIndex G).symm.toEmbedding) w := by
  cases w with
  | inl w => cases w <;> rfl
  | inr h =>
      change hidIndex G h ∈ H ↔ h ∈ H.map (hidIndex G).symm.toEmbedding
      constructor
      · intro hh
        exact Finset.mem_map.mpr ⟨hidIndex G h,hh,(hidIndex G).symm_apply_apply h⟩
      · intro hh
        obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hh
        change (hidIndex G).symm i = h at he
        rw [← he,(hidIndex G).apply_symm_apply]
        exact hi

theorem good_index (G : Finset (Edge l r u)) (S : Finset (Fin l)) (T : Finset (Fin r))
    (H : Finset (Fin (2*(u+G.card)))) (π : Equiv.Perm (Index G)) :
    Good (Used S T H) (fun i j => matrix G i j = true) π ↔
      Good (Use S T (H.map (hidIndex G).symm.toEmbedding)) Adj
        ((worldIndex G).symm.permCongr π) := by
  let e := worldIndex G
  constructor
  · intro h w
    constructor
    · intro uw
      have mid := (h (e w)).1 ((used_index G S T H w).mpr uw)
      have hh := (matrix_true G (e w) (π (e w))).mp mid
      simpa only [e,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.symm_apply_apply] using hh
    · intro uw
      have eq := (h (e w)).2 (fun hp => uw ((used_index G S T H w).mp hp))
      simpa only [e,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.symm_apply_apply] using
        congrArg e.symm eq
  · intro h i
    obtain ⟨w,rfl⟩ := e.surjective i
    constructor
    · intro uw
      apply (matrix_true G _ _).mpr
      have hh := (h w).1 ((used_index G S T H w).mp uw)
      simpa only [e,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.symm_apply_apply] using hh
    · intro uw
      have eq := (h w).2 (fun hp => uw ((used_index G S T H w).mpr hp))
      simpa only [e,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply] using
        congrArg e eq

def accepts {K : Type*} [Field K] (G : Finset (Edge l r u)) (S : Finset (Fin l))
    (T : Finset (Fin r)) (H : Finset (Fin (2*(u+G.card)))) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Matrix.det (fun i j : Index G =>
    if Used S T H i then (if matrix G i j then (1 : K) else 0)
    else (if i = j then 1 else 0))) ≠ 0

theorem accepts_iff {K : Type*} [Field K] (G : Finset (Edge l r u))
    (S : Finset (Fin l)) (T : Finset (Fin r)) (H : Finset (Fin (2*(u+G.card))))
    (uniq : ∀ π σ,
      Good (Use S T (H.map (hidIndex G).symm.toEmbedding)) Adj π →
      Good (Use S T (H.map (hidIndex G).symm.toEmbedding)) Adj σ → π = σ) :
    accepts (K:=K) G S T H ↔ ∃ π : Equiv.Perm (World G),
      Good (Use S T (H.map (hidIndex G).symm.toEmbedding)) Adj π := by
  have eqcov : ∀ π σ, Good (Used S T H) (fun i j => matrix G i j = true) π →
      Good (Used S T H) (fun i j => matrix G i j = true) σ → π = σ := by
    intro π σ hp hs
    apply (worldIndex G).symm.permCongr.injective
    exact uniq _ _ ((good_index G S T H π).mp hp) ((good_index G S T H σ).mp hs)
  calc
    _ ↔ ∃ π : Equiv.Perm (Index G), Good (Used S T H) (fun i j => matrix G i j = true) π :=
      Det.nonzero_iff (K:=K) _ _ eqcov
    _ ↔ _ := by
      constructor
      · rintro ⟨π,hp⟩
        exact ⟨_,(good_index G S T H π).mp hp⟩
      · rintro ⟨π,hp⟩
        obtain ⟨σ,rfl⟩ := (worldIndex G).symm.permCongr.surjective π
        exact ⟨σ,(good_index G S T H σ).mpr hp⟩

theorem map_back (G : Finset (Edge l r u)) (H : Finset (Hid G)) :
    (H.map (hidIndex G).toEmbedding).map (hidIndex G).symm.toEmbedding = H := by
  ext x
  simp [Finset.mem_map]

end PEqualNP.Outside.L_lib_2729.Transport
