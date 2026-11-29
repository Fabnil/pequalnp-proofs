namespace PEqualNP.Outside.L_lib_2729.Solve

open Base Transport

variable {l r u : Nat} {G : Finset (Edge l r u)} {S : Finset (Fin l)} {T : Finset (Fin r)}

theorem route_literal (F : Finset (Edge l r u)) (S : Finset (Fin l)) (T : Finset (Fin r)) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     ∀ v : V l r u,
      let ci := (F.filter (fun e => e.2 = v)).card
      let co := (F.filter (fun e => e.1 = v)).card
      ci ≤ 1 ∧ co ≤ 1 ∧
        co + (if v ∈ T.image snk then 1 else 0) = ci + (if v ∈ S.image src then 1 else 0)) ↔
    Route F S T := by
  unfold Route inc out
  dsimp only
  apply forall_congr'
  intro v
  apply iff_of_eq
  congr <;> exact Subsingleton.elim _ _

theorem optimum {K : Type*} [Field K] {b : Nat} (hB : Boundary G)
    (extract : ∀ (H : Finset (Hid G)) (π : Equiv.Perm (World G)),
      Det.Good (Use S T H) (Adj (G:=G)) π →
        ∃ F ⊆ G, Route F S T ∧ 4*F.card ≤ H.card+2*S.card) :
    (∃ H : Finset (Fin (2*(u+G.card))), H.card ≤ b ∧ accepts (K:=K) G S T H) ↔
      ∃ F ⊆ G, Route F S T ∧ 4*F.card ≤ b+2*S.card := by
  constructor
  · rintro ⟨H,hbudget,hacc⟩
    have equiv := accepts_iff (K:=K) G S T H (Unique.good_unique S T _)
    obtain ⟨π,hp⟩ := equiv.mp hacc
    obtain ⟨F,hF,hr,hcost⟩ := extract _ π hp
    rw [Finset.card_map] at hcost
    exact ⟨F,hF,hr,hcost.trans (Nat.add_le_add_right hbudget _)⟩
  · rintro ⟨F,hF,hr,hcost⟩
    obtain ⟨H,hbudget,π,hp⟩ := Build.witness hB hF hr hcost
    let H' := H.map (hidIndex G).toEmbedding
    have hb' : H'.card ≤ b := by simpa only [H',Finset.card_map] using hbudget
    refine ⟨H',hb',?_⟩
    apply (accepts_iff (K:=K) G S T H' (Unique.good_unique S T _)).2
    exact ⟨π,by simpa only [H',map_back] using hp⟩

end PEqualNP.Outside.L_lib_2729.Solve
