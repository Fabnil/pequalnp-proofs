import SparsePartiteFormula

namespace PEqualNP.SparsePartite

variable {k m : ℕ} {U : Type}

/-- Between distinct parts the only edge constraints are the nominated tests. -/
def adjacent (pairs : TestPairs k m U) (x : U → Bool) (a b : Vertex k m) : Prop :=
  a.1 ≠ b.1 ∧ ∀ e, (pairs e = (a,b) ∨ pairs e = (b,a)) → x e = true

/-- The decision predicate is exactly a clique of size k in the graph with
k parts, where the edges outside the test set are fixed across parts. -/
theorem feasible_iff_partite_clique (pairs : TestPairs k m U) (x : U → Bool)
    (cross : ∀ e, (pairs e).1.1 ≠ (pairs e).2.1) :
    Feasible pairs x ↔
      ∃ S : Finset (Vertex k m), S.card = k ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adjacent pairs x a b := by
  classical
  constructor
  · rintro ⟨choice, accept⟩
    let vertices : Fin k ↪ Vertex k m := ⟨fun p => (p,choice p), fun _ _ eq => congrArg Prod.fst eq⟩
    let S := Finset.univ.map vertices
    refine ⟨S, by simp [S], ?_⟩
    intro a ha b hb different
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hb
    refine ⟨fun same => different (congrArg vertices same), ?_⟩
    intro e edge
    rcases edge with edge | edge <;> apply accept e <;> rw [edge] <;> rfl
  · rintro ⟨S, size, edges⟩
    have inj : Set.InjOn (fun v : Vertex k m => v.1) (S : Set (Vertex k m)) := by
      intro a ha b hb eq
      by_contra different
      exact (edges a ha b hb different).1 eq
    have full : S.image Prod.fst = Finset.univ := by
      apply (Finset.card_eq_iff_eq_univ (S.image Prod.fst)).mp
      rw [Finset.card_image_of_injOn inj, size, Fintype.card_fin]
    have covers (p : Fin k) : ∃ v ∈ S, v.1 = p :=
      Finset.mem_image.mp (by rw [full]; exact Finset.mem_univ p)
    choose vertex selected using covers
    refine ⟨fun p => (vertex p).2, fun e left right => ?_⟩
    have eqL : (pairs e).1 = vertex (pairs e).1.1 :=
      Prod.ext (selected (pairs e).1.1).2.symm left
    have eqR : (pairs e).2 = vertex (pairs e).2.1 :=
      Prod.ext (selected (pairs e).2.1).2.symm right
    have memL : (pairs e).1 ∈ S := eqL.symm ▸ (selected (pairs e).1.1).1
    have memR : (pairs e).2 ∈ S := eqR.symm ▸ (selected (pairs e).2.1).1
    have different : (pairs e).1 ≠ (pairs e).2 := fun eq => cross e (congrArg Prod.fst eq)
    exact (edges _ memL _ memR different).2 e (Or.inl (Prod.eta (pairs e)).symm)

end PEqualNP.SparsePartite
