import MinimumColorGapMatching

namespace PEqualNP.SparsePartite.Collision

variable {k c m M : ℕ}

/-- Map a test along a separate vertex embedding in each part. -/
def embedTests (N : Fin k → Finset (Fin c)) (j : Fin k → (Fin m ↪ Fin M)) :
    Test N m ↪ Test N M where
  toFun e := (e.1, (j e.1.val.1 e.2.1, j e.1.val.2 e.2.2))
  inj' := by
    rintro ⟨p,a,b⟩ ⟨q,a',b'⟩ same
    have part : p = q := congrArg (fun e : Test N M => e.1) same
    subst q
    have left : j p.val.1 a = j p.val.1 a' := congrArg (fun e : Test N M => e.2.1) same
    have right : j p.val.2 b = j p.val.2 b' := congrArg (fun e : Test N M => e.2.2) same
    exact Prod.ext rfl (Prod.ext ((j p.val.1).injective left) ((j p.val.2).injective right))

@[simp] theorem embedTests_parts (N : Fin k → Finset (Fin c))
    (j : Fin k → (Fin m ↪ Fin M)) (e : Test N m) :
    (embedTests N j e).1 = e.1 := rfl

@[simp] theorem embedTests_left (N : Fin k → Finset (Fin c))
    (j : Fin k → (Fin m ↪ Fin M)) (e : Test N m) :
    (embedTests N j e).2.1 = j e.1.val.1 e.2.1 := rfl

@[simp] theorem embedTests_right (N : Fin k → Finset (Fin c))
    (j : Fin k → (Fin m ↪ Fin M)) (e : Test N m) :
    (embedTests N j e).2.2 = j e.1.val.2 e.2.2 := rfl

theorem pairs_embedTests (N : Fin k → Finset (Fin c))
    (j : Fin k → (Fin m ↪ Fin M)) (e : Test N m) :
    pairs N M (embedTests N j e) =
      ((e.1.val.1, j e.1.val.1 e.2.1), (e.1.val.2, j e.1.val.2 e.2.2)) := rfl

/-- Excluding the left endpoints of the forbidden tests leaves a test copy. -/
theorem exists_embedding_avoiding_tests (N : Fin k → Finset (Fin c))
    {m M : ℕ} (bad : Finset (Test N M)) (room : m+bad.card ≤ M) :
    ∃ j : Fin k → (Fin m ↪ Fin M), ∀ e : Test N m, embedTests N j e ∉ bad := by
  let forbidden (i : Fin k) := (bad.filter (fun e => e.1.val.1 = i)).image (fun e => e.2.1)
  have forbidden_card (i : Fin k) : (forbidden i).card ≤ bad.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  let available (i : Fin k) := (Finset.univ : Finset (Fin M)) \ forbidden i
  have enough (i : Fin k) : m ≤ (available i).card := by
    change m ≤ ((Finset.univ : Finset (Fin M)) \ forbidden i).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have bound := forbidden_card i
    omega
  let j (i : Fin k) : Fin m ↪ Fin M :=
    (Fin.castLEEmb (enough i)).trans ((available i).orderEmbOfFin rfl).toEmbedding
  have stays (i : Fin k) (a : Fin m) : j i a ∈ available i := by
    exact (available i).orderEmbOfFin_mem rfl (Fin.castLEEmb (enough i) a)
  refine ⟨j, fun e hit => ?_⟩
  have existsEndpoint : (embedTests N j e).2.1 ∈ forbidden e.1.val.1 :=
    Finset.mem_image.mpr ⟨embedTests N j e, Finset.mem_filter.mpr ⟨hit,rfl⟩, rfl⟩
  exact (Finset.mem_sdiff.mp (stays e.1.val.1 e.2.1)).2 existsEndpoint

end PEqualNP.SparsePartite.Collision
