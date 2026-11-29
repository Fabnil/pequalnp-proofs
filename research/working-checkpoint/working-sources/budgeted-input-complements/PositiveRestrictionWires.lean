import InputComplementMatchingLowerBound

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open BinaryWeights
  (markedZeroProjection minimumWeightWires minimumProbe minimumProbe_levels)

variable {k c m M h : ℕ} {N : Fin k → Finset (Fin c)}

/-- Ignore deleted part pairs and charge the full penalty outside the embedded domain. -/
noncomputable def retainedTestWires (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (e : Test N M) : ℝ ⊕ Test N m := by
  classical
  exact if e.1 ∈ ignored then .inl base
    else if hit : ∃ t, embedTests N j t = e then .inr (Classical.choose hit)
    else .inl (base+scale)

@[simp] theorem retainedTestWires_ignored (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (e : Test N M) (drop : e.1 ∈ ignored) :
    retainedTestWires j ignored base scale e = .inl base := by
  classical
  simp [retainedTestWires, drop]

theorem retainedTestWires_at_embed (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (e : Test N m) (keep : e.1 ∉ ignored) :
    retainedTestWires j ignored base scale (embedTests N j e) = .inr e := by
  classical
  have hit : ∃ t, embedTests N j t = embedTests N j e := ⟨e, rfl⟩
  simp only [retainedTestWires, embedTests_parts, ite_eq_right keep, dite_eq_left hit]
  exact congrArg Sum.inr ((embedTests N j).injective (Classical.choose_spec hit))

theorem retainedTestWires_unmapped (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (e : Test N M) (keep : e.1 ∉ ignored)
    (miss : ¬∃ t, embedTests N j t = e) :
    retainedTestWires j ignored base scale e = .inl (base+scale) := by
  classical
  simp [retainedTestWires, keep, miss]

noncomputable def retainedTestWeight (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (e : Test N M) : ℝ :=
  (retainedTestWires j ignored base scale e).elim id (minimumProbe base scale x)

theorem retainedTestWeight_ignored (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (e : Test N M)
    (drop : e.1 ∈ ignored) : retainedTestWeight j ignored base scale x e = base := by
  simp [retainedTestWeight, drop]

theorem retainedTestWeight_at_embed (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (e : Test N m)
    (keep : e.1 ∉ ignored) :
    retainedTestWeight j ignored base scale x (embedTests N j e) = minimumProbe base scale x e := by
  rw [retainedTestWeight, retainedTestWires_at_embed j ignored base scale e keep]
  rfl

theorem retainedTestWeight_unmapped (j : Fin k → (Fin m ↪ Fin M))
    (ignored : Finset (PartPair N)) (base scale : ℝ) (x : Test N m → Bool) (e : Test N M)
    (keep : e.1 ∉ ignored) (miss : ¬∃ t, embedTests N j t = e) :
    retainedTestWeight j ignored base scale x e = base+scale := by
  rw [retainedTestWeight, retainedTestWires_unmapped j ignored base scale e keep miss]
  rfl

noncomputable def retainedBoardWires (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N)) (base scale : ℝ)
    (v : ↥B.board) : ℝ ⊕ Test N m :=
  (minimumWeightWires B.mark base v).elim Sum.inl (retainedTestWires j ignored base scale)

noncomputable def retainedBoardWeight (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N)) (base scale : ℝ)
    (x : Test N m → Bool) (v : ↥B.board) : ℝ :=
  (retainedBoardWires B j ignored base scale v).elim id (minimumProbe base scale x)

theorem retainedBoardWeight_as_penalty (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N)) (base scale : ℝ)
    (x : Test N m → Bool) (v : ↥B.board) :
    retainedBoardWeight B j ignored base scale x v = base +
      (markedZeroProjection B.mark v).elim id
        (fun e => retainedTestWeight j ignored base scale x e - base) := by
  unfold retainedBoardWeight retainedBoardWires minimumWeightWires markedZeroProjection
  simp only [Function.comp_apply]
  cases BinaryWeights.markedOneProjection B.mark v with
  | inl _ => simp
  | inr e =>
    change retainedTestWeight j ignored base scale x e =
      base + (retainedTestWeight j ignored base scale x e - base)
    ring

theorem retainedBoardWeight_levels (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N)) (base scale : ℝ)
    (x : Test N m → Bool) (v : ↥B.board) :
    retainedBoardWeight B j ignored base scale x v = base ∨
      retainedBoardWeight B j ignored base scale x v = base+scale := by
  classical
  unfold retainedBoardWeight retainedBoardWires minimumWeightWires
  simp only [Function.comp_apply]
  cases markedZeroProjection B.mark v with
  | inl _ => exact Or.inl rfl
  | inr e =>
    by_cases drop : e.1 ∈ ignored
    · simp [retainedTestWires, drop]
    · by_cases hit : ∃ t, embedTests N j t = e
      · simpa [retainedTestWires, drop, hit] using
          minimumProbe_levels base scale x (Classical.choose hit)
      · simp [retainedTestWires, drop, hit]

/-- The designated ordinary inputs and their complemented copies are fixed. -/
theorem retainedBoardWires_constant_on (B : PartiteMarkedBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (ignored : Finset (PartPair N)) (base scale : ℝ)
    (bad : Finset ↥B.board)
    (avoids : ∀ e : Test N m, e.1 ∉ ignored → B.mark (embedTests N j e) ∉ bad) :
    ∀ v ∈ bad, ∃ constant, retainedBoardWires B j ignored base scale v = .inl constant := by
  classical
  intro v inBad
  by_cases marked : ∃ e, B.mark e = v
  · obtain ⟨e, rfl⟩ := marked
    rw [retainedBoardWires, BinaryWeights.minimumWeightWires_at_mark, Sum.elim_inr]
    by_cases drop : e.1 ∈ ignored
    · exact ⟨base, retainedTestWires_ignored j ignored base scale e drop⟩
    · have miss : ¬∃ t, embedTests N j t = e := by
        rintro ⟨t, rfl⟩
        exact avoids t drop inBad
      exact ⟨base+scale, retainedTestWires_unmapped j ignored base scale e drop miss⟩
  · exact ⟨base, by
      simp [retainedBoardWires, minimumWeightWires, markedZeroProjection,
        BinaryWeights.markedOneProjection, marked]⟩

end PEqualNP.SparsePartite.Collision
