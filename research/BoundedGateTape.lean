import PEqualNP.Outside.L_lib_823

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp)

variable {ι : Type} {L a : ℕ}

/-- Compile each line once, retaining the raw inputs and the earlier line outputs as wires. -/
theorem cmp_gateTape (F : (ι → Bool) → Fin L → Bool)
    (G : (i : Fin L) → ((ι ⊕ Fin i.val) → Bool) → Bool)
    (compiled : ∀ i, Cb (ι ⊕ Fin i.val) a (G i))
    (correct : ∀ X i, G i (Sum.elim X (fun j => F X (j.castLE i.isLt.le))) = F X i) :
    Cmp ι (Fin L) (L*a) F := by
  have compiledPrefix (r : ℕ) (within : r ≤ L) :
      Cmp ι (Fin r) (r*a) (fun X j => F X (j.castLE within)) := by
    induction r with
    | zero =>
      let empty : Fin 0 → ι := Fin.elim0
      rw [Nat.zero_mul]
      exact (Cmp.wire empty).congr (fun _ j => Fin.elim0 j)
    | succ r ih =>
      let i : Fin L := ⟨r, by omega⟩
      let ports : Fin (r+1) → (ι ⊕ Fin r) ⊕ Unit :=
        Fin.lastCases (.inr ()) (fun j => .inl (.inr j))
      have prior := ih i.isLt.le
      have attached := prior.keep.comp ((compiled i).keep.comp (Cmp.wire ports))
      rw [Nat.succ_mul]
      apply (attached.mono (by simp)).congr
      intro X j
      refine Fin.lastCases (motive := fun k =>
        Sum.elim (Sum.elim X (fun j => F X (j.castLE i.isLt.le)))
          (fun _ : Unit => G i (Sum.elim X (fun j => F X (j.castLE i.isLt.le))))
          (ports k) = F X (k.castLE within)) ?_ ?_ j
      · have index : (Fin.last r).castLE within = i := Fin.ext rfl
        simpa only [ports,Fin.lastCases_last,Sum.elim_inr,index] using correct X i
      · intro k
        simp only [ports,Fin.lastCases_castSucc,Sum.elim_inl,Sum.elim_inr]
        rfl
  exact (compiledPrefix L le_rfl).congr (fun _ _ => rfl)

theorem cmp_of_gateTape (F : (ι → Bool) → Fin L → Bool)
    (localCircuit : ∀ i : Fin L, ∃ G : ((ι ⊕ Fin i.val) → Bool) → Bool,
      Cb (ι ⊕ Fin i.val) a G ∧
        ∀ X, G (Sum.elim X (fun j => F X (j.castLE i.isLt.le))) = F X i) :
    Cmp ι (Fin L) (L*a) F := by
  choose G compiled correct using localCircuit
  exact cmp_gateTape F G compiled (fun X i => correct i X)

end PEqualNP.ResolutionCover.SliceComparator
