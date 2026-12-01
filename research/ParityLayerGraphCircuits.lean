import ParityAsLayeredGraph

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb Cmp cmp_counter cnt)

variable {n g : ℕ} {f : LayeredWord n → Bool}

theorem cb_parityLayerGraph_start (f : LayeredWord n → Bool) :
    Cb (Fin n) (2*n+1) (parityLayerGraph f).start := by
  classical
  have all := Cb.bigAnd (fun j : Fin n => (Cb.var j).not)
  rw [Fintype.card_fin] at all
  apply (all.mono (by omega)).congr
  intro X
  apply Bool.eq_iff_iff.mpr
  simp [parityLayerGraph,funext_iff]

theorem cb_parityLayerGraph_finish (f : LayeredWord n → Bool) :
    Cb (Fin n) (n+1) (parityLayerGraph f).finish := by
  classical
  have all := Cb.bigAnd (fun j : Fin n => Cb.var j)
  rw [Fintype.card_fin] at all
  apply (all.mono (by omega)).congr
  intro X
  apply Bool.eq_iff_iff.mpr
  simp [parityLayerGraph,funext_iff]

private theorem cb_weightEquals (n : ℕ) (k : Fin (n+1)) :
    Cb (Fin n) ((n+1)*((n+1)*6)) (fun X => decide (hammingWeight X = k.val)) := by
  have read := Cb.comp (cmp_counter n n) (Cb.var (Fin.last n,k))
  rw [Nat.add_zero] at read
  apply read.congr
  intro X
  have count : cnt X (Fin.last n).val = hammingWeight X := by
    unfold cnt hammingWeight
    congr 1
    ext j
    simp
  change decide (cnt X (Fin.last n).val = k.val) = _
  rw [count]

private theorem cb_fixedPolarity {ι : Type} {F : (ι → Bool) → Bool}
    (source : Cb ι g F) (bit : Bool) : Cb ι (g+1) (fun X => decide (F X = bit)) := by
  cases bit
  · exact source.not.congr (fun X => by cases F X <;> rfl)
  · exact (source.mono (Nat.le_succ g)).congr (fun X => by cases F X <;> rfl)

private theorem cb_coordinateOrder (n : ℕ) :
    Cb (Fin n ⊕ Fin n) (3*n+1) (fun X => decide (∀ j, X (.inl j) ≤ X (.inr j))) := by
  let coordinate (j : Fin n) (X : (Fin n ⊕ Fin n) → Bool) := !(X (.inl j)) || X (.inr j)
  have check (j : Fin n) : Cb (Fin n ⊕ Fin n) 2 (coordinate j) :=
    (Cb.var (Sum.inl j)).not.or (Cb.var (Sum.inr j))
  have all := Cb.bigAnd check
  rw [Fintype.card_fin] at all
  apply (all.mono (by omega)).congr
  intro X
  have ordered (a b : Bool) : ((!a) || b) = true ↔ a ≤ b := by cases a <;> cases b <;> decide
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,coordinate,ordered]

theorem parityLayerGraph_edge_true_iff (i : Fin n) (X Y : LayeredWord n) :
    (parityLayerGraph f).edge i X Y = true ↔
      hammingWeight X = i.val ∧ hammingWeight Y = i.val+1 ∧ X ≤ Y ∧
        f X = decide (i.val%2=0) ∧ f Y = decide ((i.val+1)%2=0) := by
  classical
  constructor
  · intro accepted
    have step : hammingWeight X = i.val ∧ ParityStep f X Y := of_decide_eq_true accepted
    obtain ⟨weightX,ordered,next,parityX,parityY⟩ := step
    have weightY : hammingWeight Y = i.val+1 := next.trans (congrArg (·+1) weightX)
    exact ⟨weightX,weightY,ordered,by simpa only [OnParity,weightX] using parityX,
      by simpa only [OnParity,weightY] using parityY⟩
  · rintro ⟨weightX,weightY,ordered,parityX,parityY⟩
    have step : ParityStep f X Y :=
      ⟨ordered,by rw [weightX,weightY],by simpa only [OnParity,weightX] using parityX,
        by simpa only [OnParity,weightY] using parityY⟩
    exact decide_eq_true (show hammingWeight X = i.val ∧ ParityStep f X Y from ⟨weightX,step⟩)

def parityLayerGraphEdgeBudget (n g : ℕ) : ℕ := 2*((n+1)*((n+1)*6))+2*g+3*n+7

/-- The layer index fixes both weights and both required parity values. -/
theorem cb_parityLayerGraph_edge (source : Cb (Fin n) g f) (i : Fin n) :
    Cb (Fin n ⊕ Fin n) (parityLayerGraphEdgeBudget n g)
      (fun w => (parityLayerGraph f).edge i (w ∘ Sum.inl) (w ∘ Sum.inr)) := by
  let ports := Fin n ⊕ Fin n
  have weightX : Cb ports ((n+1)*((n+1)*6))
      (fun w => decide (hammingWeight (w ∘ Sum.inl) = i.val)) :=
    Cmp.sel Sum.inl (cb_weightEquals n i.castSucc)
  have weightY : Cb ports ((n+1)*((n+1)*6))
      (fun w => decide (hammingWeight (w ∘ Sum.inr) = i.val+1)) :=
    Cmp.sel Sum.inr (cb_weightEquals n i.succ)
  have order := cb_coordinateOrder n
  have parityX : Cb ports (g+1) (fun w => decide (f (w ∘ Sum.inl) = decide (i.val%2=0))) :=
    Cmp.sel Sum.inl (cb_fixedPolarity source (decide (i.val%2=0)))
  have parityY : Cb ports (g+1) (fun w => decide (f (w ∘ Sum.inr) = decide ((i.val+1)%2=0))) :=
    Cmp.sel Sum.inr (cb_fixedPolarity source (decide ((i.val+1)%2=0)))
  have joined := (((weightX.and weightY).and order).and parityX).and parityY
  apply (joined.mono (S':=parityLayerGraphEdgeBudget n g) (by unfold parityLayerGraphEdgeBudget; omega)).congr
  intro w
  apply Bool.eq_iff_iff.mpr
  rw [parityLayerGraph_edge_true_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  rfl

end PEqualNP.ResolutionCover.SliceComparator
