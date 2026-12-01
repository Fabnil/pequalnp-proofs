import EvenRailTarget
import LayeredRailTargetCircuits
import ParityWitnessGraph

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb fa_listOr)

variable {m L p : ℕ}

private theorem cb_railGroupCount (g : RailGroup m L p) (k : ℕ) :
    Cb (Fin (2*m*(L+1)+p)) 4 (fun X => decide (railProfile X g = k)) := by
  rcases g with ⟨i,j⟩ | j
  · let left := Cb.var (layerDataPort (p:=p) i j 0)
    let right := Cb.var (layerDataPort (p:=p) i j 1)
    match k with
    | 0 =>
      apply ((left.or right).not.mono (S':=4) (by decide)).congr
      intro X
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      simp only [railProfile]
      cases X (layerDataPort i j 0) <;> cases X (layerDataPort i j 1) <;> decide
    | 1 =>
      apply (left.xor right).congr
      intro X
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      simp only [railProfile]
      cases X (layerDataPort i j 0) <;> cases X (layerDataPort i j 1) <;> decide
    | 2 =>
      apply ((left.and right).mono (S':=4) (by decide)).congr
      intro X
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      simp only [railProfile]
      cases X (layerDataPort i j 0) <;> cases X (layerDataPort i j 1) <;> decide
    | k+3 =>
      apply ((Cb.const false).mono (S':=4) (by decide)).congr
      intro X
      have cap : railProfile X (.inl (i,j)) ≤ 2 := by
        simp only [railProfile]
        cases X (layerDataPort i j 0) <;> cases X (layerDataPort i j 1) <;> decide
      symm
      exact decide_eq_false (by omega)
  · let bit := Cb.var (layerPadPort (m:=m) (L:=L) j)
    match k with
    | 0 =>
      apply (bit.not.mono (S':=4) (by decide)).congr
      intro X
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      simp only [railProfile]
      cases X (layerPadPort j) <;> decide
    | 1 =>
      apply (bit.mono (S':=4) (by decide)).congr
      intro X
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      simp only [railProfile]
      cases X (layerPadPort j) <;> decide
    | k+2 =>
      apply ((Cb.const false).mono (S':=4) (by decide)).congr
      intro X
      have cap : railProfile X (.inr j) ≤ 1 := by
        simp only [railProfile]
        cases X (layerPadPort j) <;> decide
      symm
      exact decide_eq_false (by omega)

def railProfileCircuitBudget (m L p : ℕ) : ℕ := 5*((L+1)*m+p)+1

/-- The test computes one fixed count in each pair of rails or padding bit. -/
theorem cb_railProfileEq (P : RailGroup m L p → ℕ) :
    Cb (Fin (2*m*(L+1)+p)) (railProfileCircuitBudget m L p)
      (fun X => decide (railProfile X = P)) := by
  classical
  have all := Cb.bigAnd (fun g => cb_railGroupCount g (P g))
  have count : Fintype.card (RailGroup m L p) = (L+1)*m+p := by simp [RailGroup]
  rw [count] at all
  apply (all.mono (S':=railProfileCircuitBudget m L p) (by unfold railProfileCircuitBudget; omega)).congr
  intro X
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using
    (funext_iff : railProfile X = P ↔ ∀ g, railProfile X g = P g).symm

def evenRailShapeBudget (m L p : ℕ) : ℕ :=
  (2+2*L)*((L+1)*m+p+1)*(railProfileCircuitBudget m L p+1)+1

theorem cb_evenRailShapeBit (m L p : ℕ) :
    Cb (Fin (2*m*(L+1)+p)) (evenRailShapeBudget m L p) (evenRailShapeBit (m:=m) (L:=L) (p:=p)) := by
  classical
  let branch (s : RailStop m L p) (X : LayerRailWord m L p) : Bool :=
    if hammingWeight (railTemplate s)%2 = 0 then decide (railProfile X = railProfile (railTemplate s))
    else false
  have each (s : RailStop m L p) : Cb (Fin (2*m*(L+1)+p)) (railProfileCircuitBudget m L p) (branch s) := by
    by_cases keep : hammingWeight (railTemplate s)%2 = 0
    · simpa only [branch, ite_eq_left keep] using cb_railProfileEq (railProfile (railTemplate s))
    · simpa only [branch, ite_eq_right keep] using
        (Cb.const (ι:=Fin (2*m*(L+1)+p)) false).mono (by unfold railProfileCircuitBudget; omega)
  have joined := Cb.bigOr each
  have count : Fintype.card (RailStop m L p) = (2+2*L)*((L+1)*m+p+1) := by
    simp [RailStop, Nat.two_mul]
  rw [count] at joined
  apply joined.congr
  intro X
  apply Bool.eq_iff_iff.mpr
  rw [evenRailShapeBit_true_iff]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨s,accepted⟩
    by_cases keep : hammingWeight (railTemplate s)%2 = 0
    · exact ⟨s,keep,by simpa only [branch,ite_eq_left keep,decide_eq_true_eq] using accepted⟩
    · simp [branch, keep] at accepted
  · rintro ⟨s,keep,same⟩
    exact ⟨s,by simp [branch,keep,same]⟩

def evenRailTargetBudget (m L p g h e : ℕ) : ℕ :=
  evenRailShapeBudget m L p + layerRailTargetBudget m L p g h e + 1

theorem cb_evenRailTarget (G : LayeredCutGraph m L) {g h e : ℕ}
    (start : Cb (Fin m) g G.start) (finish : Cb (Fin m) h G.finish)
    (edges : ∀ i : Fin L, Cb (Fin m ⊕ Fin m) e
      (fun X => G.edge i (X ∘ Sum.inl) (X ∘ Sum.inr))) :
    Cb (Fin (2*m*(L+1)+p)) (evenRailTargetBudget m L p g h e) (evenRailTarget (p:=p) G) :=
  (cb_evenRailShapeBit m L p).and (cb_layerRailTarget G start finish edges)

namespace ParityWitnessGraph

private theorem cb_literal {V : Type} (l : V × Bool) :
    Cb V 1 (fun x => decide (x l.1 = l.2)) := by
  rcases l with ⟨j,b⟩
  cases b
  · exact (Cb.var j).not.congr (fun x => by cases x j <;> rfl)
  · exact ((Cb.var j).mono (Nat.zero_le 1)).congr (fun x => by cases x j <;> rfl)

private theorem cb_clause {V : Type} (C : List (V × Bool)) :
    Cb V (C.length * 2 + 1) (fun x => decide (∃ l ∈ C, x l.1 = l.2)) := by
  apply (fa_listOr cb_literal C).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq]

open Classical in
/-- A width-three clause takes at most seven gates and the final
conjunction takes one gate per clause plus the seed. -/
theorem cb_cnf {V : Type} (F : CNF V) (narrow : ∀ C ∈ F, C.length ≤ 3) :
    Cb V (8*F.length+1) (fun x => decide (Holds x F)) := by
  classical
  have each (i : Fin F.length) : Cb V 7 (fun x => decide (∃ l ∈ F.get i, x l.1 = l.2)) :=
    (cb_clause (F.get i)).mono (by
      have cap := narrow (F.get i) (List.mem_iff_get.mpr ⟨i,rfl⟩)
      omega)
  have all := Cb.bigAnd each
  rw [Fintype.card_fin] at all
  apply (all.mono (S':=8*F.length+1) (by omega)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold Holds
  constructor
  · intro accept C member
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
    exact accept i
  · intro accept i
    exact accept _ (List.mem_iff_get.mpr ⟨i,rfl⟩)

theorem cb_start (b : ℕ) : Cb (Fin (width b)) 1 (graph b).start :=
  Cb.const true

theorem cb_finish (b : ℕ) : Cb (Fin (width b)) 1 (graph b).finish :=
  Cb.const true

def edgeGateBudget (b : ℕ) : ℕ := 8*(6*b+2)+1

theorem cb_edge {b : ℕ} (i : Fin 6) :
    Cb (Fin (width b) ⊕ Fin (width b)) (edgeGateBudget b)
      (fun X => (graph b).edge i (X ∘ Sum.inl) (X ∘ Sum.inr)) := by
  have compiled := cb_cnf (edgeCNF b i) (edgeCNF_width i)
  refine (compiled.mono (by unfold edgeGateBudget; have := edgeCNF_count (b:=b) i; omega)).congr ?_
  intro X
  apply Bool.eq_iff_iff.mpr
  rw [edge_iff_holds_edgeCNF]
  have joined : Sum.elim (X ∘ Sum.inl) (X ∘ Sum.inr) = X := by
    funext j
    cases j <;> rfl
  simp only [joined,decide_eq_true_eq]

theorem cb_evenTarget (b p : ℕ) :
    Cb (Fin (2*width b*(6+1)+p)) (evenRailTargetBudget (width b) 6 p 1 1 (edgeGateBudget b))
      (evenRailTarget (p:=p) (graph b)) :=
  cb_evenRailTarget (graph b) (cb_start b) (cb_finish b) cb_edge

end ParityWitnessGraph

end PEqualNP.ResolutionCover.SliceComparator
