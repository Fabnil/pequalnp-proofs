import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_2057.SmallClosure

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Label := Fin 13
abbrev Assignment := Fin 26 → Bool

def incident (p l : Label) : Prop :=
  (p.val + l.val) % 13 ∈ ([0, 1, 3, 9] : List ℕ)

instance (p l : Label) : Decidable (incident p l) := by unfold incident; infer_instance

def avoiding (P : Finset Label) : Finset Label :=
  Finset.univ.filter fun l => ∀ p ∈ P, ¬ incident p l

def vector (P L : Finset Label) : Assignment := fun i =>
  if i.val < 13 then decide (Fin.ofNat 13 i.val ∈ P)
  else decide (Fin.ofNat 13 i.val ∈ L)

def Positive (C : Circuit) : Prop :=
  ∀ p l, incident p l → C.eval (List.ofFn (vector {p} {l})) = true

def Negative (C : Circuit) : Prop :=
  ∀ S : Finset Label, S.card ≤ 3 →
    C.eval (List.ofFn (vector S (avoiding S))) = false ∧
      C.eval (List.ofFn (vector (avoiding S) S)) = false

def Exact (C : Circuit) : Prop :=
  ∀ z : Assignment, C.eval (List.ofFn z) = true ↔
    ∃ p l : Label, incident p l ∧ z (Fin.castAdd 13 p) = true ∧
      z (Fin.natAdd 13 l) = true

theorem incident_symm (p l : Label) : incident p l ↔ incident l p := by
  simp only [incident, Nat.add_comm p.val l.val]

theorem mem_avoiding {P : Finset Label} {l : Label} :
    l ∈ avoiding P ↔ ∀ p ∈ P, ¬ incident p l := by
  simp [avoiding]

theorem avoiding_antitone {P Q : Finset Label} (h : P ⊆ Q) :
    avoiding Q ⊆ avoiding P := fun _ hl =>
  mem_avoiding.mpr fun p hp => mem_avoiding.mp hl p (h hp)

private def violations : Finset (Finset Label) :=
  ((Finset.univ : Finset Label).powersetCard 4).filter fun Q => 3 < (avoiding Q).card

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem violations_empty : violations = ∅ := by
  decide +kernel

/-- Four point pencils meet at least ten distinct lines. -/
theorem avoiding_card_le_three {S : Finset Label} (hS : 4 ≤ S.card) :
    (avoiding S).card ≤ 3 := by
  obtain ⟨Q, sub, hQ⟩ := Finset.exists_subset_card_eq hS
  have hlow : (avoiding Q).card ≤ 3 := by
    apply Nat.le_of_not_gt
    intro large
    have mem : Q ∈ violations := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ⟩, large⟩
    simp only [violations_empty, Finset.notMem_empty] at mem
  exact (Finset.card_le_card (avoiding_antitone sub)).trans hlow

/-- Every independent support is small on one side. -/
theorem small_side {P L : Finset Label} (independent : L ⊆ avoiding P) :
    P.card ≤ 3 ∨ L.card ≤ 3 := by
  by_cases hp : P.card ≤ 3
  · exact Or.inl hp
  · exact Or.inr ((Finset.card_le_card independent).trans (avoiding_card_le_three (by omega)))

private theorem point_index (p : Label) :
    (Fin.castAdd 13 p).val < 13 ∧ Fin.ofNat 13 (Fin.castAdd 13 p).val = p := by
  have h : ∀ u : Label, (Fin.castAdd 13 u).val < 13 ∧
      Fin.ofNat 13 (Fin.castAdd 13 u).val = u := by decide +kernel
  exact h p

private theorem line_index (l : Label) :
    ¬ (Fin.natAdd 13 l).val < 13 ∧ Fin.ofNat 13 (Fin.natAdd 13 l).val = l := by
  have h : ∀ u : Label, ¬ (Fin.natAdd 13 u).val < 13 ∧
      Fin.ofNat 13 (Fin.natAdd 13 u).val = u := by decide +kernel
  exact h l

theorem vector_point (P L : Finset Label) (p : Label) :
    vector P L (Fin.castAdd 13 p) = true ↔ p ∈ P := by
  rw [vector, ite_eq_left (point_index p).1, (point_index p).2, decide_eq_true_eq]

theorem vector_line (P L : Finset Label) (l : Label) :
    vector P L (Fin.natAdd 13 l) = true ↔ l ∈ L := by
  rw [vector, ite_eq_right (line_index l).1, (line_index l).2, decide_eq_true_eq]

theorem vector_mono {P L Q M : Finset Label} (points : P ⊆ Q) (lines : L ⊆ M) :
    ∀ i, vector P L i = true → vector Q M i = true := by
  intro i hi
  by_cases left : i.val < 13
  · simp only [vector, ite_eq_left left, decide_eq_true_eq] at hi ⊢
    exact points hi
  · simp only [vector, ite_eq_right left, decide_eq_true_eq] at hi ⊢
    exact lines hi

theorem vector_onto (z : Assignment) : ∃ P L : Finset Label, vector P L = z := by
  let P : Finset Label := Finset.univ.filter fun p => z (Fin.castAdd 13 p) = true
  let L : Finset Label := Finset.univ.filter fun l => z (Fin.natAdd 13 l) = true
  refine ⟨P, L, ?_⟩
  funext i
  refine Fin.addCases (m := 13) (n := 13) (motive := fun i => vector P L i = z i) (fun p => ?_) (fun l => ?_) i
  · apply Bool.eq_iff_iff.mpr
    rw [vector_point]
    simp [P]
  · apply Bool.eq_iff_iff.mpr
    rw [vector_line]
    simp [L]

-- The fold argument is adapted from the accepted L_meta_18912 wire monotonicity proof.
private def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private theorem append_mono (x y : List Bool) (a b : Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true)
    (hab : a = true → b = true) :
    ∀ i, (x ++ [a]).getD i false = true → (y ++ [b]).getD i false = true := by
  intro i
  by_cases hi : i < x.length
  · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by omega)]
    exact h i
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl]
    cases he : i - y.length <;> simp_all

private theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : ℕ → Bool) (h : ∀ i, x i = true → y i = true) :
    g.op.eval (g.inputs.map x) = true → g.op.eval (g.inputs.map y) = true := by
  rcases hg with hg | hg
  · simp only [hg, GateOp.eval, List.all_map, Function.comp_def, id_eq, List.all_eq_true]
    intro hx i hi
    exact h i (hx i hi)
  · simp only [hg, GateOp.eval, List.any_map, Function.comp_def, id_eq, List.any_eq_true]
    rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, h i hx⟩

private theorem run_mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (run gs x).getD i false = true → (run gs y).getD i false = true := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    change ∀ i, (run gs (x ++ [_])).getD i false = true →
      (run gs (y ++ [_])).getD i false = true
    apply ih (fun q hq => hm q (List.mem_cons_of_mem g hq)) _ _ (by simp [hl])
    exact append_mono x y _ _ hl h (gate_mono g (hm g (by simp)) _ _ h)

private theorem eval_mono {n : ℕ} (C : Circuit) (hm : Monotone2 C) (x y : Fin n → Bool)
    (h : ∀ i, x i = true → y i = true) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  apply run_mono C.gates (fun g hg => (hm g hg).1) _ _ (by simp) _ C.output
  intro i
  by_cases hi : i < n
  · simpa [List.getD_eq_getElem?_getD, hi] using h ⟨i, hi⟩
  · simp [List.getD_eq_getElem?_getD, hi]

theorem small_tests_complete (C : Circuit) (mono : Monotone2 C)
    (pos : Positive C) (neg : Negative C) : Exact C := by
  intro z
  obtain ⟨P, L, rfl⟩ := vector_onto z
  simp only [vector_point, vector_line]
  constructor
  · intro accepted
    by_contra missing
    have independent : L ⊆ avoiding P := by
      intro l hl
      exact mem_avoiding.mpr fun p hp e => missing ⟨p, l, e, hp, hl⟩
    obtain smallP | smallL := small_side independent
    · have yes := eval_mono C mono _ _
        (vector_mono Finset.Subset.rfl independent) accepted
      exact Bool.false_ne_true ((neg P smallP).1 ▸ yes)
    · have reversed : P ⊆ avoiding L := by
        intro p hp
        apply mem_avoiding.mpr
        intro l hl e
        exact mem_avoiding.mp (independent hl) p hp ((incident_symm _ _).mp e)
      have yes := eval_mono C mono _ _
        (vector_mono reversed Finset.Subset.rfl) accepted
      exact Bool.false_ne_true ((neg L smallL).2 ▸ yes)
  · rintro ⟨p, l, e, hp, hl⟩
    exact eval_mono C mono _ _
      (vector_mono (Finset.singleton_subset_iff.mpr hp) (Finset.singleton_subset_iff.mpr hl))
      (pos p l e)

theorem exact_supplies_tests (C : Circuit) (h : Exact C) : Positive C ∧ Negative C := by
  constructor
  · intro p l e
    apply (h _).mpr
    exact ⟨p, l, e, (vector_point _ _ _).mpr (by simp), (vector_line _ _ _).mpr (by simp)⟩
  · intro S _
    constructor
    · apply Bool.eq_false_iff.mpr
      intro accepted
      obtain ⟨p, l, e, hp, hl⟩ := (h _).mp accepted
      exact mem_avoiding.mp ((vector_line _ _ _).mp hl) p ((vector_point _ _ _).mp hp) e
    · apply Bool.eq_false_iff.mpr
      intro accepted
      obtain ⟨p, l, e, hp, hl⟩ := (h _).mp accepted
      exact mem_avoiding.mp ((vector_point _ _ _).mp hp) l ((vector_line _ _ _).mp hl)
        ((incident_symm _ _).mp e)

theorem tests_iff_exact (C : Circuit) (mono : Monotone2 C) :
    Positive C ∧ Negative C ↔ Exact C :=
  ⟨fun h => small_tests_complete C mono h.1 h.2, exact_supplies_tests C⟩

theorem no_size63_iff_exact :
    (¬ ∃ C : Circuit, Monotone2 C ∧ C.size ≤ 63 ∧ Positive C ∧ Negative C) ↔
      (∀ C : Circuit, Monotone2 C → Exact C → 64 ≤ C.size) := by
  constructor
  · intro lower C mono exactC
    by_contra! small
    obtain ⟨pos, neg⟩ := exact_supplies_tests C exactC
    exact lower ⟨C, mono, by omega, pos, neg⟩
  · rintro lower ⟨C, mono, small, pos, neg⟩
    have large := lower C mono (small_tests_complete C mono pos neg)
    omega

end PEqualNP.Outside.L_meta_2057.SmallClosure
