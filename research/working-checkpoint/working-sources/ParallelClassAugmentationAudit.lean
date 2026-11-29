import Mathlib.Combinatorics.SimpleGraph.Basic
import PEqualNP.Outside.L_meta_2103

/-
Adding edges within parallel line classes

Keep the point-line incidence edges. Add a graph on the line vertices,
with edges only between lines of the same parallel class.
If the incidence graph is quadrangle-free and the added graph has no
triangles or quadrangles, the resulting graph has the same girth bound.

An incidence detector can be combined with an exact detector for the
added edges using one extra OR gate. If the former is sound only up to
a line budget, it suffices to bound independent sets of the added graph
by that budget. Bounds per class add. Each triangle-free class of size
m needs an independent-set bound a with m at most a(a+1).
-/

namespace PEqualNP.GirthParallel

variable {P L T : Type*}

/-- Retain all incidences, add the edges of `K` between lines, and leave points independent. -/
def augment (I : P → L → Prop) (K : SimpleGraph L) : SimpleGraph (P ⊕ L) where
  Adj u v :=
    match u, v with
    | .inl _, .inl _ => False
    | .inl p, .inr l => I p l
    | .inr l, .inl p => I p l
    | .inr l, .inr m => K.Adj l m
  symm := ⟨by
    intro a b hab
    cases a <;> cases b
    · exact hab
    · exact hab
    · exact hab
    · exact K.adj_symm hab⟩
  loopless := ⟨by
    intro a haa
    cases a
    · exact haa
    · exact K.irrefl haa⟩

variable {I : P → L → Prop} {K : SimpleGraph L} {tag : L → T}

/-- Lines in a class meet at a point only if they are the same line. -/
def SeparatedClasses (I : P → L → Prop) (tag : L → T) : Prop :=
  ∀ {p l m}, I p l → I p m → tag l = tag m → l = m

/-- All added line edges stay within one class. -/
def WithinClasses (K : SimpleGraph L) (tag : L → T) : Prop :=
  ∀ {l m}, K.Adj l m → tag l = tag m

theorem augment_triangleFree
    (separated : SeparatedClasses I tag) (within : WithinClasses K tag)
    (triangleK : ∀ a b c, K.Adj a b → K.Adj b c → ¬ K.Adj c a) :
    ∀ a b c, (augment I K).Adj a b → (augment I K).Adj b c → ¬ (augment I K).Adj c a := by
  have mixed {p : P} {l m : L} (hpl : I p l) (hlm : K.Adj l m) (hpm : I p m) : False :=
    K.ne_of_adj hlm (separated hpl hpm (within hlm))
  intro a b c hab hbc hca
  cases a <;> cases b <;> cases c
  · exact hab
  · exact hab
  · exact hca
  · exact mixed hab hbc hca
  · exact hbc
  · exact mixed hbc hca hab
  · exact mixed hca hab hbc
  · exact triangleK _ _ _ hab hbc hca

/-- Every four-edge closed walk repeats one of its opposite vertices. -/
theorem augment_noFourCycle
    (separated : SeparatedClasses I tag) (within : WithinClasses K tag)
    (fourI : ∀ (p q : P) (l m : L), I p l → I q l → I q m → I p m → p = q ∨ l = m)
    (fourK : ∀ a b c d, K.Adj a b → K.Adj b c → K.Adj c d → K.Adj d a → a = c ∨ b = d) :
    ∀ a b c d, (augment I K).Adj a b → (augment I K).Adj b c →
      (augment I K).Adj c d → (augment I K).Adj d a → a = c ∨ b = d := by
  have mixed {p : P} {l m n : L} (hpl : I p l) (hlm : K.Adj l m)
      (hmn : K.Adj m n) (hpn : I p n) : l = n :=
    separated hpl hpn ((within hlm).trans (within hmn))
  intro a b c d hab hbc hcd hda
  cases a <;> cases b <;> cases c <;> cases d
  · exact False.elim hab
  · exact False.elim hab
  · exact False.elim hab
  · exact False.elim hab
  · exact False.elim hcd
  · rcases fourI _ _ _ _ hab hbc hcd hda with h | h
    · exact Or.inl (congrArg Sum.inl h)
    · exact Or.inr (congrArg Sum.inr h)
  · exact False.elim hda
  · exact Or.inr (congrArg Sum.inr (mixed hab hbc hcd hda))
  · exact False.elim hbc
  · exact False.elim hbc
  · rcases fourI _ _ _ _ hab hda hcd hbc with h | h
    · exact Or.inr (congrArg Sum.inl h)
    · exact Or.inl (congrArg Sum.inr h)
  · exact Or.inl (congrArg Sum.inr (mixed hbc hcd hda hab).symm)
  · exact False.elim hcd
  · exact Or.inr (congrArg Sum.inr (mixed hcd hda hab hbc).symm)
  · exact Or.inl (congrArg Sum.inr (mixed hda hab hbc hcd))
  · rcases fourK _ _ _ _ hab hbc hcd hda with h | h
    · exact Or.inl (congrArg Sum.inr h)
    · exact Or.inr (congrArg Sum.inr h)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The selected vertices contain the endpoints of an edge. -/
def selectsEdge {V : Type*} (G : SimpleGraph V) (x : V → Bool) : Prop :=
  ∃ a b, G.Adj a b ∧ x a = true ∧ x b = true

/-- The selected points and lines contain an incident pair. -/
def selectsIncidence (I : P → L → Prop) (x : P ⊕ L → Bool) : Prop :=
  ∃ p l, I p l ∧ x (.inl p) = true ∧ x (.inr l) = true

/-- The line vertices selected by the input. -/
def selectedLines [Fintype L] (x : P ⊕ L → Bool) : Finset L :=
  Finset.univ.filter fun l => x (.inr l) = true

/-- The line graph has no edge with both endpoints in the set. -/
def lineIndependent (K : SimpleGraph L) (S : Finset L) : Prop :=
  ∀ l ∈ S, ∀ m ∈ S, ¬ K.Adj l m

theorem selectsEdge_augment (x : P ⊕ L → Bool) :
    selectsEdge (augment I K) x ↔ selectsIncidence I x ∨ selectsEdge K (x ∘ Sum.inr) := by
  constructor
  · rintro ⟨(p | l), (q | m), edge, ha, hb⟩
    · exact False.elim edge
    · exact Or.inl ⟨p, m, edge, ha, hb⟩
    · exact Or.inl ⟨q, l, edge, hb, ha⟩
    · exact Or.inr ⟨l, m, edge, ha, hb⟩
  · rintro (⟨p, l, edge, ha, hb⟩ | ⟨l, m, edge, ha, hb⟩)
    · exact ⟨.inl p, .inr l, edge, ha, hb⟩
    · exact ⟨.inr l, .inr m, edge, ha, hb⟩

theorem independent_selectedLines [Fintype L] {x : P ⊕ L → Bool} :
    lineIndependent K (selectedLines x) ↔ ¬ selectsEdge K (x ∘ Sum.inr) := by
  classical
  simp only [lineIndependent, selectedLines, Finset.mem_filter, Finset.mem_univ, true_and,
    selectsEdge, Function.comp_apply]
  constructor
  · rintro independent ⟨l, m, edge, hl, hm⟩
    exact independent l hl m hm edge
  · intro noEdge l hl m hm edge
    exact noEdge ⟨l, m, edge, hl, hm⟩

/-- A cap valid separately on each class bounds the total number of independent lines. -/
theorem card_le_sum_of_class_caps [Fintype T] (tag : L → T) (cap : T → ℕ) {S : Finset L}
    (independent : lineIndependent K S)
    (bound : ∀ t (A : Finset L), lineIndependent K A →
      (∀ l ∈ A, tag l = t) → A.card ≤ cap t) :
    S.card ≤ ∑ t, cap t := by
  classical
  calc
    S.card = ∑ t : T, (S.filter (fun l => tag l = t)).card := by
      symm
      simpa using Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset T) tag
    _ ≤ ∑ t, cap t := by
      apply Finset.sum_le_sum
      intro t _
      exact bound t _ (fun l hl m hm => independent l (Finset.mem_filter.mp hl).1
        m (Finset.mem_filter.mp hm).1) (fun l hl => (Finset.mem_filter.mp hl).2)

/-- Appending the detector of line edges gives an exact detector of the augmented graph if
every incidence-free input accepted by the incidence circuit contains an added line edge. -/
theorem lift_with_line_detector {n : ℕ} (index : P ⊕ L ≃ Fin n)
    (C D : Circuit) (allowedC : Monotone2 C) (allowedD : Monotone2 D)
    (complete : ∀ x, selectsIncidence I (x ∘ index) → circuitFun n C x = true)
    (detect : ∀ x, circuitFun n D x = true ↔ selectsEdge K ((x ∘ index) ∘ Sum.inr))
    (sound : ∀ x, ¬ selectsEdge K ((x ∘ index) ∘ Sum.inr) →
      circuitFun n C x = true → selectsIncidence I (x ∘ index)) :
    ∃ A : Circuit, Monotone2 A ∧ A.size = C.size + D.size + 1 ∧
      ∀ x, circuitFun n A x = true ↔ selectsEdge (augment I K) (x ∘ index) := by
  let A := PEqualNP.Outside.L_meta_2103.comb n n id C D
  refine ⟨A, PEqualNP.Outside.L_meta_2103.mono n n id C D allowedC allowedD, ?_, ?_⟩
  · simp only [A, PEqualNP.Outside.L_meta_2103.comb, Circuit.size, List.length_append,
      List.length_map, List.length_singleton]
    omega
  · intro x
    have value : circuitFun n A x = (circuitFun n C x || circuitFun n D x) :=
      PEqualNP.Outside.L_meta_2103.main n n id C D x
    rw [value, Bool.or_eq_true, selectsEdge_augment, detect]
    constructor
    · rintro (hx | hx)
      · by_cases h : selectsEdge K ((x ∘ index) ∘ Sum.inr)
        · exact Or.inr h
        · exact Or.inl (sound x h hx)
      · exact Or.inr hx
    · exact Or.imp (complete x) id

/-- If independent line sets stay within the promise, a sparse detector lifts to an exact
monotone circuit for the augmented graph for just one extra OR gate beyond the two detectors. -/
theorem lift_capped_incidence [Fintype L] {n limit : ℕ} (index : P ⊕ L ≃ Fin n)
    (C D : Circuit) (allowedC : Monotone2 C) (allowedD : Monotone2 D)
    (complete : ∀ x, selectsIncidence I (x ∘ index) → circuitFun n C x = true)
    (sparseSound : ∀ x, (selectedLines (x ∘ index)).card ≤ limit →
      circuitFun n C x = true → selectsIncidence I (x ∘ index))
    (detect : ∀ x, circuitFun n D x = true ↔ selectsEdge K ((x ∘ index) ∘ Sum.inr))
    (cap : ∀ S : Finset L, lineIndependent K S → S.card ≤ limit) :
    ∃ A : Circuit, Monotone2 A ∧ A.size = C.size + D.size + 1 ∧
      ∀ x, circuitFun n A x = true ↔ selectsEdge (augment I K) (x ∘ index) := by
  apply lift_with_line_detector index C D allowedC allowedD complete detect
  intro x noLineEdge accepted
  exact sparseSound x (cap _ (independent_selectedLines.mpr noLineEdge)) accepted

/-- A triangle-free class with independent-set cap `cap` has at most `cap (cap+1)` lines.
Both a maximum independent set and the open neighborhood of each of its vertices are
independent. The corresponding closed neighborhoods cover the class. -/
theorem card_le_of_triangleFree_class_cap (R : Finset L) (cap : ℕ)
    (triangleK : ∀ a b c, K.Adj a b → K.Adj b c → ¬ K.Adj c a)
    (bound : ∀ A : Finset L, A ⊆ R → lineIndependent K A → A.card ≤ cap) :
    R.card ≤ cap * (cap + 1) := by
  classical
  let candidates := R.powerset.filter (lineIndependent K)
  have nonempty : candidates.Nonempty := ⟨∅, by simp [candidates, lineIndependent]⟩
  obtain ⟨S, candidate, maximum⟩ := Finset.exists_max_image candidates Finset.card nonempty
  have carried : S ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp candidate).1
  have independent : lineIndependent K S := (Finset.mem_filter.mp candidate).2
  let neighbors (v : L) := R.filter (K.Adj v)
  have neighborBound (v : L) : (neighbors v).card ≤ cap := by
    apply bound _ (Finset.filter_subset _ _)
    intro a ha b hb edge
    exact triangleK v a b (Finset.mem_filter.mp ha).2 edge
      (K.adj_symm (Finset.mem_filter.mp hb).2)
  have covers : R ⊆ S.biUnion (fun v => insert v (neighbors v)) := by
    intro a ha
    by_cases haS : a ∈ S
    · exact Finset.mem_biUnion.mpr ⟨a, haS, Finset.mem_insert_self _ _⟩
    · by_contra no
      have noNeighbor (v : L) (hv : v ∈ S) : ¬ K.Adj a v := by
        intro edge
        exact no (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨ha, K.adj_symm edge⟩)⟩)
      have enlarged : lineIndependent K (insert a S) := by
        intro b hb c hc edge
        rcases Finset.mem_insert.mp hb with rfl | hbS
        · rcases Finset.mem_insert.mp hc with rfl | hcS
          · exact K.irrefl edge
          · exact noNeighbor _ hcS edge
        · rcases Finset.mem_insert.mp hc with rfl | hcS
          · exact noNeighbor _ hbS (K.adj_symm edge)
          · exact independent _ hbS _ hcS edge
      have bigger : (insert a S).card ≤ S.card :=
        maximum _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          · exact carried hv), enlarged⟩)
      rw [Finset.card_insert_of_notMem haS] at bigger
      omega
  calc
    R.card ≤ (S.biUnion (fun v => insert v (neighbors v))).card := Finset.card_le_card covers
    _ ≤ ∑ v ∈ S, (insert v (neighbors v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, (cap + 1) := by
      exact Finset.sum_le_sum fun v _ => (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (neighborBound v) _)
    _ = S.card * (cap + 1) := by simp
    _ ≤ cap * (cap + 1) := Nat.mul_le_mul_right _ (bound S carried independent)

end PEqualNP.GirthParallel

#print axioms PEqualNP.GirthParallel.augment_triangleFree
#print axioms PEqualNP.GirthParallel.augment_noFourCycle
#print axioms PEqualNP.GirthParallel.lift_with_line_detector
#print axioms PEqualNP.GirthParallel.lift_capped_incidence
#print axioms PEqualNP.GirthParallel.card_le_sum_of_class_caps
#print axioms PEqualNP.GirthParallel.card_le_of_triangleFree_class_cap
