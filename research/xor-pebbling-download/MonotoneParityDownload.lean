import Mathlib
import PEqualNP.Defs.ProofComplexity

namespace MonotoneParityDownload

open PEqualNP.ProofComplexity

abbrev Assignment (V : Type) := (V × Bool) → Bool
abbrev Configuration (V : Type) := Finset (Clause (V × Bool))

def parity (a : Assignment V) (v : V) : Bool := a (v, false) ^^ a (v, true)

def ExtendsParity (C : Configuration V) (p : V → Bool) : Prop :=
  ∃ a : Assignment V, Satisfies a (C : Set _) ∧ parity a = p

inductive Vertex (X I : Type) where
  | gate
  | original (x : X)
  | extra (i : I)
  deriving DecidableEq

abbrev Formula (X I : Type) := I → Fin 3 → Literal X

def pair {V : Type} [DecidableEq V] (v : V) (s : Bool) : Clause (V × Bool) :=
  {((v, false), s), ((v, true), s)}

theorem pair_sat_iff {V : Type} [DecidableEq V] (a : Assignment V) (v : V) (s : Bool) :
    ClauseSat a (pair v s) ↔ parity a v = true ∨ a (v, false) = s := by
  have h : ClauseSat a (pair v s) ↔ a (v, false) = s ∨ a (v, true) = s := by
    simp [pair, ClauseSat]
  rw [h]
  cases h₀ : a (v, false) <;> cases h₁ : a (v, true) <;> cases s <;>
    simp [parity, h₀, h₁]

private theorem clauseSat_union {V : Type} [DecidableEq V] (a : V → Bool) (c d : Clause V) :
    ClauseSat a (c ∪ d) ↔ ClauseSat a c ∨ ClauseSat a d := by
  simp [ClauseSat, or_and_right, exists_or]

def liftLiteral [DecidableEq X] [DecidableEq I] (l : Literal X) :
    Clause (Vertex X I × Bool) := pair (.original l.1) l.2

def first [DecidableEq X] [DecidableEq I] (F : Formula X I) (i : I) :
    Clause (Vertex X I × Bool) :=
  pair .gate false ∪ (liftLiteral (F i 0) ∪ pair (.extra i) true)

def second [DecidableEq X] [DecidableEq I] (F : Formula X I) (i : I) :
    Clause (Vertex X I × Bool) :=
  pair (.extra i) false ∪ (liftLiteral (F i 1) ∪ liftLiteral (F i 2))

def initial [Fintype I] [DecidableEq X] [DecidableEq I] (F : Formula X I) :
    Configuration (Vertex X I) :=
  (Finset.univ.image (first F)) ∪ (Finset.univ.image (second F))

def download [DecidableEq X] [DecidableEq I] : Clause (Vertex X I × Bool) :=
  pair .gate true

def guardedLiteral (p : Vertex X I → Bool) (a : X → Bool) (l : Literal X) : Prop :=
  p (.original l.1) = true ∨ a l.1 = l.2

def survivingFormula (F : Formula X I) (p : Vertex X I → Bool) : Prop :=
  ∃ a : X → Bool, ∀ i, p (.extra i) = true ∨
    guardedLiteral p a (F i 0) ∨ guardedLiteral p a (F i 1) ∨ guardedLiteral p a (F i 2)

def originalSat (F : Formula X I) : Prop :=
  ∃ a : X → Bool, ∀ i, a (F i 0).1 = (F i 0).2 ∨
    a (F i 1).1 = (F i 1).2 ∨ a (F i 2).1 = (F i 2).2

private theorem initial_sat_iff [Fintype I] [DecidableEq X] [DecidableEq I]
    (F : Formula X I) (a : Assignment (Vertex X I)) :
    Satisfies a (initial F : Set _) ↔ ∀ i,
      ((parity a .gate = true ∨ a (.gate, false) = false) ∨
        guardedLiteral (parity a) (fun x => a (.original x, false)) (F i 0) ∨
        (parity a (.extra i) = true ∨ a (.extra i, false) = true)) ∧
      ((parity a (.extra i) = true ∨ a (.extra i, false) = false) ∨
        guardedLiteral (parity a) (fun x => a (.original x, false)) (F i 1) ∨
        guardedLiteral (parity a) (fun x => a (.original x, false)) (F i 2)) := by
  have hfirst (i : I) : ClauseSat a (first F i) ↔
      (parity a .gate = true ∨ a (.gate, false) = false) ∨
        guardedLiteral (parity a) (fun x => a (.original x, false)) (F i 0) ∨
        (parity a (.extra i) = true ∨ a (.extra i, false) = true) := by
    simp only [first, liftLiteral, clauseSat_union, pair_sat_iff, guardedLiteral]
  have hsecond (i : I) : ClauseSat a (second F i) ↔
      (parity a (.extra i) = true ∨ a (.extra i, false) = false) ∨
        guardedLiteral (parity a) (fun x => a (.original x, false)) (F i 1) ∨
        guardedLiteral (parity a) (fun x => a (.original x, false)) (F i 2) := by
    simp only [second, liftLiteral, clauseSat_union, pair_sat_iff, guardedLiteral]
  constructor
  · intro h i
    exact ⟨(hfirst i).mp (h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))),
      (hsecond i).mp (h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))⟩
  · intro h c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      exact (hfirst i).mpr (h i).1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      exact (hsecond i).mpr (h i).2

private def liftOrientation (p o : V → Bool) : Assignment V :=
  fun q => if q.2 then o q.1 ^^ p q.1 else o q.1

private theorem parity_liftOrientation (p o : V → Bool) : parity (liftOrientation p o) = p := by
  funext v
  cases h : p v <;> cases h' : o v <;> simp [parity, liftOrientation, h, h']

theorem initial_extends_all [Fintype I] [DecidableEq X] [DecidableEq I]
    (F : Formula X I) (p : Vertex X I → Bool) : ExtendsParity (initial F) p := by
  let a := liftOrientation p (fun _ => false)
  refine ⟨a, (initial_sat_iff F a).mpr ?_, parity_liftOrientation _ _⟩
  intro i
  exact ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl)⟩

theorem download_is_fresh [Fintype I] [DecidableEq X] [DecidableEq I] (F : Formula X I) :
    download ∉ initial F := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have hm : ((Vertex.gate, false), false) ∈ first F i := by simp [first, pair]
    rw [hi] at hm
    simp [download, pair] at hm
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have hm : ((Vertex.extra i, false), false) ∈ second F i := by simp [second, pair]
    rw [hi] at hm
    simp [download, pair] at hm

theorem exact_download_response [Fintype I] [DecidableEq X] [DecidableEq I]
    (F : Formula X I) (p : Vertex X I → Bool) :
    ExtendsParity (insert download (initial F)) p ↔ p .gate = true ∨ survivingFormula F p := by
  classical
  constructor
  · rintro ⟨a, ha, hp⟩
    have hg := (pair_sat_iff a .gate true).mp (ha download (Finset.mem_insert_self _ _))
    have hC : Satisfies a (initial F : Set _) := fun c hc =>
      ha c (Finset.mem_insert_of_mem hc)
    have htests := (initial_sat_iff F a).mp hC
    rw [hp] at hg htests
    rcases hg with h | h
    · exact Or.inl h
    · by_cases hg : p .gate = true
      · exact Or.inl hg
      · right
        refine ⟨fun x => a (.original x, false), ?_⟩
        intro i
        have hi := htests i
        cases hz : a (.extra i, false) <;> simp_all <;> tauto
  · rintro (hgate | ⟨a, ha⟩)
    · obtain ⟨b, hb, hp⟩ := initial_extends_all F p
      refine ⟨b, ?_, hp⟩
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact (pair_sat_iff b .gate true).mpr (Or.inl (by rw [hp, hgate]))
      · exact hb c hc
    · let o : Vertex X I → Bool := fun v => match v with
        | .gate => true
        | .original x => a x
        | .extra i => if guardedLiteral p a (F i 0) then false else true
      let b := liftOrientation p o
      have hb : parity b = p := parity_liftOrientation _ _
      have tests : Satisfies b (initial F : Set _) := by
        apply (initial_sat_iff F b).mpr
        intro i
        rw [hb]
        change ((p .gate = true ∨ true = false) ∨ guardedLiteral p a (F i 0) ∨
          (p (.extra i) = true ∨ (if guardedLiteral p a (F i 0) then false else true) = true)) ∧
          ((p (.extra i) = true ∨ (if guardedLiteral p a (F i 0) then false else true) = false) ∨
          guardedLiteral p a (F i 1) ∨ guardedLiteral p a (F i 2))
        have hi := ha i
        by_cases h : guardedLiteral p a (F i 0)
        · simp [h]
        · simp [h] at hi ⊢
          tauto
      refine ⟨b, ?_, hb⟩
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact (pair_sat_iff b .gate true).mpr (Or.inr rfl)
      · exact tests c hc

theorem zero_response_iff_sat [Fintype I] [DecidableEq X] [DecidableEq I] (F : Formula X I) :
    ExtendsParity (insert download (initial F)) (fun _ => false) ↔ originalSat F := by
  rw [exact_download_response]
  simp [survivingFormula, originalSat, guardedLiteral]

theorem full_response_iff_sat [Fintype I] [DecidableEq X] [DecidableEq I] (F : Formula X I) :
    (∀ p, ExtendsParity (insert download (initial F)) p) ↔ originalSat F := by
  constructor
  · intro h
    exact (zero_response_iff_sat F).mp (h _)
  · rintro ⟨a, ha⟩ p
    apply (exact_download_response F p).mpr
    right
    refine ⟨a, fun i => ?_⟩
    rcases ha i with h | h | h
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

def fixedWidthThreeSource (V : Type) [DecidableEq V] : Set (Clause (V × Bool)) :=
  {c | ∃ S : Finset V, S.Nonempty ∧ S.card ≤ 3 ∧ ∃ signs : V → Bool,
    c = S.biUnion (fun v => pair v (signs v))}

theorem constructed_clauses_are_axioms [Fintype I] [DecidableEq X] [DecidableEq I]
    (F : Formula X I) (hd : ∀ i, (F i 1).1 ≠ (F i 2).1) :
    (↑(insert download (initial F)) : Set _) ⊆ fixedWidthThreeSource (Vertex X I) := by
  intro c hc
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact ⟨{.gate}, by simp, by simp, fun _ => true, by simp [download]⟩
  rcases Finset.mem_union.mp hc with hc | hc
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    let signs : Vertex X I → Bool := fun v => match v with
      | .gate => false
      | .original _ => (F i 0).2
      | .extra _ => true
    refine ⟨{.gate, .original (F i 0).1, .extra i}, ⟨.gate, by simp⟩,
      Finset.card_le_three, signs, ?_⟩
    simp [first, liftLiteral, signs]
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    let signs : Vertex X I → Bool := fun v => match v with
      | .gate => false
      | .extra _ => false
      | .original x => if x = (F i 1).1 then (F i 1).2 else (F i 2).2
    refine ⟨{.extra i, .original (F i 1).1, .original (F i 2).1}, ⟨.extra i, by simp⟩,
      Finset.card_le_three, signs, ?_⟩
    simp [second, liftLiteral, signs, Ne.symm (hd i)]

theorem fixed_source_satisfiable (V : Type) [DecidableEq V] :
    Satisfiable (fixedWidthThreeSource V) := by
  let a : Assignment V := liftOrientation (fun _ => true) (fun _ => false)
  refine ⟨a, ?_⟩
  rintro c ⟨S, ⟨v, hv⟩, _, signs, rfl⟩
  have hp : parity a v = true := rfl
  obtain ⟨l, hl, he⟩ := (pair_sat_iff a v (signs v)).mpr (Or.inl hp)
  exact ⟨l, Finset.mem_biUnion.mpr ⟨v, hv, hl⟩, he⟩

#print axioms initial_extends_all
#print axioms download_is_fresh
#print axioms exact_download_response
#print axioms zero_response_iff_sat
#print axioms full_response_iff_sat
#print axioms constructed_clauses_are_axioms
#print axioms fixed_source_satisfiable

end MonotoneParityDownload
