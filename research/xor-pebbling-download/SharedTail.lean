import XorPebbleResolution

namespace SharedTail

open PEqualNP.ProofComplexity XorPebbleResolution

theorem discharge_negative_sink [DecidableEq V] {F : Set (Clause (V × Bool))}
    {π : List (Clause (V × Bool))} (hπ : IsDerivation F π) (D : Clause (V × Bool)) (h : V)
    (hfree : ∀ coordinate sign, raw h coordinate sign ∉ D)
    (hpos : ∀ sign, D ∪ positivePair h sign ∈ π)
    (hneg : ∀ sign, negativePair h sign ∈ π) :
    IsDerivation F (D :: (D ∪ {raw h false false}) :: (D ∪ {raw h false true}) :: π) := by
  let short (s : Bool) := D ∪ {raw h false s}
  have strip (s : Bool) : ResolventEither (negativePair h s)
      (D ∪ positivePair h s) (short s) := by
    simpa [short] using strip_partner ∅ D h s (Finset.notMem_empty _) (hfree true s)
  have h₁ : IsDerivation F (short true :: π) :=
    append_resolvent hπ (hneg true) (hpos true) (strip true)
  have h₂ : IsDerivation F (short false :: short true :: π) :=
    append_resolvent h₁ (List.mem_cons_of_mem _ (hneg false))
      (List.mem_cons_of_mem _ (hpos false)) (strip false)
  have ht : short true ∈ short false :: short true :: π :=
    List.mem_cons_of_mem _ List.mem_cons_self
  exact .res h₂ ht List.mem_cons_self (cancel_literal D (h, false) (hfree false true)
    (hfree false false))

theorem reverse_sink [DecidableEq V] {F : Set (Clause (V × Bool))}
    {π : List (Clause (V × Bool))} (hπ : IsDerivation F π) (h u v : V) (s t : Bool)
    (hhu : h ≠ u) (hhv : h ≠ v)
    (hpos : ∀ sign, (negativePair u s ∪ negativePair v t) ∪ positivePair h sign ∈ π)
    (hneg : ∀ sign, negativePair h sign ∈ π) :
    let D := negativePair u s ∪ negativePair v t
    IsDerivation F (D :: (D ∪ {raw h false false}) :: (D ∪ {raw h false true}) :: π) := by
  apply discharge_negative_sink hπ _ h _ hpos hneg
  intro coordinate sign
  simp [negativePair, raw, hhu, hhv]

private theorem card_add_literal [DecidableEq V] (C : Clause V) (l : Literal V) :
    (C ∪ {l}).card ≤ C.card + 1 := by
  simpa only [Finset.card_singleton] using Finset.card_union_le C ({l} : Clause V)

theorem reverse_sink_width [DecidableEq V] (h u v : V) (s t b : Bool) :
    let D := negativePair u s ∪ negativePair v t
    (D ∪ positivePair h b).card ≤ 6 ∧ (D ∪ {raw h false b}).card ≤ 5 ∧ D.card ≤ 4 := by
  let D := negativePair u s ∪ negativePair v t
  change (D ∪ positivePair h b).card ≤ 6 ∧ (D ∪ {raw h false b}).card ≤ 5 ∧ D.card ≤ 4
  have h₁ : (negativePair u s).card ≤ 2 := Finset.card_le_two
  have h₂ : (negativePair v t).card ≤ 2 := Finset.card_le_two
  have h₃ : (positivePair h b).card ≤ 2 := Finset.card_le_two
  have hD : D.card ≤ 4 := (Finset.card_union_le _ _).trans (by omega)
  exact ⟨(Finset.card_union_le _ _).trans (by omega),
    (card_add_literal D _).trans (by omega), hD⟩

theorem head_free_partner_width [DecidableEq V] (U W : Clause (V × Bool))
    (u w : V) (s t : Bool) (hU : U.card ≤ 2) (hW : W.card ≤ 2) :
    ((negativePair w t ∪ U) ∪ {raw u false s}).card ≤ 5 ∧
    (((U ∪ {raw u false s}) ∪ W) ∪ {raw w false t}).card ≤ 6 := by
  have hp : (negativePair w t).card ≤ 2 := Finset.card_le_two
  have h₁ := Finset.card_union_le (negativePair w t) U
  have h₂ := card_add_literal (negativePair w t ∪ U) (raw u false s)
  have h₃ := card_add_literal U (raw u false s)
  have h₄ := Finset.card_union_le (U ∪ {raw u false s}) W
  have h₅ := card_add_literal ((U ∪ {raw u false s}) ∪ W) (raw w false t)
  omega

inductive Vertex (X W G : Type) where
  | control
  | sink
  | input (x : X)
  | witness (w : W)
  | other (g : G)
  deriving DecidableEq

abbrev RawAssignment (V : Type) := (V × Bool) → Bool

def parity (a : RawAssignment V) (v : V) : Bool := a (v, false) ^^ a (v, true)

def ExtendsParity (C : Set (Clause (V × Bool))) (p : V → Bool) : Prop :=
  ∃ a : RawAssignment V, Satisfies a C ∧ parity a = p

def symbolVertex (v : X ⊕ W) : Vertex X W G := Sum.elim .input .witness v

def matrixBits (a : RawAssignment (Vertex X W G)) (v : X ⊕ W) : Bool :=
  a (symbolVertex v, false)

def matrixClause [DecidableEq X] [DecidableEq W] [DecidableEq G] (D : Clause (X ⊕ W)) :
    Clause (Vertex X W G × Bool) := D.image (fun l => raw (symbolVertex l.1) false l.2)

def anchor [DecidableEq X] [DecidableEq W] [DecidableEq G] (x : X) :
    Clause (Vertex X W G × Bool) := {raw (.input x) true false}

def guarded [DecidableEq X] [DecidableEq W] [DecidableEq G] (D : Clause (Vertex X W G × Bool)) :
    Clause (Vertex X W G × Bool) := insert (raw .control false false) D

def retained [DecidableEq X] [DecidableEq W] [DecidableEq G] (F : Set (Clause (X ⊕ W))) :
    Set (Clause (Vertex X W G × Bool)) :=
  {C | ∃ D ∈ F, C = guarded (matrixClause D)} ∪ {C | ∃ x : X, C = guarded (anchor x)}

def download [DecidableEq X] [DecidableEq W] [DecidableEq G] : Clause (Vertex X W G × Bool) :=
  positivePair .control true

private theorem matrix_clause_sat_iff [DecidableEq X] [DecidableEq W] [DecidableEq G]
    (a : RawAssignment (Vertex X W G)) (D : Clause (X ⊕ W)) :
    ClauseSat a (matrixClause D) ↔ ClauseSat (matrixBits a) D := by
  constructor
  · rintro ⟨l, hl, he⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨u, hu, he⟩
  · rintro ⟨l, hl, he⟩
    exact ⟨_, Finset.mem_image_of_mem _ hl, he⟩

private theorem anchor_sat_iff [DecidableEq X] [DecidableEq W] [DecidableEq G]
    (a : RawAssignment (Vertex X W G)) (x : X) :
    ClauseSat a (anchor x) ↔ a (.input x, true) = false := by
  simp [anchor, ClauseSat, raw]

private theorem guarded_sat_iff [DecidableEq X] [DecidableEq W] [DecidableEq G]
    (a : RawAssignment (Vertex X W G)) (D : Clause (Vertex X W G × Bool)) :
    ClauseSat a (guarded D) ↔ a (.control, false) = false ∨ ClauseSat a D := by
  simp [guarded, ClauseSat, raw, or_and_right, exists_or]

theorem retained_sat_iff [DecidableEq X] [DecidableEq W] [DecidableEq G]
    (F : Set (Clause (X ⊕ W))) (a : RawAssignment (Vertex X W G)) :
    Satisfies a (retained F) ↔ a (.control, false) = false ∨
      ((∀ x : X, a (.input x, true) = false) ∧ Satisfies (matrixBits a) F) := by
  constructor
  · intro h
    by_cases hg : a (.control, false) = false
    · exact Or.inl hg
    · right
      constructor
      · intro x
        exact (anchor_sat_iff a x).mp (((guarded_sat_iff a _).mp
          (h _ (Or.inr ⟨x, rfl⟩))).resolve_left hg)
      · intro D hD
        exact (matrix_clause_sat_iff a D).mp (((guarded_sat_iff a _).mp
          (h _ (Or.inl ⟨D, hD, rfl⟩))).resolve_left hg)
  · intro hs C hC
    rcases hC with ⟨D, hD, rfl⟩ | ⟨x, rfl⟩
    · exact (guarded_sat_iff a _).mpr (hs.imp_right (fun h => (matrix_clause_sat_iff a D).mpr (h.2 D hD)))
    · exact (guarded_sat_iff a _).mpr (hs.imp_right (fun h => (anchor_sat_iff a x).mpr (h.1 x)))

private theorem download_sat_iff [DecidableEq X] [DecidableEq W] [DecidableEq G]
    (a : RawAssignment (Vertex X W G)) :
    ClauseSat a download ↔ parity a .control = true ∨ a (.control, false) = true := by
  have h : ClauseSat a download ↔ a (.control, true) = true ∨ a (.control, false) = true := by
    simp [download, positivePair, ClauseSat, raw]
  rw [h]
  cases h₀ : a (.control, false) <;> cases h₁ : a (.control, true) <;> simp [parity, h₀, h₁]

private def rephase (p o : V → Bool) : RawAssignment V :=
  fun q => if q.2 then o q.1 ^^ p q.1 else o q.1

private theorem parity_rephase (p o : V → Bool) : parity (rephase p o) = p := by
  funext v
  cases h : p v <;> cases h' : o v <;> simp [parity, rephase, h, h']

theorem initial_extends_all [DecidableEq X] [DecidableEq W] [DecidableEq G]
    (F : Set (Clause (X ⊕ W))) (p : Vertex X W G → Bool) : ExtendsParity (retained F) p :=
  ⟨rephase p (fun _ => false), (retained_sat_iff F _).mpr (Or.inl rfl), parity_rephase _ _⟩

theorem download_fresh [DecidableEq X] [DecidableEq W] [DecidableEq G]
    (F : Set (Clause (X ⊕ W))) : (download : Clause (Vertex X W G × Bool)) ∉ retained F := by
  intro h
  have hg (D : Clause (Vertex X W G × Bool)) : raw .control false false ∈ guarded D :=
    Finset.mem_insert_self _ _
  have hnot : raw .control false false ∉ (download : Clause (Vertex X W G × Bool)) := by
    simp [download, positivePair, raw]
  rcases h with ⟨D, _, hD⟩ | ⟨x, hx⟩
  · exact hnot (hD ▸ hg (matrixClause D))
  · exact hnot (hx ▸ hg (anchor x))

theorem exact_download_response [DecidableEq X] [DecidableEq W] [DecidableEq G]
    (F : Set (Clause (X ⊕ W))) (p : Vertex X W G → Bool) :
    ExtendsParity (insert download (retained F)) p ↔ p .control = true ∨
      ∃ w : W → Bool, Satisfies (Sum.elim (fun x : X => p (.input x)) w) F := by
  constructor
  · rintro ⟨a, h, hp⟩
    by_cases hc : p .control = true
    · exact Or.inl hc
    · right
      have hdownload := (download_sat_iff a).mp (h _ (Set.mem_insert _ _))
      rw [hp] at hdownload
      have ha := hdownload.resolve_left hc
      have hret := (retained_sat_iff F a).mp (fun C hC => h C (Or.inr hC))
      obtain ⟨hanchor, hF⟩ := hret.resolve_left (by simp [ha])
      have hmatrix : matrixBits a = Sum.elim (fun x : X => p (.input x))
          (fun w : W => a (.witness w, false)) := by
        funext v
        cases v with
        | inl x => simpa [matrixBits, symbolVertex, parity, hanchor x] using congrFun hp (.input x)
        | inr w => rfl
      exact ⟨_, hmatrix ▸ hF⟩
  · rintro (hc | ⟨w, hw⟩)
    · let a := rephase p (fun _ => false)
      have hp : parity a = p := parity_rephase _ _
      refine ⟨a, ?_, hp⟩
      intro C hC
      rcases hC with rfl | hC
      · exact (download_sat_iff a).mpr (Or.inl (by rw [hp, hc]))
      · exact (retained_sat_iff F a).mpr (Or.inl rfl) C hC
    · let o : Vertex X W G → Bool := fun v => match v with
        | .control => true
        | .input x => p (.input x)
        | .witness u => w u
        | .sink | .other _ => false
      let a := rephase p o
      have hmatrix : Sum.elim (fun x : X => p (.input x)) w = matrixBits a := by
        funext v
        cases v <;> rfl
      have hanchor (x : X) : a (.input x, true) = false := by
        simp [a, o, rephase]
      refine ⟨a, ?_, parity_rephase _ _⟩
      intro C hC
      rcases hC with rfl | hC
      · exact (download_sat_iff a).mpr (Or.inr rfl)
      · exact (retained_sat_iff F a).mpr (Or.inr ⟨hanchor, hmatrix ▸ hw⟩) C hC

#print axioms discharge_negative_sink
#print axioms reverse_sink
#print axioms reverse_sink_width
#print axioms head_free_partner_width
#print axioms retained_sat_iff
#print axioms initial_extends_all
#print axioms download_fresh
#print axioms exact_download_response

end SharedTail
