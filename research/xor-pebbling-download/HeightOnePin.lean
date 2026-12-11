import XorPebbleResolution

namespace HeightOnePin

open PEqualNP.ProofComplexity XorPebbleResolution

inductive Vertex where
  | a | x | h
  deriving DecidableEq

abbrev Bit := Vertex × Bool

def formula : Set (Clause Bit) := {C |
    (∃ v : Vertex, (v = .a ∨ v = .x) ∧ ∃ s, C = positivePair v s) ∨
    (∃ s t b, C = (negativePair .a s ∪ negativePair .x t) ∪ positivePair .h b) ∨
    (∃ s, C = negativePair .h s)}

def download : Clause Bit := positivePair .a true

def retained : Clause Bit := {raw .a false false, raw .x true false}

private def parents : Clause Bit := negativePair .a false ∪ negativePair .x true

private def internal (s : Bool) : Clause Bit := parents ∪ positivePair .h s

private def short (s : Bool) : Clause Bit := parents ∪ {raw .h false s}

private def afterAParent : Clause Bit := {raw .a false false, raw .x false true, raw .x true false}

private def axioms : List (Clause Bit) := [internal true, internal false, negativePair .h true,
  negativePair .h false, positivePair .a false, positivePair .x false]

private def trace : List (Clause Bit) :=
  retained :: afterAParent :: parents :: short false :: short true :: axioms

private theorem axiom_list {S : Set (Clause Bit)} (L : List (Clause Bit))
    (h : ∀ C ∈ L, C ∈ S) : IsDerivation S L := by
  induction L with
  | nil => exact .nil
  | cons C L ih =>
      exact .ax (ih (fun D hD => h D (List.mem_cons_of_mem C hD))) (h C List.mem_cons_self)

private theorem loaded_axiom (C : Clause Bit) (h : C ∈ axioms) : C ∈ formula \ {download} := by
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Or.inr (Or.inl ⟨false, true, true, rfl⟩), by decide⟩
  · exact ⟨Or.inr (Or.inl ⟨false, true, false, rfl⟩), by decide⟩
  · exact ⟨Or.inr (Or.inr ⟨true, rfl⟩), by decide⟩
  · exact ⟨Or.inr (Or.inr ⟨false, rfl⟩), by decide⟩
  · exact ⟨Or.inl ⟨.a, Or.inl rfl, false, rfl⟩, by decide⟩
  · exact ⟨Or.inl ⟨.x, Or.inr rfl, false, rfl⟩, by decide⟩

theorem height_one_certificate :
    ∃ π : List (Clause Bit), IsDerivation (formula \ {download}) π ∧ retained ∈ π ∧
      download ∉ π ∧ (∀ C ∈ π, C.card ≤ 6) := by
  let S := formula \ {download}
  have h₀ : IsDerivation S axioms := axiom_list axioms loaded_axiom
  have h₁ : IsDerivation S (short true :: axioms) :=
    .res h₀ (by decide) (by decide) (show IsResolvent (internal true) (negativePair .h true)
      (short true) from ⟨(.h, true), by decide, by decide, by decide⟩)
  have h₂ : IsDerivation S (short false :: short true :: axioms) :=
    .res h₁ (by decide) (by decide) (show IsResolvent (negativePair .h false) (internal false)
      (short false) from ⟨(.h, true), by decide, by decide, by decide⟩)
  have h₃ : IsDerivation S (parents :: short false :: short true :: axioms) :=
    .res h₂ (by decide) (by decide) (show IsResolvent (short true) (short false) parents
      from ⟨(.h, false), by decide, by decide, by decide⟩)
  have h₄ : IsDerivation S (afterAParent :: parents :: short false :: short true :: axioms) :=
    .res h₃ (by decide) (by decide) (show IsResolvent parents (positivePair .a false) afterAParent
      from ⟨(.a, true), by decide, by decide, by decide⟩)
  have h₅ : IsDerivation S trace :=
    .res h₄ (by decide) (by decide) (show IsResolvent afterAParent (positivePair .x false) retained
      from ⟨(.x, false), by decide, by decide, by decide⟩)
  refine ⟨trace, h₅, List.mem_cons_self, by decide, ?_⟩
  intro C hC
  simp only [trace, axioms, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem source_available : download ∈ formula := Or.inl ⟨.a, Or.inl rfl, true, rfl⟩

theorem retained_fresh : download ∉ ({retained} : Finset (Clause Bit)) := by decide

def parity (assignment : Bit → Bool) (v : Vertex) : Bool :=
  assignment (v, false) ^^ assignment (v, true)

theorem pins_input (assignment : Bit → Bool) (hc : ClauseSat assignment retained)
    (hA : ClauseSat assignment download) (h0 : parity assignment .a = false) :
    assignment (.x, true) = false ∧ assignment (.x, false) = parity assignment .x := by
  have hC : assignment (.a, false) = false ∨ assignment (.x, true) = false := by
    simpa [ClauseSat, retained, raw] using hc
  have hD : assignment (.a, true) = true ∨ assignment (.a, false) = true := by
    simpa [ClauseSat, download, positivePair, raw] using hA
  have ha : assignment (.a, false) = true := by
    cases h₁ : assignment (.a, false) <;> cases h₂ : assignment (.a, true) <;>
      simp_all [parity]
  have hx := hC.resolve_left (by simp [ha])
  exact ⟨hx, by simp [parity, hx]⟩

#print axioms height_one_certificate
#print axioms source_available
#print axioms retained_fresh
#print axioms pins_input

end HeightOnePin
