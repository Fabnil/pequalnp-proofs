import XorPebbleResolution

namespace HeightTwoParents

open PEqualNP.ProofComplexity XorPebbleResolution

inductive Vertex where
  | a | b | c | x | y | h
  deriving DecidableEq

abbrev Bit := Vertex × Bool

inductive Source where
  | a | b | c

private def Source.vertex : Source → Vertex
  | .a => .a
  | .b => .b
  | .c => .c

inductive Gate where
  | x | y | sink

private def Gate.vertices : Gate → Vertex × Vertex × Vertex
  | .x => (.x, .a, .b)
  | .y => (.y, .b, .c)
  | .sink => (.h, .x, .y)

private def expanded (g : Gate) (s t b : Bool) : Clause Bit :=
  let (head, parent₁, parent₂) := g.vertices
  (negativePair parent₁ s ∪ negativePair parent₂ t) ∪ positivePair head b

def formula : Set (Clause Bit) := {C |
  (∃ vertex : Source, ∃ s, C = positivePair vertex.vertex s) ∨
  (∃ g : Gate, ∃ s t b, C = expanded g s t b) ∨ (∃ s, C = negativePair .h s)}

def download : Clause Bit := positivePair .a true

def guardedX (s : Bool) : Clause Bit :=
  insert (raw .a false false) (positivePair .x s)

def plainY (s : Bool) : Clause Bit := positivePair .y s

def conclusion : Clause Bit := {raw .a false false, raw .x true false}

inductive Step where
  | source (vertex : Source) (s : Bool)
  | gate (g : Gate) (s t b : Bool)
  | sink (s : Bool)
  | resolve (positiveLine negativeLine : ℕ) (vertex : Vertex) (coordinate : Bool)

private def Step.eval (π : List (Clause Bit)) : Step → Option (Clause Bit)
  | .source vertex s => some (positivePair vertex.vertex s)
  | .gate g s t b => some (expanded g s t b)
  | .sink s => some (negativePair .h s)
  | .resolve i j vertex coordinate =>
    match π[i]?, π[j]? with
    | some C, some D =>
      if raw vertex coordinate true ∈ C ∧ raw vertex coordinate false ∈ D then
        some (C.erase (raw vertex coordinate true) ∪ D.erase (raw vertex coordinate false))
      else none
    | _, _ => none

private theorem Step.eval_sound {π : List (Clause Bit)} {s : Step} {C : Clause Bit}
    (hπ : IsDerivation (formula \ {download}) π) (hs : s.eval π = some C) (hnew : C ≠ download) :
    IsDerivation (formula \ {download}) (C :: π) := by
  cases s with
  | source vertex b =>
      have he : positivePair vertex.vertex b = C := Option.some.inj hs
      exact .ax hπ ⟨Or.inl ⟨vertex, b, he.symm⟩, hnew⟩
  | gate g s t b =>
      have he : expanded g s t b = C := Option.some.inj hs
      exact .ax hπ ⟨Or.inr (Or.inl ⟨g, s, t, b, he.symm⟩), hnew⟩
  | sink b =>
      have he : negativePair .h b = C := Option.some.inj hs
      exact .ax hπ ⟨Or.inr (Or.inr ⟨b, he.symm⟩), hnew⟩
  | resolve i j vertex k =>
      cases hp : π[i]? with
      | none => simp [Step.eval, hp] at hs
      | some P =>
        cases hn : π[j]? with
        | none => simp [Step.eval, hp, hn] at hs
        | some N =>
          by_cases hv : raw vertex k true ∈ P ∧ raw vertex k false ∈ N
          · have he : C = P.erase (raw vertex k true) ∪ N.erase (raw vertex k false) := by
              simpa [Step.eval, hp, hn, hv] using hs.symm
            exact .res hπ (List.mem_of_getElem? hp) (List.mem_of_getElem? hn)
              ⟨(vertex, k), hv.1, hv.2, he⟩
          · simp [Step.eval, hp, hn, hv] at hs

private def replay : List Step → List (Clause Bit) → Option (List (Clause Bit))
  | [], π => some π
  | step :: steps, π =>
    match step.eval π with
    | none => none
    | some C => if C.card ≤ 6 ∧ C ≠ download then replay steps (C :: π) else none

private theorem replay_sound (steps : List Step) {π out : List (Clause Bit)}
    (hπ : IsDerivation (formula \ {download}) π)
    (hw : ∀ C ∈ π, C.card ≤ 6 ∧ C ≠ download) (h : replay steps π = some out) :
    IsDerivation (formula \ {download}) out ∧ ∀ C ∈ out, C.card ≤ 6 ∧ C ≠ download := by
  induction steps generalizing π with
  | nil =>
      have he : π = out := Option.some.inj h
      exact he ▸ ⟨hπ, hw⟩
  | cons step steps ih =>
      cases hs : step.eval π with
      | none => simp [replay, hs] at h
      | some C =>
        by_cases hv : C.card ≤ 6 ∧ C ≠ download
        · have hnext : replay steps (C :: π) = some out := by simpa [replay, hs, hv] using h
          apply ih (Step.eval_sound hπ hs hv.2) _ hnext
          intro D hD
          rcases List.mem_cons.mp hD with rfl | hD
          · exact hv
          · exact hw D hD
        · simp [replay, hs, hv] at h

private def certificate : List Step := [
  -- The five source downloads.
  .source .a false,
  .source .b false,
  .source .b true,
  .source .c false,
  .source .c true,
  -- Both guarded parity clauses for the left parent x.
  .gate .x false false false,
  .resolve 0 5 .a true,
  .resolve 0 5 .b true,
  .gate .x false true false,
  .resolve 0 8 .a true,
  .resolve 7 0 .b true,
  .resolve 0 3 .b false,
  .gate .x false false true,
  .resolve 0 12 .a true,
  .resolve 0 12 .b true,
  .gate .x false true true,
  .resolve 0 15 .a true,
  .resolve 14 0 .b true,
  .resolve 0 3 .b false,
  -- Both ordinary parity clauses for the right parent y.
  .gate .y false false false,
  .resolve 0 18 .b true,
  .resolve 0 17 .c true,
  .gate .y true false false,
  .resolve 20 0 .b true,
  .resolve 0 20 .c true,
  .gate .y false true false,
  .resolve 0 24 .b true,
  .resolve 22 0 .c true,
  .gate .y true true false,
  .resolve 26 0 .b true,
  .resolve 25 0 .c true,
  .resolve 6 9 .b false,
  .resolve 1 4 .b false,
  .resolve 0 1 .c false,
  .gate .y false false true,
  .resolve 0 33 .b true,
  .resolve 0 32 .c true,
  .gate .y true false true,
  .resolve 35 0 .b true,
  .resolve 0 35 .c true,
  .gate .y false true true,
  .resolve 0 39 .b true,
  .resolve 37 0 .c true,
  .gate .y true true true,
  .resolve 41 0 .b true,
  .resolve 40 0 .c true,
  .resolve 6 9 .b false,
  .resolve 1 4 .b false,
  .resolve 0 1 .c false,
  -- Eliminate the sink head, then use the verified parent clauses.
  .sink false,
  .sink true,
  .gate .sink true false false,
  .resolve 2 0 .h true,
  .gate .sink true false true,
  .resolve 0 3 .h true,
  .resolve 0 2 .h false,
  .resolve 0 44 .x false,
  .resolve 0 23 .y true,
  .gate .sink true true false,
  .resolve 9 0 .h true,
  .gate .sink true true true,
  .resolve 0 10 .h true,
  .resolve 0 2 .h false,
  .resolve 0 51 .x false,
  .resolve 15 0 .y true,
  .resolve 0 7 .y false
]

private def parentTrace : List Step := certificate.take 49

private def hasParents (π : List (Clause Bit)) : Bool :=
  decide (guardedX false ∈ π ∧ guardedX true ∈ π ∧ plainY false ∈ π ∧ plainY true ∈ π)

set_option maxRecDepth 4096 in
private theorem checkedParents : (replay parentTrace []).map hasParents = some true := by decide

set_option maxRecDepth 4096 in
private theorem checkedConclusion : (replay certificate []).map List.head? =
    some (some conclusion) := by decide

theorem height_two_parent_certificate : ∃ π : List (Clause Bit),
    IsDerivation (formula \ {download}) π ∧
    (∀ s, guardedX s ∈ π ∧ plainY s ∈ π) ∧
    (∀ C ∈ π, C.card ≤ 6) ∧ download ∉ π := by
  cases h : replay parentTrace [] with
  | none =>
      have hc := checkedParents
      simp [h] at hc
  | some out =>
      have hp : hasParents out = true := by simpa [h] using checkedParents
      have hm : guardedX false ∈ out ∧ guardedX true ∈ out ∧
          plainY false ∈ out ∧ plainY true ∈ out := of_decide_eq_true hp
      obtain ⟨hd, hw⟩ := replay_sound parentTrace .nil (by simp) h
      refine ⟨out, hd, ?_, fun C hC => (hw C hC).1, fun hA => (hw _ hA).2 rfl⟩
      intro s
      cases s
      · exact ⟨hm.1, hm.2.2.1⟩
      · exact ⟨hm.2.1, hm.2.2.2⟩

theorem height_two_sink_certificate : ∃ π : List (Clause Bit),
    π.head? = some conclusion ∧ IsDerivation (formula \ {download}) π ∧
    (∀ C ∈ π, C.card ≤ 6) ∧ download ∉ π := by
  cases h : replay certificate [] with
  | none =>
      have hc := checkedConclusion
      simp [h] at hc
  | some out =>
      have he : out.head? = some conclusion := by simpa [h] using checkedConclusion
      obtain ⟨hd, hw⟩ := replay_sound certificate .nil (by simp) h
      exact ⟨out, he, hd, fun C hC => (hw C hC).1, fun hm => (hw _ hm).2 rfl⟩

#print axioms height_two_parent_certificate
#print axioms height_two_sink_certificate

end HeightTwoParents
