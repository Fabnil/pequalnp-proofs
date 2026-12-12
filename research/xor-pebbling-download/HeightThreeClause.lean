import XorPebbleResolution

namespace HeightThreeClause

open PEqualNP.ProofComplexity XorPebbleResolution

inductive Vertex where
  | a | u | v | w
  | b | c | d
  | left | right
  | h
  deriving DecidableEq

abbrev Bit := Vertex × Bool

inductive Source where
  | a | u | v | w

private def Source.vertex : Source → Vertex
  | .a => .a
  | .u => .u
  | .v => .v
  | .w => .w

inductive Gate where
  | b | c | d | left | right | sink

private def Gate.vertices : Gate → Vertex × Vertex × Vertex
  | .b => (.b, .a, .u)
  | .c => (.c, .u, .v)
  | .d => (.d, .v, .w)
  | .left => (.left, .b, .c)
  | .right => (.right, .c, .d)
  | .sink => (.h, .left, .right)

private def expanded (g : Gate) (s t b : Bool) : Clause Bit :=
  let (head, parent₁, parent₂) := g.vertices
  (negativePair parent₁ s ∪ negativePair parent₂ t) ∪ positivePair head b

def formula : Set (Clause Bit) := {C |
  (∃ vertex : Source, ∃ s, C = positivePair vertex.vertex s) ∨
  (∃ g : Gate, ∃ s t b, C = expanded g s t b) ∨ (∃ s, C = negativePair .h s)}

def download : Clause Bit := positivePair .a true

def conclusion : Clause Bit := {raw .a false false, raw .u false true,
  raw .v false true, raw .w false true}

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
  -- Prepare bottom clauses, excluding the fresh positive clause at a.
  .source .a false,
  .source .u false,
  .source .u true,
  .source .v false,
  .source .v true,
  .source .w false,
  .source .w true,
  -- Left leaf b carries the control guard and u0.
  .gate .b false true false,
  .resolve 0 7 .a true,
  .resolve 6 0 .u true,
  .gate .b false true true,
  .resolve 0 10 .a true,
  .resolve 9 0 .u true,
  -- Use c both without a payload and with payload v0.
  .gate .c false false false,
  .resolve 0 12 .u true,
  .resolve 0 11 .v true,
  .gate .c true false false,
  .resolve 14 0 .u true,
  .resolve 0 14 .v true,
  .resolve 0 3 .u false,
  .gate .c false true false,
  .resolve 0 19 .u true,
  .resolve 17 0 .v true,
  .gate .c true true false,
  .resolve 21 0 .u true,
  .resolve 20 0 .v true,
  .resolve 0 3 .u false,
  .resolve 0 7 .v false,
  .gate .c false false true,
  .resolve 0 27 .u true,
  .resolve 0 26 .v true,
  .gate .c true false true,
  .resolve 29 0 .u true,
  .resolve 0 29 .v true,
  .resolve 0 3 .u false,
  .gate .c false true true,
  .resolve 0 34 .u true,
  .resolve 32 0 .v true,
  .gate .c true true true,
  .resolve 36 0 .u true,
  .resolve 35 0 .v true,
  .resolve 0 3 .u false,
  .resolve 0 7 .v false,
  -- The right leaf d carries w0.
  .gate .d false true false,
  .resolve 0 40 .v true,
  .resolve 38 0 .w true,
  .gate .d true true false,
  .resolve 42 0 .v true,
  .resolve 41 0 .w true,
  .resolve 0 3 .v false,
  .gate .d false true true,
  .resolve 0 47 .v true,
  .resolve 45 0 .w true,
  .gate .d true true true,
  .resolve 49 0 .v true,
  .resolve 48 0 .w true,
  .resolve 0 3 .v false,
  -- The left sink parent carries the control guard and u0.
  .gate .left false false false,
  .resolve 0 30 .c true,
  .resolve 0 49 .b true,
  .gate .left true false false,
  .resolve 0 33 .c true,
  .resolve 49 0 .b true,
  .resolve 0 3 .b false,
  .gate .left false true false,
  .resolve 22 0 .c true,
  .resolve 0 56 .b true,
  .gate .left true true false,
  .resolve 25 0 .c true,
  .resolve 56 0 .b true,
  .resolve 0 3 .b false,
  .resolve 0 7 .c false,
  .gate .left false false true,
  .resolve 0 45 .c true,
  .resolve 0 64 .b true,
  .gate .left true false true,
  .resolve 0 48 .c true,
  .resolve 64 0 .b true,
  .resolve 0 3 .b false,
  .gate .left false true true,
  .resolve 37 0 .c true,
  .resolve 0 71 .b true,
  .gate .left true true true,
  .resolve 40 0 .c true,
  .resolve 71 0 .b true,
  .resolve 0 3 .b false,
  .resolve 0 7 .c false,
  -- The right sink parent carries v0 and w0.
  .gate .right false false false,
  .resolve 0 61 .c true,
  .resolve 0 39 .d true,
  .gate .right true false false,
  .resolve 49 0 .c true,
  .resolve 0 42 .d true,
  .resolve 0 3 .c false,
  .gate .right false true false,
  .resolve 0 68 .c true,
  .resolve 39 0 .d true,
  .gate .right true true false,
  .resolve 56 0 .c true,
  .resolve 42 0 .d true,
  .resolve 0 3 .c false,
  .resolve 0 7 .d false,
  .gate .right false false true,
  .resolve 0 76 .c true,
  .resolve 0 54 .d true,
  .gate .right true false true,
  .resolve 64 0 .c true,
  .resolve 0 57 .d true,
  .resolve 0 3 .c false,
  .gate .right false true true,
  .resolve 0 83 .c true,
  .resolve 54 0 .d true,
  .gate .right true true true,
  .resolve 71 0 .c true,
  .resolve 57 0 .d true,
  .resolve 0 3 .c false,
  .resolve 0 7 .d false,
  -- Eliminate both sink head bits before using either parent guard.
  .sink false,
  .sink true,
  .gate .sink false false false,
  .resolve 2 0 .h true,
  .gate .sink false false true,
  .resolve 0 3 .h true,
  .resolve 0 2 .h false,
  .resolve 0 52 .left true,
  .resolve 0 23 .right true,
  .gate .sink true false false,
  .resolve 9 0 .h true,
  .gate .sink true false true,
  .resolve 0 10 .h true,
  .resolve 0 2 .h false,
  .resolve 44 0 .left true,
  .resolve 0 30 .right true,
  .resolve 0 7 .left false,
  .gate .sink false true false,
  .resolve 17 0 .h true,
  .gate .sink false true true,
  .resolve 0 18 .h true,
  .resolve 0 2 .h false,
  .resolve 0 67 .left true,
  .resolve 23 0 .right true,
  .gate .sink true true false,
  .resolve 24 0 .h true,
  .gate .sink true true true,
  .resolve 0 25 .h true,
  .resolve 0 2 .h false,
  .resolve 59 0 .left true,
  .resolve 30 0 .right true,
  .resolve 0 7 .left false,
  .resolve 0 15 .right false
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem checked : (replay certificate []).map List.head? = some (some conclusion) := by
  decide

theorem height_three_certificate : ∃ π : List (Clause Bit),
    π.head? = some conclusion ∧ IsDerivation (formula \ {download}) π ∧
    (∀ C ∈ π, C.card ≤ 6) ∧ download ∉ π := by
  cases h : replay certificate [] with
  | none =>
      have hc := checked
      simp [h] at hc
  | some out =>
      have he : out.head? = some conclusion := by simpa [h] using checked
      obtain ⟨hd, hw⟩ := replay_sound certificate .nil (by simp) h
      exact ⟨out, he, hd, fun C hC => (hw C hC).1, fun hm => (hw _ hm).2 rfl⟩

theorem download_available : download ∈ formula := Or.inl ⟨.a, true, rfl⟩

#print axioms height_three_certificate
#print axioms download_available

end HeightThreeClause
