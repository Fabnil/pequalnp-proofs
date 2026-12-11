import BudgetLevel
import PEqualNP.MetaComplexity.Helpers.LgpB.LgpInP

namespace EXPTableauAddress.Budget

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.LgpB PEqualNP.MetaComplexity.LgpB.LgpInP

private theorem normalize_lgp (n : ℕ) (C : Circuit) (hC : FanInTwo C) :
    ∃ D, FanInTwo D ∧ D.size = C.size ∧
      (encodeLgp (n, D)).length ≤ 16 * (C.size + 1) * (n + C.size + 1) ∧
      ∀ u : List Bool, u.length = n → D.eval u = C.eval u := by
  let m := n + C.size
  let D := clampCircuit m C
  have hs := size_clampCircuit m C
  refine ⟨D, fanInTwo_clampCircuit m C hC, hs, ?_, fun u hu => ?_⟩
  · have gates := length_encodeList_le encodeGate (4 * m + 9) D.gates (by
      intro g hg
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      refine length_encodeGate_le m _ (hC g' hg').1
        (by simpa [clampGate] using (hC g' hg').2) ?_
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact Nat.min_le_right _ _)
    have hg : D.gates.length = C.size := hs
    rw [hg] at gates
    have ho := length_encodeNat_le D.output
    have out : D.output ≤ m := Nat.min_le_right _ _
    simp only [encodeLgp, List.length_append, List.length_replicate, List.length_cons]
    unfold m at gates out
    nlinarith
  · apply eval_clampCircuit m C u
    simp [m, hu, Circuit.size]

theorem lgpCodec : Nonempty CircuitCodec := by
  obtain ⟨valid, hvalid, hc⟩ := validPoly
  obtain ⟨count, hcount, hcLen⟩ := gcountPoly
  refine ⟨{
    encode := fun n C => encodeLgp (n, C)
    valid := valid
    count := count
    eval := fun p => lgpVal p.1 p.2
    valid_cpt := hc
    count_cpt := hcount
    eval_cpt := evalPoly_of validPoly evalValidPoly
    valid_iff := fun c => (hvalid c).symm
    arity_encode := fun n C => by simp [hd_encodeLgp n C]
    count_encode := hcLen
    eval_encode := fun n C u hC hu => by simp [lgpVal_encode n C hC u, hu]
    normalize := normalize_lgp }⟩

theorem concrete_budget_in_levelTwo (p : Polynomial ℕ) (readAt : Reads) (test : Tests)
    (compileLocal : LocalQueryCompiler)
    (readAt_cpt : ComputableInPolyTime encodePair encodeQueryList readAt)
    (test_cpt : DecidableInPolyTime encodePair test)
    (queryWidth : ∀ x u : List Bool, u.length = p.eval x.length →
      ∀ v ∈ readAt (x, u), v.length = p.eval x.length) :
    LevelTwo (budgetLanguage p readAt test) := by
  obtain ⟨codec⟩ := lgpCodec
  exact budget_in_levelTwo p readAt test codec compileLocal readAt_cpt test_cpt queryWidth

end EXPTableauAddress.Budget
