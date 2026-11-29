import PEqualNP.Defs

theorem PnpResearch.L54243Upper.upper :
    PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin 4) (v : Fin 6) => (294523 : ℕ).testBit (6 * u.val + v.val)) 10 := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [10, 12]⟩,
      ⟨.or, [0, 2]⟩, ⟨.and, [14, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 13]⟩,
      ⟨.or, [17, 15]⟩, ⟨.or, [18, 16]⟩], 19⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2]

#print axioms PnpResearch.L54243Upper.upper
