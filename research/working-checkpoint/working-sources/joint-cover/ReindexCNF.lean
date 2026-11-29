import PerfectCoverSoS

namespace PEqualNP.ResolutionCover.ReindexCNF

open PEqualNP.ProofComplexity
open PEqualNP.ProofComplexity.Helpers (pcDerivable_replay totalDegree_bind₁_le)
open PEqualNP.Search (SoSRefutable)
open MvPolynomial

variable {V W : Type}

def literalEquiv (e : V ≃ W) : Literal V ≃ Literal W :=
  Equiv.prodCongr e (Equiv.refl Bool)

def clauseEquiv (e : V ≃ W) : Clause V ≃ Clause W :=
  (literalEquiv e).finsetCongr

def reindex (e : V ≃ W) (F : Finset (Clause V)) : Finset (Clause W) :=
  F.map (clauseEquiv e).toEmbedding

theorem mem_reindex {e : V ≃ W} {F : Finset (Clause V)} {D : Clause W} :
    D ∈ reindex e F ↔ ∃ C ∈ F, clauseEquiv e C = D :=
  Finset.mem_map

@[simp] theorem card (e : V ≃ W) (F : Finset (Clause V)) : (reindex e F).card = F.card :=
  Finset.card_map _

@[simp] theorem clause_card (e : V ≃ W) (C : Clause V) : (clauseEquiv e C).card = C.card :=
  Finset.card_map _

@[simp] theorem clause_nonempty (e : V ≃ W) (C : Clause V) :
    (clauseEquiv e C).Nonempty ↔ C.Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, clause_card]

theorem nonempty (e : V ≃ W) (F : Finset (Clause V))
    (h : ∀ C ∈ F, C.Nonempty) : ∀ D ∈ reindex e F, D.Nonempty := by
  intro D hd
  obtain ⟨C,hc,rfl⟩ := mem_reindex.mp hd
  exact (clause_nonempty e C).mpr (h C hc)

theorem width (e : V ≃ W) (F : Finset (Clause V)) (w : Nat)
    (h : ∀ C ∈ F, C.card ≤ w) : ∀ D ∈ reindex e F, D.card ≤ w := by
  intro D hd
  obtain ⟨C,hc,rfl⟩ := mem_reindex.mp hd
  exact (clause_card e C).le.trans (h C hc)

private theorem clause_sat_iff (e : V ≃ W) (a : W → Bool) (C : Clause V) :
    ClauseSat a (clauseEquiv e C) ↔ ClauseSat (fun v => a (e v)) C := by
  constructor
  · rintro ⟨l,hl,value⟩
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hl
    exact ⟨s,hs,value⟩
  · rintro ⟨s,hs,value⟩
    exact ⟨literalEquiv e s,Finset.mem_map.mpr ⟨s,hs,rfl⟩,value⟩

theorem sat_iff (e : V ≃ W) (F : Finset (Clause V)) :
    Satisfiable (↑(reindex e F) : Set (Clause W)) ↔ Satisfiable (↑F : Set (Clause V)) := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun v => a (e v), ?_⟩
    intro C hc
    exact (clause_sat_iff e a C).mp (ha _ (mem_reindex.mpr ⟨C,hc,rfl⟩))
  · rintro ⟨a,ha⟩
    refine ⟨fun w => a (e.symm w), ?_⟩
    intro D hd
    obtain ⟨C,hc,rfl⟩ := mem_reindex.mp hd
    exact (clause_sat_iff e (fun w => a (e.symm w)) C).mpr (by simpa using ha C hc)

private theorem pc_clause_back (e : V ≃ W) (C : Clause V) :
    bind₁ (fun w => X (e.symm w)) (clausePoly (clauseEquiv e C)) = clausePoly C := by
  unfold clausePoly clauseEquiv
  rw [Equiv.finsetCongr_apply,map_prod,Finset.prod_map]
  refine Finset.prod_congr rfl ?_
  rintro ⟨v,b⟩ _
  cases b <;> simp [literalEquiv]

/-- Pull a polynomial-calculus refutation back through a variable renaming at the same degree. -/
theorem pc_back (e : V ≃ W) (F : Finset (Clause V)) (D : Nat)
    (proof : PCRefutable (cnfSystem (↑(reindex e F) : Set (Clause W))) D) :
    PCRefutable (cnfSystem (↑F : Set (Clause V))) D := by
  let φ : W → MvPolynomial V (ZMod 2) := fun w => X (e.symm w)
  have degree (w : W) : (φ w).totalDegree ≤ 1 := by simp [φ]
  have axioms : ∀ a ∈ cnfSystem (↑(reindex e F) : Set (Clause W)), a.totalDegree ≤ D →
      PCDerivable (cnfSystem (↑F : Set (Clause V))) (1 * D + 0) (1 * bind₁ φ a) := by
    intro a ha hdeg
    simp only [one_mul,Nat.add_zero]
    apply PCDerivable.ax
    · rcases ha with ⟨w,rfl⟩ | ⟨C,hC,rfl⟩
      · exact Or.inl ⟨e.symm w,by simp [φ]⟩
      · obtain ⟨C₀,hC₀,rfl⟩ := mem_reindex.mp hC
        exact Or.inr ⟨C₀,hC₀,pc_clause_back e C₀⟩
    · simpa using (totalDegree_bind₁_le φ degree a).trans (Nat.mul_le_mul_left 1 hdeg)
  have replayed := pcDerivable_replay (T := 1) (s := 0) φ degree 1 (by simp) axioms proof
  simpa [PCRefutable] using replayed

private theorem sos_clause_back (e : V ≃ W) (C : Clause V) :
    bind₁ (fun w => X (e.symm w)) (SoS.clausePoly (clauseEquiv e C)) = SoS.clausePoly C := by
  unfold SoS.clausePoly clauseEquiv
  rw [Equiv.finsetCongr_apply,map_prod,Finset.prod_map]
  refine Finset.prod_congr rfl ?_
  rintro ⟨v,b⟩ _
  simp [SoS.factor,literalEquiv]

/-- Pull a sum-of-squares refutation back through a variable renaming at the same half degree. -/
theorem sos_back (e : V ≃ W) (F : Finset (Clause V)) (D : Nat)
    (proof : SoSRefutable (SoS.signCNF (↑(reindex e F) : Set (Clause W))) D) :
    SoSRefutable (SoS.signCNF (↑F : Set (Clause V))) D := by
  let φ : W → MvPolynomial V ℝ := fun w => X (e.symm w)
  have degree (w : W) : (φ w).totalDegree ≤ 1 := by simp [φ]
  refine SoS.replay (d := 1) (slack := 0) φ degree (by simp) ?_ proof
  intro a ha
  refine SoS.axiom_mem_eqSpan ?_ (by simpa using SoS.totalDegree_substitute_le φ degree a)
  rcases ha with ⟨w,rfl⟩ | ⟨C,hC,rfl⟩
  · exact Or.inl ⟨e.symm w,by simp [φ,SoS.signAx]⟩
  · obtain ⟨C₀,hC₀,rfl⟩ := mem_reindex.mp hC
    exact Or.inr ⟨C₀,hC₀,(sos_clause_back e C₀).symm⟩

end PEqualNP.ResolutionCover.ReindexCNF
