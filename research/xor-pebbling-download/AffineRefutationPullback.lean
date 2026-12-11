import Mathlib
import PEqualNP.Defs.ProofComplexityLin

namespace AffinePullback

open PEqualNP.ProofComplexity
open scoped BigOperators

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private def bits (x : V → Bool) : V → ZMod 2 := fun v => bit (x v)

private theorem bit_decode (x : ZMod 2) : bit (decide (x = 1)) = x := by
  revert x
  decide

private theorem bit_xor (x y : Bool) : bit (x ^^ y) = bit x + bit y := by
  cases x <;> cases y <;> decide

inductive Coordinate (W : Type) where
  | constant (b : Bool)
  | literal (w : W) (negated : Bool)

def assignment (σ : V → Coordinate W) (x : W → Bool) (v : V) : Bool :=
  match σ v with
  | .constant b => b
  | .literal w negated => x w ^^ negated

private def linear (σ : V → Coordinate W) : (W → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun x v := match σ v with
    | .constant _ => 0
    | .literal w _ => x w
  map_add' x y := by
    funext v
    cases h : σ v <;> simp [h]
  map_smul' k x := by
    funext v
    cases h : σ v <;> simp [h]

private def offset (σ : V → Coordinate W) (v : V) : ZMod 2 :=
  match σ v with
  | .constant b => bit b
  | .literal _ b => bit b

private theorem bits_assignment (σ : V → Coordinate W) (x : W → Bool) :
    bits (assignment σ x) = linear σ (bits x) + offset σ := by
  funext v
  cases h : σ v <;> simp [bits, assignment, linear, offset, h, bit_xor]

private def sumLinear (S : Finset V) : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ v ∈ S, x v
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' k x := by simp [Finset.mul_sum]

private theorem sat_iff_sum (x : V → Bool) (q : LinEq V) :
    LinEqSat x q ↔ sumLinear q.1 (bits x) = bit q.2 := by
  obtain ⟨S, b⟩ := q
  change (Odd (S.filter (fun v => x v = true)).card ↔ b = true) ↔
    (∑ v ∈ S, if x v = true then (1 : ZMod 2) else 0) = bit b
  rw [← Finset.natCast_card_filter]
  cases b <;>
    simp [bit, ZMod.natCast_eq_one_iff_odd, ZMod.natCast_eq_zero_iff_even, Nat.not_odd_iff_even]

private def support [Fintype W] [DecidableEq W]
    (f : (W → ZMod 2) →ₗ[ZMod 2] ZMod 2) : Finset W :=
  Finset.univ.filter fun w => f (fun j => if w = j then 1 else 0) = 1

private theorem support_sum [Fintype W] [DecidableEq W]
    (f : (W → ZMod 2) →ₗ[ZMod 2] ZMod 2) (x : W → ZMod 2) :
    f x = sumLinear (support f) x := by
  rw [LinearMap.pi_apply_eq_sum_univ f x]
  change (∑ w, x w * f (fun j => if w = j then 1 else 0)) = ∑ w ∈ support f, x w
  rw [support, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  have h : ∀ u t : ZMod 2, u * t = (if t = 1 then u else 0) := by decide
  exact h _ _

def equation [Fintype W] [DecidableEq W] (σ : V → Coordinate W) (q : LinEq V) : LinEq W :=
  (support ((sumLinear q.1).comp (linear σ)),
    decide (bit q.2 - sumLinear q.1 (offset σ) = 1))

theorem equation_sat_iff [Fintype W] [DecidableEq W] (σ : V → Coordinate W)
    (q : LinEq V) (x : W → Bool) :
    LinEqSat x (equation σ q) ↔ LinEqSat (assignment σ x) q := by
  rw [sat_iff_sum, sat_iff_sum, bits_assignment]
  simp only [equation, bit_decode, ← support_sum, LinearMap.comp_apply, map_add]
  exact eq_sub_iff_add_eq

theorem equation_pivot_complements [Fintype W] [DecidableEq W] (σ : V → Coordinate W)
    (S : Finset V) (b : Bool) :
    (equation σ (S, b)).1 = (equation σ (S, !b)).1 ∧
    (equation σ (S, !b)).2 = !(equation σ (S, b)).2 := by
  refine ⟨rfl, ?_⟩
  change decide (bit (!b) - sumLinear S (offset σ) = 1) =
    !(decide (bit b - sumLinear S (offset σ) = 1))
  generalize sumLinear S (offset σ) = k
  revert b k
  decide

def clause [Fintype W] [DecidableEq W] (σ : V → Coordinate W) (C : LinClause V) : LinClause W :=
  C.image (equation σ)

theorem clause_sat_iff [Fintype W] [DecidableEq W] (σ : V → Coordinate W)
    (C : LinClause V) (x : W → Bool) :
    LinClauseSat x (clause σ C) ↔ LinClauseSat (assignment σ x) C := by
  constructor
  · rintro ⟨q, hq, hs⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨r, hr, (equation_sat_iff σ r x).mp hs⟩
  · rintro ⟨q, hq, hs⟩
    exact ⟨equation σ q, Finset.mem_image_of_mem _ hq, (equation_sat_iff σ q x).mpr hs⟩

theorem erased_image_subset [DecidableEq V] [Fintype W] [DecidableEq W]
    (σ : V → Coordinate W) (C : LinClause V) (q : LinEq V) :
    (clause σ C).erase (equation σ q) ⊆ clause σ (C.erase q) := by
  intro r hr
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hr
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hm
  refine Finset.mem_image.mpr ⟨q', Finset.mem_erase.mpr ⟨?_, hq'⟩, rfl⟩
  intro he
  exact hne (congrArg (equation σ) he)

theorem resolvent_image_subclause [DecidableEq V] [Fintype W] [DecidableEq W]
    (σ : V → Coordinate W) (C D R : LinClause V) (h : IsLinResolvent C D R) :
    ∃ R' ⊆ clause σ R,
      IsLinResolvent (clause σ C) (clause σ D) R' ∨ IsLinResolvent (clause σ D) (clause σ C) R' := by
  obtain ⟨f, hc, hd, rfl⟩ := h
  let q := equation σ (f, false)
  let r := equation σ (f, true)
  let R' := (clause σ C).erase q ∪ (clause σ D).erase r
  have hq : q ∈ clause σ C := Finset.mem_image_of_mem _ hc
  have hr : r ∈ clause σ D := Finset.mem_image_of_mem _ hd
  have hp : q.1 = r.1 ∧ r.2 = !q.2 := equation_pivot_complements σ f false
  refine ⟨R', ?_, ?_⟩
  · unfold clause
    rw [Finset.image_union]
    exact Finset.union_subset_union (erased_image_subset σ C _) (erased_image_subset σ D _)
  · cases hsign : q.2
    · have heq : q = (q.1, false) := Prod.ext rfl hsign
      have her : r = (q.1, true) := Prod.ext hp.1.symm (by simp [hp.2, hsign])
      exact Or.inl ⟨q.1, heq ▸ hq, her ▸ hr,
        congrArg₂ (fun a b : LinClause W => a ∪ b) (congrArg (clause σ C).erase heq)
          (congrArg (clause σ D).erase her)⟩
    · have heq : q = (q.1, true) := Prod.ext rfl hsign
      have her : r = (q.1, false) := Prod.ext hp.1.symm (by simp [hp.2, hsign])
      exact Or.inr ⟨q.1, her ▸ hr, heq ▸ hq,
        (congrArg₂ (fun a b : LinClause W => a ∪ b) (congrArg (clause σ C).erase heq)
          (congrArg (clause σ D).erase her)).trans (Finset.union_comm _ _)⟩

#print axioms equation_sat_iff
#print axioms equation_pivot_complements
#print axioms clause_sat_iff
#print axioms erased_image_subset
#print axioms resolvent_image_subclause

private def Valid (C : LinClause W) : Prop := ∀ x : W → Bool, LinClauseSat x C

private def Covered (π : List (LinClause W)) (C : LinClause W) : Prop :=
  Valid C ∨ ∃ D ∈ π, D ⊆ C

private theorem sat_mono {x : W → Bool} {C D : LinClause W} (h : C ⊆ D) :
    LinClauseSat x C → LinClauseSat x D := by
  rintro ⟨q, hq, hs⟩
  exact ⟨q, h hq, hs⟩

private theorem sat_erase_of_not [DecidableEq W] {x : W → Bool} {C : LinClause W}
    {q : LinEq W} (hn : ¬ LinEqSat x q) : LinClauseSat x C → LinClauseSat x (C.erase q) := by
  rintro ⟨r, hr, hs⟩
  exact ⟨r, Finset.mem_erase.mpr ⟨by rintro rfl; exact hn hs, hr⟩, hs⟩

private theorem resolvent_sat [DecidableEq W] {x : W → Bool} {C D R : LinClause W}
    (h : IsLinResolvent C D R) (hc : LinClauseSat x C) (hd : LinClauseSat x D) :
    LinClauseSat x R := by
  obtain ⟨f, _, _, rfl⟩ := h
  by_cases hp : LinEqSat x (f, true)
  · have hn : ¬ LinEqSat x (f, false) := by simpa [LinEqSat] using hp
    exact sat_mono Finset.subset_union_left (sat_erase_of_not hn hc)
  · exact sat_mono Finset.subset_union_right (sat_erase_of_not hp hd)

private def Step [DecidableEq W] (G : Set (LinClause W)) (π : List (LinClause W))
    (C : LinClause W) : Prop :=
  ∃ τ, IsLinDerivation G τ ∧ τ.length ≤ π.length + 1 ∧
    (∀ D ∈ π, D ∈ τ) ∧ Covered τ C

private theorem step_reuse [DecidableEq W] {G : Set (LinClause W)} {π : List (LinClause W)}
    {C : LinClause W} (hπ : IsLinDerivation G π) (h : Covered π C) : Step G π C :=
  ⟨π, hπ, Nat.le_succ _, fun _ hD => hD, h⟩

private theorem step_append [DecidableEq W] {G : Set (LinClause W)} {π : List (LinClause W)}
    {C D : LinClause W} (h : IsLinDerivation G (D :: π)) (hsub : D ⊆ C) : Step G π C :=
  ⟨D :: π, h, Nat.le_refl _, fun _ hD => List.mem_cons_of_mem _ hD,
    Or.inr ⟨D, List.mem_cons_self, hsub⟩⟩

private theorem step_weaken [DecidableEq W] {G : Set (LinClause W)}
    {π : List (LinClause W)} {C D : LinClause W} (hπ : IsLinDerivation G π)
    (hC : Covered π C) (h : ∀ x : W → Bool, LinClauseSat x C → LinClauseSat x D) : Step G π D := by
  rcases hC with hC | ⟨R, hR, hRC⟩
  · exact step_reuse hπ (Or.inl fun x => h x (hC x))
  · exact step_append (IsLinDerivation.weak hπ hR fun x hs => h x (sat_mono hRC hs))
      Finset.Subset.rfl

private theorem step_resolve_representatives [DecidableEq W] {G : Set (LinClause W)}
    {π : List (LinClause W)} {C D R C' D' S : LinClause W} (hπ : IsLinDerivation G π)
    (h : IsLinResolvent C D R) (hR : R ⊆ S)
    (hc : C' ∈ π) (hd : D' ∈ π) (hc' : C' ⊆ C) (hd' : D' ⊆ D) : Step G π S := by
  obtain ⟨f, _, _, rfl⟩ := h
  by_cases hcf : (f, false) ∈ C'
  · by_cases hdf : (f, true) ∈ D'
    · refine step_append (IsLinDerivation.res hπ hc hd ⟨f, hcf, hdf, rfl⟩) ?_
      exact (Finset.union_subset_union (Finset.erase_subset_erase _ hc')
        (Finset.erase_subset_erase _ hd')).trans hR
    · apply step_reuse hπ
      refine Or.inr ⟨D', hd, fun q hq => hR (Finset.mem_union.mpr (Or.inr ?_))⟩
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hdf hq, hd' hq⟩
  · apply step_reuse hπ
    refine Or.inr ⟨C', hc, fun q hq => hR (Finset.mem_union.mpr (Or.inl ?_))⟩
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hcf hq, hc' hq⟩

private theorem step_resolve [DecidableEq V] [Fintype W] [DecidableEq W]
    (σ : V → Coordinate W) {G : Set (LinClause W)} {π : List (LinClause W)}
    {C D R : LinClause V} (hπ : IsLinDerivation G π) (h : IsLinResolvent C D R)
    (hC : Covered π (clause σ C)) (hD : Covered π (clause σ D)) : Step G π (clause σ R) := by
  rcases hC with hC | ⟨C', hc, hc'⟩
  · apply step_weaken hπ hD
    intro x hx
    exact (clause_sat_iff σ R x).mpr (resolvent_sat h
      ((clause_sat_iff σ C x).mp (hC x)) ((clause_sat_iff σ D x).mp hx))
  · rcases hD with hD | ⟨D', hd, hd'⟩
    · apply step_weaken hπ (Or.inr ⟨C', hc, hc'⟩)
      intro x hx
      exact (clause_sat_iff σ R x).mpr (resolvent_sat h
        ((clause_sat_iff σ C x).mp hx) ((clause_sat_iff σ D x).mp (hD x)))
    · obtain ⟨R', hR', hr | hr⟩ := resolvent_image_subclause σ C D R h
      · exact step_resolve_representatives hπ hr hR' hc hd hc' hd'
      · exact step_resolve_representatives hπ hr hR' hd hc hd' hc'

private theorem step_tracks [Fintype W] [DecidableEq W] (σ : V → Coordinate W)
    {G : Set (LinClause W)} {π : List (LinClause V)} {τ : List (LinClause W)}
    {C : LinClause V} (hlen : τ.length ≤ π.length)
    (hcovered : ∀ D ∈ π, Covered τ (clause σ D)) (hstep : Step G τ (clause σ C)) :
    ∃ υ, IsLinDerivation G υ ∧ υ.length ≤ (C :: π).length ∧
      ∀ D ∈ C :: π, Covered υ (clause σ D) := by
  obtain ⟨υ, hu, hlu, hmem, hC⟩ := hstep
  refine ⟨υ, hu, hlu.trans (Nat.succ_le_succ hlen), ?_⟩
  intro D hD
  rcases List.mem_cons.mp hD with rfl | hD
  · exact hC
  · rcases hcovered D hD with hvalid | ⟨B, hB, hsub⟩
    · exact Or.inl hvalid
    · exact Or.inr ⟨B, hmem B hB, hsub⟩

private theorem derivation_pullback [DecidableEq V] [Fintype W] [DecidableEq W]
    (σ : V → Coordinate W) (F : Set (LinClause V)) (G : Set (LinClause W))
    (hF : ∀ C ∈ F, Valid (clause σ C) ∨ ∃ D ∈ G, D ⊆ clause σ C)
    {π : List (LinClause V)} (h : IsLinDerivation F π) :
    ∃ τ, IsLinDerivation G τ ∧ τ.length ≤ π.length ∧
      ∀ C ∈ π, Covered τ (clause σ C) := by
  induction h with
  | nil => exact ⟨[], .nil, Nat.le_refl _, by simp⟩
  | @ax π C _ hC ih =>
    obtain ⟨τ, hτ, hlen, hcov⟩ := ih
    apply step_tracks σ hlen hcov
    rcases hF C hC with hval | ⟨D, hD, hsub⟩
    · exact step_reuse hτ (Or.inl hval)
    · exact step_append (IsLinDerivation.ax hτ hD) hsub
  | @res π C D R _ hC hD hr ih =>
    obtain ⟨τ, hτ, hlen, hcov⟩ := ih
    exact step_tracks σ hlen hcov (step_resolve σ hτ hr (hcov C hC) (hcov D hD))
  | @weak π C D _ hC hw ih =>
    obtain ⟨τ, hτ, hlen, hcov⟩ := ih
    apply step_tracks σ hlen hcov
    apply step_weaken hτ (hcov C hC)
    intro x hx
    exact (clause_sat_iff σ D x).mpr (hw _ ((clause_sat_iff σ C x).mp hx))

/-- A signed substitution with constants transports refutations without increasing line count.
Each projected axiom must be valid or contain a target axiom as a subclause. -/
theorem refutation_pullback [DecidableEq V] [Fintype W] [DecidableEq W]
    (σ : V → Coordinate W) (F : Set (Clause V)) (G : Set (Clause W))
    (hF : ∀ C ∈ F, (∀ x : W → Bool, LinClauseSat x (clause σ (linOfClause C))) ∨
      ∃ D ∈ G, linOfClause D ⊆ clause σ (linOfClause C))
    {π : List (LinClause V)} (h : IsLinRefutation F π) :
    ∃ τ, IsLinRefutation G τ ∧ τ.length ≤ π.length := by
  have hAx : ∀ C ∈ (fun D => linOfClause D) '' F,
      Valid (clause σ C) ∨ ∃ D ∈ (fun E => linOfClause E) '' G, D ⊆ clause σ C := by
    rintro _ ⟨C, hC, rfl⟩
    rcases hF C hC with hvalid | ⟨D, hD, hsub⟩
    · exact Or.inl hvalid
    · exact Or.inr ⟨linOfClause D, ⟨D, hD, rfl⟩, hsub⟩
  obtain ⟨τ, hτ, hlen, hcov⟩ := derivation_pullback σ _ _ hAx h.1
  have hEmpty : clause σ (∅ : LinClause V) = ∅ := Finset.image_empty _
  have hmem := hcov ∅ h.2
  rw [hEmpty] at hmem
  rcases hmem with hvalid | ⟨D, hD, hsub⟩
  · obtain ⟨q, hq, _⟩ := hvalid (fun _ => false)
    exact (Finset.notMem_empty q hq).elim
  · have heq := Finset.subset_empty.mp hsub
    exact ⟨τ, ⟨hτ, heq ▸ hD⟩, hlen⟩

#print axioms refutation_pullback

end AffinePullback
