import Mathlib
import PEqualNP.Defs.ProofComplexity
import PEqualNP.ProofComplexity.Helpers.Resolution

namespace PhaseNormalization

open PEqualNP.ProofComplexity

def rewire (p f : V → Bool) (v : V × Bool) : Bool :=
  if v.2 then f v.1 ^^ p v.1 else f v.1

def rephaseLiteral (p : V → Bool) (l : Literal (V × Bool)) : Literal V :=
  (l.1.1, if l.1.2 then l.2 ^^ p l.1.1 else l.2)

def rephased [DecidableEq V] (p : V → Bool) (C : Clause (V × Bool)) : Clause V :=
  C.image (rephaseLiteral p)

private theorem rephase_literal_sat_iff (p f : V → Bool) (l : Literal (V × Bool)) :
    rewire p f l.1 = l.2 ↔ f (rephaseLiteral p l).1 = (rephaseLiteral p l).2 := by
  obtain ⟨⟨v, j⟩, s⟩ := l
  cases j
  · rfl
  · cases hp : p v <;> cases hf : f v <;> cases s <;> simp [rewire, rephaseLiteral, hp, hf]

theorem rephase_clause_sat_iff [DecidableEq V] (p f : V → Bool) (C : Clause (V × Bool)) :
    ClauseSat (rewire p f) C ↔ ClauseSat f (rephased p C) := by
  constructor
  · rintro ⟨l, hl, he⟩
    exact ⟨_, Finset.mem_image_of_mem _ hl, (rephase_literal_sat_iff p f l).mp he⟩
  · rintro ⟨l, hl, he⟩
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨m, hm, (rephase_literal_sat_iff p f m).mpr he⟩

abbrev HasOpposite (S : Clause V) : Prop :=
  ∃ l ∈ S, (l.1, !l.2) ∈ S

theorem true_on_fixed_phase_iff [DecidableEq V] (S : Clause V) (a : V) (b : Bool) :
    (∀ f : V → Bool, f a = b → ClauseSat f S) ↔ (a, b) ∈ S ∨ HasOpposite S := by
  constructor
  · intro hs
    by_contra hn
    obtain ⟨hfixed, hpair⟩ := not_or.mp hn
    let f : V → Bool := fun v => if v = a then b else if (v, true) ∈ S then false else true
    obtain ⟨⟨v, s⟩, hvs, hf⟩ := hs f (by simp [f])
    by_cases hv : v = a
    · subst v
      have he : b = s := by simpa [f] using hf
      exact hfixed (he.symm ▸ hvs)
    · by_cases hm : (v, true) ∈ S
      · have he : false = s := by simpa [f, hv, hm] using hf
        have hl : (v, false) ∈ S := he.symm ▸ hvs
        exact hpair ⟨(v, true), hm, hl⟩
      · have he : true = s := by simpa [f, hv, hm] using hf
        exact hm (he.symm ▸ hvs)
  · rintro (hfixed | ⟨⟨v, s⟩, hl, hnot⟩) f hf
    · exact ⟨(a, b), hfixed, hf⟩
    · cases h : f v <;> cases s
      · exact ⟨_, hl, h⟩
      · exact ⟨_, hnot, h⟩
      · exact ⟨_, hnot, h⟩
      · exact ⟨_, hl, h⟩

def normalize [DecidableEq V] (p : V → Bool) (a : V) (b : Bool) (C : Clause (V × Bool)) :
    Option (Clause V) :=
  let S := rephased p C
  if (a, b) ∈ S ∨ HasOpposite S then none else some (S.filter (fun l => l.1 ≠ a))

def normalizedSat (f : V → Bool) : Option (Clause V) → Prop
  | none => True
  | some D => ClauseSat f D

theorem normalize_sat_iff [DecidableEq V] (p f : V → Bool) (a : V) (b : Bool) (hf : f a = b)
    (C : Clause (V × Bool)) :
    ClauseSat (rewire p f) C ↔ normalizedSat f (normalize p a b C) := by
  rw [rephase_clause_sat_iff]
  let S := rephased p C
  change ClauseSat f S ↔ normalizedSat f
    (if (a, b) ∈ S ∨ HasOpposite S then none else some (S.filter (fun l => l.1 ≠ a)))
  by_cases h : (a, b) ∈ S ∨ HasOpposite S
  · have ht := (true_on_fixed_phase_iff S a b).mpr h f hf
    rw [ite_eq_left h]
    exact iff_true_intro ht
  · rw [ite_eq_right h]
    change ClauseSat f S ↔ ClauseSat f (S.filter (fun l => l.1 ≠ a))
    constructor
    · rintro ⟨⟨v, s⟩, hs, hv⟩
      have hne : v ≠ a := by
        rintro rfl
        have he : b = s := hf.symm.trans hv
        exact h (Or.inl (he.symm ▸ hs))
      exact ⟨_, Finset.mem_filter.mpr ⟨hs, hne⟩, hv⟩
    · rintro ⟨l, hl, he⟩
      exact ⟨l, (Finset.mem_filter.mp hl).1, he⟩

private theorem opposite_of_ne (s t : Bool) (h : s ≠ t) : t = !s := by
  cases s <;> cases t <;> simp_all

theorem normalized_card_strict [DecidableEq V] (p q : V → Bool) (a : V) (b c : Bool)
    (C : Clause (V × Bool))
    (hvalid : ∀ f : V → Bool, f a = c → ClauseSat (rewire q f) C)
    {D : Clause V} (hD : normalize p a b C = some D) : D.card < C.card := by
  let S := rephased p C
  change (if (a, b) ∈ S ∨ HasOpposite S then none else some (S.filter (fun l => l.1 ≠ a))) =
    some D at hD
  have hn : ¬ ((a, b) ∈ S ∨ HasOpposite S) := by
    intro h
    rw [ite_eq_left h] at hD
    contradiction
  have he : S.filter (fun l => l.1 ≠ a) = D := by
    rw [ite_eq_right hn] at hD
    exact Option.some.inj hD
  rw [← he]
  have hq := (true_on_fixed_phase_iff (rephased q C) a c).mp
    (fun f hf => (rephase_clause_sat_iff q f C).mp (hvalid f hf))
  rcases hq with hfixed | ⟨l, hl, hl'⟩
  · obtain ⟨u, hu, hU⟩ := Finset.mem_image.mp hfixed
    have hmem : rephaseLiteral p u ∈ S := Finset.mem_image_of_mem _ hu
    have hv : (rephaseLiteral p u).1 = a := congrArg Prod.fst hU
    have hproper : S.filter (fun l => l.1 ≠ a) ⊂ S := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hmem' : rephaseLiteral p u ∈ S.filter (fun l => l.1 ≠ a) := heq.symm ▸ hmem
      exact (Finset.mem_filter.mp hmem').2 hv
    exact (Finset.card_lt_card hproper).trans_le Finset.card_image_le
  · obtain ⟨u, hu, hU⟩ := Finset.mem_image.mp hl
    obtain ⟨v, hv, hV⟩ := Finset.mem_image.mp hl'
    have huv : u ≠ v := by
      intro heq
      subst v
      exact (Bool.eq_not_self l.2).mp (congrArg Prod.snd (hU.symm.trans hV))
    have sameBlock : (rephaseLiteral p u).1 = (rephaseLiteral p v).1 :=
      (congrArg Prod.fst hU).trans (congrArg Prod.fst hV).symm
    have collision : rephaseLiteral p u = rephaseLiteral p v := by
      apply Prod.ext sameBlock
      by_contra hh
      have hs := opposite_of_ne _ _ hh
      have hPair : ((rephaseLiteral p u).1, !(rephaseLiteral p u).2) = rephaseLiteral p v :=
        Prod.ext sameBlock hs.symm
      have hm := Finset.mem_image_of_mem (rephaseLiteral p) hv
      rw [← hPair] at hm
      exact hn (Or.inr ⟨_, Finset.mem_image_of_mem _ hu, hm⟩)
    have hthin : S.card < C.card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro hEq
      exact huv ((Finset.card_image_iff.mp hEq) hu hv collision)
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt hthin

def phaseCNF [DecidableEq V] (Γ : Set (Clause (V × Bool))) (p : V → Bool) (a : V) (b : Bool) :
    Set (Clause V) :=
  insert {(a, b)} {D | ∃ C ∈ Γ, normalize p a b C = some D}

theorem phase_cnf_sat_iff [DecidableEq V] (Γ : Set (Clause (V × Bool))) (p f : V → Bool)
    (a : V) (b : Bool) :
    Satisfies f (phaseCNF Γ p a b) ↔ f a = b ∧ Satisfies (rewire p f) Γ := by
  have pin : ClauseSat f ({(a, b)} : Clause V) ↔ f a = b := by simp [ClauseSat]
  constructor
  · intro h
    have hf : f a = b := pin.mp (h _ (Set.mem_insert _ _))
    refine ⟨hf, ?_⟩
    intro C hC
    apply (normalize_sat_iff p f a b hf C).mpr
    cases hD : normalize p a b C with
    | none => trivial
    | some D => exact h D (Or.inr ⟨C, hC, hD⟩)
  · rintro ⟨hf, h⟩ D (rfl | ⟨C, hC, hD⟩)
    · exact pin.mpr hf
    · have ht := (normalize_sat_iff p f a b hf C).mp (h C hC)
      rw [hD] at ht
      exact ht

theorem phase_cnf_width [DecidableEq V] (Γ : Set (Clause (V × Bool))) (p q : V → Bool)
    (a : V) (b c : Bool) (k : ℕ) (hk : 0 < k)
    (hw : ∀ C ∈ Γ, C.card ≤ k + 1)
    (hvalid : ∀ f : V → Bool, f a = c → Satisfies (rewire q f) Γ) :
    ∀ D ∈ phaseCNF Γ p a b, D.card ≤ k := by
  rintro D (rfl | ⟨C, hC, hD⟩)
  · simpa only [Finset.card_singleton] using Nat.succ_le_of_lt hk
  · have hlt := normalized_card_strict p q a b c C (fun f hf => hvalid f hf C hC) hD
    have hmax := hw C hC
    omega

theorem retained_valid_on_fixed_phase [DecidableEq V] {F Γ : Set (Clause (V × Bool))}
    {π : List (Clause (V × Bool))} (hπ : IsDerivation F π)
    (hΓ : ∀ C ∈ Γ, C ∈ π) (q : V → Bool) (a : V) (c : Bool)
    (hF : ∀ f : V → Bool, f a = c → Satisfies (rewire q f) F) :
    ∀ f : V → Bool, f a = c → Satisfies (rewire q f) Γ := by
  intro f hf C hC
  exact PEqualNP.ProofComplexity.Helpers.derivation_sound _ hπ (hF f hf) C (hΓ C hC)

def parity (g : (V × Bool) → Bool) (v : V) : Bool := g (v, false) ^^ g (v, true)

def ExtendsParity (Γ : Set (Clause (V × Bool))) (p : V → Bool) : Prop :=
  ∃ g : (V × Bool) → Bool, Satisfies g Γ ∧ parity g = p

theorem extends_iff_orientation [DecidableEq V] (Γ : Set (Clause (V × Bool))) (p : V → Bool) :
    ExtendsParity Γ p ↔ ∃ f : V → Bool, Satisfies (rewire p f) Γ := by
  constructor
  · rintro ⟨g, hg, hp⟩
    refine ⟨fun v => g (v, false), ?_⟩
    have he : rewire p (fun v => g (v, false)) = g := by
      rw [← hp]
      funext v
      obtain ⟨v, j⟩ := v
      cases j
      · rfl
      · cases h₀ : g (v, false) <;> cases h₁ : g (v, true) <;> simp [rewire, parity, h₀, h₁]
    rwa [he]
  · rintro ⟨f, hf⟩
    refine ⟨rewire p f, hf, ?_⟩
    funext v
    cases hp : p v <;> cases hF : f v <;> simp [parity, rewire, hp, hF]

def positiveSource [DecidableEq V] (a : V) : Clause (V × Bool) :=
  {((a, false), true), ((a, true), true)}

private theorem source_sat_iff [DecidableEq V] (p f : V → Bool) (a : V) :
    ClauseSat (rewire p f) (positiveSource a) ↔ f a = true ∨ p a = true := by
  cases hp : p a <;> cases hf : f a <;> simp [positiveSource, rewire, ClauseSat, hp, hf]

theorem source_response_iff [DecidableEq V] (Γ : Set (Clause (V × Bool))) (p : V → Bool)
    (a : V) : ExtendsParity (insert (positiveSource a) Γ) p ↔
    Satisfiable (phaseCNF Γ p a true) ∨ (p a = true ∧ Satisfiable (phaseCNF Γ p a false)) := by
  rw [extends_iff_orientation]
  constructor
  · rintro ⟨f, h⟩
    have hA := (source_sat_iff p f a).mp (h _ (Set.mem_insert _ _))
    have hΓ : Satisfies (rewire p f) Γ := fun C hC => h C (Or.inr hC)
    cases hf : f a
    · exact Or.inr ⟨hA.resolve_left (by simp [hf]), f, (phase_cnf_sat_iff Γ p f a _).mpr ⟨hf, hΓ⟩⟩
    · exact Or.inl ⟨f, (phase_cnf_sat_iff Γ p f a _).mpr ⟨hf, hΓ⟩⟩
  · rintro (⟨f, h⟩ | ⟨hp, f, h⟩)
    · obtain ⟨hf, hΓ⟩ := (phase_cnf_sat_iff Γ p f a _).mp h
      refine ⟨f, ?_⟩
      rintro C (rfl | hC)
      · exact (source_sat_iff p f a).mpr (Or.inl hf)
      · exact hΓ C hC
    · obtain ⟨_, hΓ⟩ := (phase_cnf_sat_iff Γ p f a _).mp h
      refine ⟨f, ?_⟩
      rintro C (rfl | hC)
      · exact (source_sat_iff p f a).mpr (Or.inr hp)
      · exact hΓ C hC

#print axioms true_on_fixed_phase_iff
#print axioms normalize_sat_iff
#print axioms normalized_card_strict
#print axioms phase_cnf_sat_iff
#print axioms phase_cnf_width
#print axioms retained_valid_on_fixed_phase
#print axioms source_response_iff

end PhaseNormalization
