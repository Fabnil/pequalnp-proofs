import PairMaskGap
import CbEssentialSupport

namespace PEqualNP.ResolutionCover.SliceComparator.ListRecoveryCutGap

open PairMaskGap
open PEqualNP.Outside.L_lib_823 (Cb)

variable {m q n w k ell : ℕ}

abbrev Encoding (n m q : ℕ) := (Fin n → Bool) → Fin m → Fin q
abbrev Test (n w : ℕ) := (Fin n → Bool) → (Fin w → Bool) → Bool

def Compatible (codeword : Fin m → Fin q) (J : Finset (Fin m))
    (excluded : Fin m → Finset (Fin q)) : Prop :=
  ∀ i ∈ J, codeword i ∈ excluded i

def GoodCandidate (test : Test n w) (z : Fin n → Bool) : Prop :=
  ∀ u, test z u = true

/-- A challenge is required precisely when every compatible message has
a witness that falsifies its universal test. -/
inductive Positive (encode : Encoding n m q) (test : Test n w) (k ell : ℕ) :
    Mask m q → Prop
  | baseline (i : Fin m) : Positive encode test k ell (baselineWord i)
  | challenge (J : Finset (Fin m)) (excluded : Fin m → Finset (Fin q))
      (enough : k ≤ J.card) (small : ∀ i ∈ J, (excluded i).card ≤ ell)
      (bad : ∀ z, Compatible (encode z) J excluded → ∃ u, test z u = false) :
      Positive encode test k ell (challengeWord J excluded)

def Separates (encode : Encoding n m q) (test : Test n w) (k ell : ℕ)
    (f : Mask m q → Bool) : Prop :=
  f (fun _ => false) = false ∧ ∀ X, Positive encode test k ell X → f X = true

theorem accepts_all_challenges_of_no_good (encode : Encoding n m q) (test : Test n w)
    (none : ¬ ∃ z, GoodCandidate test z) {J : Finset (Fin m)}
    {excluded : Fin m → Finset (Fin q)} (enough : k ≤ J.card)
    (small : ∀ i ∈ J, (excluded i).card ≤ ell) :
    Positive encode test k ell (challengeWord J excluded) := by
  refine .challenge J excluded enough small (fun z _ => ?_)
  by_contra! impossible
  exact none ⟨z,fun u => Bool.eq_true_of_not_eq_false (impossible u)⟩

theorem not_positive_zero (encode : Encoding n m q) (test : Test n w)
    (groups : 0 < k) (room : ell < q) :
    ¬ Positive encode test k ell (fun _ => false) := by
  intro positive
  generalize fixed : (fun _ : Fin m × Fin q => false) = X at positive
  cases positive with
  | baseline i =>
    have equal := congrFun fixed (i,⟨0, by omega⟩)
    simp [baselineWord] at equal
  | challenge J excluded enough small bad =>
    obtain ⟨i,member⟩ := Finset.card_pos.mp (groups.trans_le enough)
    have missing : ∃ a : Fin q, a ∉ excluded i := by
      by_contra! all
      have full : excluded i = Finset.univ := Finset.eq_univ_of_forall all
      have few := small i member
      rw [full,Finset.card_univ,Fintype.card_fin] at few
      omega
    obtain ⟨a,outside⟩ := missing
    have equal := congrFun fixed (i,a)
    simp [challengeWord,member,outside] at equal

theorem codeword_separator (encode : Encoding n m q) (test : Test n w)
    {z : Fin n → Bool} (good : GoodCandidate test z) :
    Separates encode test k ell (pinOr (pins fun i => {encode z i})) := by
  refine ⟨pinOr_rejectsZero _, ?_⟩
  intro X positive
  cases positive with
  | baseline i =>
    exact pinOr_pins_accepts_baseline _ (fun j => ⟨encode z j,by simp⟩) i
  | challenge J excluded _ _ bad =>
    apply (codeword_or_challenge_iff (encode z) excluded J).mpr
    by_contra! compatible
    obtain ⟨u,failed⟩ := bad z compatible
    simp [good u] at failed

theorem always_small_separator (encode : Encoding n m q) (test : Test n w)
    (kPos : 0 < k) (range : k ≤ m) (alphabet : ell+1 ≤ q) :
    ∃ f, Cb (Fin m × Fin q) (m+ell*(m-k+1)-1) f ∧ Separates encode test k ell f := by
  obtain ⟨S,_,compiled,zero,baselines,challenges⟩ :=
    exists_all_challenges_pinOr (m:=m) k ell kPos range alphabet
  refine ⟨pinOr S,compiled,zero,?_⟩
  intro X positive
  cases positive with
  | baseline i => exact baselines i
  | challenge J excluded enough small _ => exact challenges J excluded enough small

theorem separator_budget_of_no_good {encode : Encoding n m q} {test : Test n w}
    {s : ℕ} {f : Mask m q → Bool} (range : k ≤ m) (none : ¬ ∃ z, GoodCandidate test z)
    (compiled : Cb (Fin m × Fin q) s f) (correct : Separates encode test k ell f) :
    m+ell*(m-k+1)-1 ≤ s := by
  obtain ⟨S,within,reads⟩ := cb_essential_support compiled
  have lower := support_card_ge_of_all_challenges k ell range reads correct.1
    (fun i => correct.2 _ (.baseline i))
    (fun J excluded enough small => correct.2 _
      (accepts_all_challenges_of_no_good encode test none enough small))
  omega

theorem separator_budget_of_baselines {encode : Encoding n m q} {test : Test n w}
    {s : ℕ} {f : Mask m q → Bool} (compiled : Cb (Fin m × Fin q) s f)
    (correct : Separates encode test k ell f) : m-1 ≤ s := by
  obtain ⟨S,within,reads⟩ := cb_essential_support compiled
  have lower := support_card_ge_of_baselines reads correct.1
    (fun i => correct.2 _ (.baseline i))
  omega

/-- The two size optima are exact. Both circuits are ordinary fan-in-two. -/
theorem compiled_separator_exact (encode : Encoding n m q) (test : Test n w) {s : ℕ}
    (kPos : 0 < k) (range : k ≤ m) (alphabet : ell+1 ≤ q) :
    (∃ f, Cb (Fin m × Fin q) s f ∧ Separates encode test k ell f) ↔
      (m-1 ≤ s ∧ ∃ z, GoodCandidate test z) ∨ m+ell*(m-k+1)-1 ≤ s := by
  classical
  constructor
  · rintro ⟨f,compiled,correct⟩
    by_cases good : ∃ z, GoodCandidate test z
    · exact Or.inl ⟨separator_budget_of_baselines compiled correct,good⟩
    · exact Or.inr (separator_budget_of_no_good range good compiled correct)
  · rintro (⟨small,z,good⟩ | enough)
    · exact ⟨_,(cb_codeword_or (kPos.trans_le range) (encode z)).mono small,
        codeword_separator encode test good⟩
    · obtain ⟨f,compiled,correct⟩ := always_small_separator encode test kPos range alphabet
      exact ⟨f,compiled.mono enough,correct⟩

end PEqualNP.ResolutionCover.SliceComparator.ListRecoveryCutGap
