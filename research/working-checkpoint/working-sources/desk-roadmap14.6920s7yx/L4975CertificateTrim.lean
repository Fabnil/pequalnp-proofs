import Mathlib.Data.Finset.Lattice.Lemmas

namespace PEqualNP.Outside.L_meta_4975.CertificateTrim

abbrev Choices (s : ℕ) := Fin s → Bool
abbrev Certificates (s : ℕ) := Choices s → ℕ → Finset ℕ

def Initial (n : ℕ) {s : ℕ} (cert : Certificates s) : Prop :=
  ∀ σ, ∀ i < n, cert σ i = {i}

def Steps (n : ℕ) {s : ℕ} (cert : Certificates s) : Prop :=
  ∀ j : Fin s, ∃ a < n + j.val, ∃ b < n + j.val,
    (∀ σ, cert σ (n + j.val) = cert σ a ∪ cert σ b) ∨
    (∀ σ, cert σ (n + j.val) = if σ j then cert σ a else cert σ b) ∨
    ∀ σ, cert σ (n + j.val) = ∅

def trimChoices {n s : ℕ} (cert : Certificates s) (out cutoff : ℕ) (σ : Choices s) :
    Choices s :=
  fun j =>
    if j.val < cutoff ∧ cert σ (n + j.val) ⊆ cert σ out then σ j else false

private theorem gateIndex {n s w : ℕ} (hn : n ≤ w) (hw : w < n + s) :
    ∃ j : Fin s, n + j.val = w := by
  refine ⟨⟨w - n, by omega⟩, ?_⟩
  change n + (w - n) = w
  omega

/-- A wire below the cutoff is preserved if its original certificate is contained in the output
certificate. Its active predecessors satisfy the same inclusion. -/
theorem retained_certificate {n s out cutoff : ℕ} {cert : Certificates s}
    (initial : Initial n cert) (steps : Steps n cert) (σ : Choices s) :
    ∀ w < n + s, w < n + cutoff → cert σ w ⊆ cert σ out →
      cert (trimChoices (n := n) cert out cutoff σ) w = cert σ w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hsize hcut contained
    by_cases input : w < n
    · rw [initial _ w input, initial _ w input]
    obtain ⟨j, index⟩ := gateIndex (Nat.le_of_not_gt input) hsize
    obtain ⟨a, ha, b, hb, form⟩ := steps j
    rw [index] at ha hb form
    rcases form with join | choose | empty
    · have children : cert σ a ∪ cert σ b ⊆ cert σ out := by
        simpa only [join σ] using contained
      rw [join _, join σ,
        ih a ha (ha.trans hsize) (ha.trans hcut) (Finset.union_subset_left children),
        ih b hb (hb.trans hsize) (hb.trans hcut) (Finset.union_subset_right children)]
    · have before : j.val < cutoff := by omega
      have keep : trimChoices (n := n) cert out cutoff σ j = σ j := by
        simp [trimChoices, before, index, contained]
      rw [choose _, choose σ, keep]
      cases choice : σ j with
      | false =>
        have sub : cert σ b ⊆ cert σ out := by
          simpa [choose σ, choice] using contained
        simpa only [choice, Bool.false_eq_true, ite_false] using
          ih b hb (hb.trans hsize) (hb.trans hcut) sub
      | true =>
        have sub : cert σ a ⊆ cert σ out := by
          simpa [choose σ, choice] using contained
        simpa only [choice, ite_true] using ih a ha (ha.trans hsize) (ha.trans hcut) sub
    · rw [empty _, empty σ]

/-- If a retained true switch is encountered, its certificate comes from the original output.
Union and default switch branches otherwise contribute only from the all-false certificate. -/
theorem trim_subset {n s out cutoff : ℕ} {cert : Certificates s}
    (initial : Initial n cert) (steps : Steps n cert) (σ : Choices s) :
    ∀ w < n + s, cert (trimChoices (n := n) cert out cutoff σ) w ⊆
      cert (fun _ => false) w ∪ cert σ out := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hsize
    by_cases input : w < n
    · rw [initial _ w input, initial _ w input]
      exact Finset.subset_union_left
    obtain ⟨j, index⟩ := gateIndex (Nat.le_of_not_gt input) hsize
    obtain ⟨a, ha, b, hb, form⟩ := steps j
    rw [index] at ha hb form
    rcases form with join | choose | empty
    · rw [join _, join (fun _ => false)]
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · rcases Finset.mem_union.mp (ih a ha (ha.trans hsize) hi) with hz | horig
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz)
        · exact Finset.mem_union_right _ horig
      · rcases Finset.mem_union.mp (ih b hb (hb.trans hsize) hi) with hz | horig
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)
        · exact Finset.mem_union_right _ horig
    · cases choice : trimChoices (n := n) cert out cutoff σ j with
      | false =>
        simpa [choose _, choose (fun _ => false), choice] using ih b hb (hb.trans hsize)
      | true =>
        have keep : j.val < cutoff ∧ cert σ (n + j.val) ⊆ cert σ out := by
          by_contra removed
          simp [trimChoices, removed] at choice
        have hcut : w < n + cutoff := by omega
        have contained : cert σ w ⊆ cert σ out := by simpa only [index] using keep.2
        rw [retained_certificate initial steps σ w hsize hcut contained]
        exact contained.trans Finset.subset_union_right
    · rw [empty _]
      exact Finset.empty_subset _

theorem trim_output {n s out cutoff : ℕ} {cert : Certificates s}
    (initial : Initial n cert) (steps : Steps n cert) (hout : out < n + s) (σ : Choices s) :
    let trimmed := trimChoices (n := n) cert out cutoff σ
    cert trimmed out ⊆ cert (fun _ => false) out ∪ cert σ out ∧
      (s ≤ cutoff → cert trimmed out = cert σ out) := by
  refine ⟨trim_subset initial steps σ out hout, ?_⟩
  intro full
  exact retained_certificate initial steps σ out hout (by omega) (fun _ h => h)

end PEqualNP.Outside.L_meta_4975.CertificateTrim
