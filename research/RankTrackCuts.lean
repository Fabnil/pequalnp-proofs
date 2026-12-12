import Mathlib

namespace RankTrackCuts

structure Letter (Q : Type*) [LinearOrder Q] (r : ℕ) where
  output : Fin r → Q
  increasing : StrictMono output
  kernel : Q → Fin r
  monotone_kernel : Monotone kernel

variable {Q : Type*} [LinearOrder Q] {r : ℕ}

def Letter.apply (f : Letter Q r) (x : Q) : Q :=
  f.output (f.kernel x)

/-- A composition of ordered rank-r maps keeps all tracks exactly when the
map from earlier outputs to later kernel classes is injective. -/
def Compatible (f g : Letter Q r) : Prop :=
  ∀ i, g.kernel (f.output i) = i

theorem compatible_iff_injective (f g : Letter Q r) :
    Compatible f g ↔ Function.Injective (g.kernel ∘ f.output) := by
  constructor
  · intro h i j e
    simpa only [Function.comp_apply, h i, h j] using e
  · intro h
    have hm : Monotone (g.kernel ∘ f.output) :=
      g.monotone_kernel.comp f.increasing.monotone
    have hid := (hm.strictMono_of_injective h).eq_id
    intro i
    exact congrFun hid i

theorem apply_output {f g : Letter Q r} (h : Compatible f g) (i : Fin r) :
    g.apply (f.output i) = g.output i := by
  simp only [Letter.apply, h i]

/-- The implications across all possible previous and next letters of a
phase are exactly the condition for a common layer cut. -/
theorem common_layer_iff (previous next : Set (Letter Q r)) (S : Set (Fin r)) :
    (∀ f ∈ previous, ∀ g ∈ next, ∀ i ∈ S, g.kernel (f.output i) ∈ S) ↔
      ∃ C : Set Q,
        (∀ f ∈ previous, ∀ i ∈ S, f.output i ∈ C) ∧
        (∀ g ∈ next, ∀ x ∈ C, g.kernel x ∈ S) := by
  constructor
  · intro h
    refine ⟨{x | ∃ f ∈ previous, ∃ i ∈ S, f.output i = x}, ?_, ?_⟩
    · exact fun f hf i hi => ⟨f, hf, i, hi, rfl⟩
    · rintro g hg x ⟨f, hf, i, hi, rfl⟩
      exact h f hf g hg i hi
  · rintro ⟨C, hin, hout⟩ f hf g hg i hi
    exact hout g hg _ (hin f hf i hi)

def Coherent (letters : ℕ → Letter Q r) (n : ℕ) (cut : ℕ → Set Q) : Prop :=
  ∀ t < n, ∀ x ∈ cut t, (letters t).apply x ∈ cut (t + 1)

def active (letters : ℕ → Letter Q r) (cut : ℕ → Set Q) (t : ℕ) :
    Set (Fin r) :=
  {j | (letters t).output j ∈ cut (t + 1)}

theorem active_next {letters : ℕ → Letter Q r} {n t : ℕ} {cut : ℕ → Set Q}
    (hc : Coherent letters n cut) (ht : t + 1 < n)
    (hp : Compatible (letters t) (letters (t + 1))) :
    active letters cut t ⊆ active letters cut (t + 1) := by
  intro j hj
  have hn := hc (t + 1) ht _ hj
  simpa only [apply_output hp, active, Set.mem_ofPred_eq] using hn

theorem active_forward {letters : ℕ → Letter Q r} {length : ℕ} {cut : ℕ → Set Q}
    (hc : Coherent letters length cut)
    (hp : ∀ t, t + 1 < length → Compatible (letters t) (letters (t + 1)))
    {m n : ℕ} (hmn : m ≤ n) (hn : n < length) :
    active letters cut m ⊆ active letters cut n := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    exact fun _ h => h
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst m
      exact fun _ h => h
    · exact (ih (by omega) (by omega)).trans (active_next hc hn (hp n hn))

theorem coherent_of_schedule {letters : ℕ → Letter Q r} {n : ℕ}
    {cut : ℕ → Set Q} (S : ℕ → Set (Fin r))
    (hpre : ∀ t < n, ∀ x ∈ cut t, (letters t).kernel x ∈ S t)
    (hpost : ∀ t < n, ∀ i ∈ S t, (letters t).output i ∈ cut (t + 1)) :
    Coherent letters n cut := by
  intro t ht x hx
  exact hpost t ht _ (hpre t ht x hx)

/-- Before the terminal layer, the greatest cut queries the current letter
and excludes its kernel class for the forbidden track. -/
def localSuffixCut (letters : ℕ → Letter Q r) (last : ℕ) (b : Fin r) (t : ℕ) :
    Set Q :=
  if t ≤ last then {x | (letters t).kernel x ≠ b}
  else {x | x ≠ (letters last).output b}

theorem localSuffixCut_is_greatest {letters : ℕ → Letter Q r} {last : ℕ}
    (compatible : ∀ t, t + 1 ≤ last → Compatible (letters t) (letters (t + 1)))
    (b : Fin r) {start : Q} (good : (letters 0).kernel start ≠ b) :
    let C := localSuffixCut letters last b
    Coherent letters (last + 1) C ∧ start ∈ C 0 ∧
      (letters last).output b ∉ C (last + 1) ∧
      ∀ D, Coherent letters (last + 1) D → (letters last).output b ∉ D (last + 1) →
        ∀ t ≤ last + 1, D t ⊆ C t := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht x hx
    have hle : t ≤ last := by omega
    have hne : (letters t).kernel x ≠ b := by simpa [localSuffixCut, hle] using hx
    by_cases hnext : t + 1 ≤ last
    · have hordinal := compatible t hnext ((letters t).kernel x)
      simpa [localSuffixCut, hnext, Letter.apply, hordinal] using hne
    · have heq : t = last := by omega
      subst t
      simp [localSuffixCut, Letter.apply]
      exact fun h => hne ((letters last).increasing.injective h)
  · simpa [localSuffixCut] using good
  · simp [localSuffixCut]
  · intro D hD outside t ht x hx
    by_cases hle : t ≤ last
    · simp [localSuffixCut, hle]
      intro heq
      have entry : b ∈ active letters D t := by
        have step := hD t (by omega) x hx
        simpa [active, Letter.apply, heq] using step
      exact outside (active_forward hD (fun i hi => compatible i (by omega))
        hle (Nat.lt_succ_self _) entry)
    · have heq : t = last + 1 := by omega
      subst t
      simp [localSuffixCut]
      exact fun e => outside (e ▸ hx)

/-- Along a chain ending at a missing track, some probe reads its full
Boolean input. Its index can depend on the cut, independently of the input. -/
theorem some_probe_recovers {Input : Type*} {m : ℕ}
    {included : ℕ → Prop} {label : ℕ → Input → Prop} {value : Input → Prop}
    (first : included 0) (last : ¬ included m)
    (recover : ∀ i < m, included i → ¬ included (i + 1) →
      ∀ x, label i x ↔ value x) :
    ∃ i < m, ∀ x, label i x ↔ value x := by
  classical
  have failure : ∃ i < m, included i ∧ ¬ included (i + 1) := by
    clear recover
    induction m with
    | zero => exact (last first).elim
    | succ m ih =>
      by_cases middle : included m
      · exact ⟨m, Nat.lt_succ_self _, middle, last⟩
      · obtain ⟨i, hi, hp⟩ := ih middle
        exact ⟨i, hi.trans (Nat.lt_succ_self _), hp⟩
  rcases failure with ⟨i, hi, hinc, hexc⟩
  exact ⟨i, hi, recover i hi hinc hexc⟩

end RankTrackCuts
