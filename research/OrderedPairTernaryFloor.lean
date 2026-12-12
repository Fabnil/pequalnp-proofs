import Mathlib

namespace OrderedPairTernaryFloor

def Allowed {A C : Type*} (l : A → Bool) (p : A → A → Bool)
    (c d : A → C) (e f : A → A → C) : Prop :=
  ∀ i j, (if p i j then e i j else f i j) ≠ (if l i then c i else d i) ∧
    (if p i j then e i j else f i j) ≠ (if l j then c j else d j)

/-- Any digit alphabet admitting two directed selectors gives a distinct
residual for every word on the sampled pairs. -/
theorem selector_floor {A C Digit : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype Digit] {m k : ℕ} (l : A → Bool) (p : A → A → Bool)
    (u v : Fin m → A) (hu : Function.Injective u) (hv : Function.Injective v)
    (hleft : ∀ i, l (u i) = true) (hright : ∀ i, l (v i) = false)
    (emb : Digit → C) (sel : Bool → Digit → C)
    (hself : ∀ b x, sel b x ≠ emb x)
    (hcross : ∀ x y, x ≠ y → ∃ b, sel b x = emb y ∨ sel b y = emb x)
    (hcolor : ∀ x y : C, ∃ z, z ≠ x ∧ z ≠ y)
    (hcover : ∃ covers : Fin k → (A → C) → (A → A → C) → Prop,
      ∀ c e, (∃ d f, Allowed l p c d e f) →
      ∃ a, ∃ σ : Equiv.Perm C, ∀ d f,
        Allowed l p c d e f ↔ covers a (σ ∘ d) (fun i j => σ (f i j))) :
    (Fintype.card Digit)^m ≤ k * (Fintype.card C).factorial := by
  classical
  have hdisj (i j : Fin m) : u i ≠ v j := by
    intro h
    have hf := congrArg l h
    rw [hleft, hright] at hf
    contradiction
  let fill : C := Classical.choice inferInstance
  let B (a : Fin m → Digit) : A → C :=
    Function.extend u (fun i => emb (a i)) (Function.extend v (fun i => emb (a i)) (fun _ => fill))
  have hBu (a : Fin m → Digit) (i : Fin m) : B a (u i) = emb (a i) := by
    exact hu.extend_apply _ _ _
  have hBv (a : Fin m → Digit) (i : Fin m) : B a (v i) = emb (a i) := by
    dsimp [B]
    rw [Function.extend_apply' _ _ _ (fun ⟨j,h⟩ => hdisj j i h), hv.extend_apply]
  let test (w : Fin m × Bool) : A × A :=
    if w.2 then (u w.1, v w.1) else (v w.1, u w.1)
  have htinj : Function.Injective test := by
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    cases b <;> cases c <;> simp [test] at he ⊢
    · exact hu he.2
    · exact hdisj i j he.2
    · exact hdisj i j he.1
    · exact hu he.1
  choose safe hsafe using hcolor
  let E (a : Fin m → Digit) (x y : A) : C :=
    Function.extend test (fun w => sel w.2 (a w.1))
      (fun w => safe (B a w.1) (B a w.2)) (x,y)
  have hEt (a : Fin m → Digit) (w : Fin m × Bool) :
      E a (test w).1 (test w).2 = sel w.2 (a w.1) := by
    dsimp only [E]
    rw [Prod.eta, htinj.extend_apply]
  have hEf (a : Fin m → Digit) (i : Fin m) : E a (u i) (v i) = sel true (a i) := by
    simpa [test] using hEt a (i, true)
  have hEr (a : Fin m → Digit) (i : Fin m) : E a (v i) (u i) = sel false (a i) := by
    simpa [test] using hEt a (i, false)
  have hvalid (a : Fin m → Digit) (x y : A) : E a x y ≠ B a x ∧ E a x y ≠ B a y := by
    by_cases htest : ∃ w, test w = (x, y)
    · obtain ⟨⟨i,b⟩, ht⟩ := htest
      have hx : (test (i,b)).1 = x := congrArg Prod.fst ht
      have hy : (test (i,b)).2 = y := congrArg Prod.snd ht
      rw [← hx, ← hy, hEt]
      cases b <;> simp [test, hBu, hBv, hself]
    · dsimp only [E]
      rw [Function.extend_apply' _ _ _ htest]
      exact hsafe _ _
  have hown (a : Fin m → Digit) : Allowed l p (B a) (B a) (E a) (E a) := by
    intro i j
    simpa using hvalid a i j
  have hblocked (a b : Fin m → Digit) (i : Fin m) (t : Bool)
      (hx : sel t (a i) = emb (b i)) :
      ¬ (Allowed l p (B a) (B b) (E a) (E b) ∧
        Allowed l p (B b) (B a) (E b) (E a)) := by
    rintro ⟨hab,hba⟩
    cases t
    · by_cases hp : p (v i) (u i) = true
      · have htest := (hab (v i) (u i)).1
        exact htest (by simp [hp, hright, hEr, hx, hBv])
      · have htest := (hba (v i) (u i)).2
        exact htest (by simp [hp, hleft, hEr, hx, hBu])
    · by_cases hp : p (u i) (v i) = true
      · have htest := (hab (u i) (v i)).2
        exact htest (by simp [hp, hright, hEf, hx, hBv])
      · have htest := (hba (u i) (v i)).1
        exact htest (by simp [hp, hleft, hEf, hx, hBu])
  obtain ⟨covers, hc⟩ := hcover
  choose label rename hmatch using
    (fun a : Fin m → Digit => hc (B a) (E a) ⟨B a, E a, hown a⟩)
  let key (a : Fin m → Digit) : Fin k × Equiv.Perm C := (label a, rename a)
  have hinj : Function.Injective key := by
    intro a b hkey
    by_contra hdiff
    have hlabel : label a = label b := congrArg Prod.fst hkey
    have hrename : rename a = rename b := congrArg Prod.snd hkey
    have hab : Allowed l p (B a) (B b) (E a) (E b) :=
      (hmatch a _ _).mpr (by simpa only [hlabel, hrename] using (hmatch b _ _).mp (hown b))
    have hba : Allowed l p (B b) (B a) (E b) (E a) :=
      (hmatch b _ _).mpr (by simpa only [← hlabel, ← hrename] using (hmatch a _ _).mp (hown a))
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := Function.ne_iff.mp hdiff
    obtain ⟨t, ht | ht⟩ := hcross (a i) (b i) hi
    · exact hblocked a b i t ht ⟨hab,hba⟩
    · exact hblocked b a i t ht ⟨hba,hab⟩
  have hcard := Fintype.card_le_of_injective key hinj
  simpa [Fintype.card_perm] using hcard

private def next3 (x : Fin 3) : Fin 3 := x + 1

theorem ternary_floor {A : Type*} {m k : ℕ} (l : A → Bool) (p : A → A → Bool)
    (u v : Fin m → A) (hu : Function.Injective u) (hv : Function.Injective v)
    (hleft : ∀ i, l (u i) = true) (hright : ∀ i, l (v i) = false)
    (hcover : ∃ covers : Fin k → (A → Fin 3) → (A → A → Fin 3) → Prop,
      ∀ c e, (∃ d f, Allowed l p c d e f) →
      ∃ a, ∃ σ : Equiv.Perm (Fin 3), ∀ d f,
        Allowed l p c d e f ↔ covers a (σ ∘ d) (fun i j => σ (f i j))) :
    3^m ≤ 6*k := by
  have hself : ∀ x : Fin 3, next3 x ≠ x := by decide
  have hcross : ∀ x y : Fin 3, x ≠ y → next3 x = y ∨ next3 y = x := by decide
  have hcolor : ∀ x y : Fin 3, ∃ z, z ≠ x ∧ z ≠ y := by decide
  have h := selector_floor l p u v hu hv hleft hright (fun x : Fin 3 => x)
    (fun _ => next3) (fun _ x => hself x) (fun x y h => ⟨true, hcross x y h⟩) hcolor hcover
  simpa [Nat.factorial, Nat.mul_comm] using h

private def twoNext (q : ℕ) (b : Bool) (x : Fin q) : Fin q :=
  ⟨(x.val + if b then 1 else 2) % q, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

theorem up_to_five_floor {A : Type*} {q m k : ℕ} (hlo : 3 ≤ q) (hhi : q ≤ 5)
    (l : A → Bool) (p : A → A → Bool)
    (u v : Fin m → A) (hu : Function.Injective u) (hv : Function.Injective v)
    (hleft : ∀ i, l (u i) = true) (hright : ∀ i, l (v i) = false)
    (hcover : ∃ covers : Fin k → (A → Fin q) → (A → A → Fin q) → Prop,
      ∀ c e, (∃ d f, Allowed l p c d e f) →
      ∃ a, ∃ σ : Equiv.Perm (Fin q), ∀ d f,
        Allowed l p c d e f ↔ covers a (σ ∘ d) (fun i j => σ (f i j))) :
    q^m ≤ k * q.factorial := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hself : ∀ b (x : Fin q), twoNext q b x ≠ x := by
    interval_cases q <;> decide
  have hcross : ∀ x y : Fin q, x ≠ y →
      ∃ b, twoNext q b x = y ∨ twoNext q b y = x := by
    interval_cases q <;> decide
  have hc : ∀ x y : Fin q, ∃ z, z ≠ x ∧ z ≠ y := by
    interval_cases q <;> decide
  have h := selector_floor l p u v hu hv hleft hright (fun x : Fin q => x)
    (twoNext q) hself hcross hc hcover
  simpa using h

private theorem balanced_weights {N : Type*} (w h : N → ℕ) (r : N) (m : ℕ)
    (hm : 0 < m) (hr : w r = 3*m)
    (hsplit : ∀ t, 1 < w t → ∃ a b, w t = w a + w b ∧ h a < h t ∧ h b < h t) :
    ∃ t, m ≤ w t ∧ w t ≤ 2*m := by
  have aux (q : ℕ) : ∀ t, h t = q → m ≤ w t → ∃ s, m ≤ w s ∧ w s ≤ 2*m := by
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro t ht hl
      by_cases hh : w t ≤ 2*m
      · exact ⟨t, hl, hh⟩
      · obtain ⟨a, b, hab, ha, hb⟩ := hsplit t (by omega)
        by_cases hwa : m ≤ w a
        · exact ih (h a) (by omega) a rfl hwa
        · exact ih (h b) (by omega) b rfl (by omega)
  exact aux (h r) r rfl (by omega)

private theorem balanced_samples (m : ℕ) (l : Fin (3*m) → Bool)
    (hl : m ≤ (Finset.univ.filter fun i => l i = true).card)
    (hh : (Finset.univ.filter fun i => l i = true).card ≤ 2*m) :
    ∃ u v : Fin m → Fin (3*m), Function.Injective u ∧ Function.Injective v ∧
      (∀ i, l (u i) = true) ∧ (∀ i, l (v i) = false) := by
  classical
  let s := (Finset.univ.filter fun i : Fin (3*m) => l i = true)
  let t := (Finset.univ.filter fun i : Fin (3*m) => l i = false)
  have hcard : s.card + t.card = 3*m := by
    have e : t = Finset.univ.filter (fun i : Fin (3*m) => ¬ l i = true) := by
      ext i
      cases hli : l i <;> simp [t, hli]
    rw [e]
    simpa [s] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin (3*m) => l i = true)
  have hlow : m ≤ s.card := hl
  have hhigh : s.card ≤ 2*m := hh
  obtain ⟨u⟩ : Nonempty (Fin m ↪ ↥s) := Function.Embedding.nonempty_of_card_le (by simpa using hlow)
  obtain ⟨v⟩ : Nonempty (Fin m ↪ ↥t) := Function.Embedding.nonempty_of_card_le
    (by simpa using (show m ≤ t.card by omega))
  exact ⟨fun i => (u i).val, fun i => (v i).val,
    Subtype.val_injective.comp u.injective,
    Subtype.val_injective.comp v.injective,
    fun i => (Finset.mem_filter.mp (u i).property).2,
    fun i => (Finset.mem_filter.mp (v i).property).2⟩

theorem additive_ternary_floor {N : Type*} {m k : ℕ} (r : N) (h : N → ℕ)
    (l : N → Fin (3*m) → Bool) (p : N → Fin (3*m) → Fin (3*m) → Bool) :
    let w := fun t => (Finset.univ.filter fun i => l t i = true).card
    0 < m → w r = 3*m →
    (∀ t, 1 < w t → ∃ a b, w t = w a + w b ∧ h a < h t ∧ h b < h t) →
    (∀ t, ∃ covers : Fin k → (Fin (3*m) → Fin 3) → (Fin (3*m) → Fin (3*m) → Fin 3) → Prop,
      ∀ c e, (∃ d f, Allowed (l t) (p t) c d e f) →
      ∃ a, ∃ σ : Equiv.Perm (Fin 3), ∀ d f,
        Allowed (l t) (p t) c d e f ↔ covers a (σ ∘ d) (fun i j => σ (f i j))) →
    3^m ≤ 6*k := by
  dsimp only
  intro hm hr hsplit hcover
  obtain ⟨t, hl, hh⟩ := balanced_weights
    (fun t => (Finset.univ.filter fun i => l t i = true).card) h r m hm hr hsplit
  obtain ⟨u, v, hu, hv, hlu, hlv⟩ := balanced_samples m (l t) hl hh
  exact ternary_floor (l t) (p t) u v hu hv hlu hlv (hcover t)

end OrderedPairTernaryFloor
