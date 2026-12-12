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

namespace OrderedPairTernaryFloor

private def Branch {A C : Type*} (l : A → Bool) (c d : A → C) (i : A) : C :=
  if l i then c i else d i

private def LeftOK {A C : Type*} (l : A → Bool) (p : A → A → Bool)
    (c d : A → C) (e : A → A → C) : Prop :=
  ∀ i j, p i j = true → e i j ≠ Branch l c d i ∧ e i j ≠ Branch l c d j

private theorem complete_right {A C : Type*} {l : A → Bool} {p : A → A → Bool}
    {c d : A → C} {e : A → A → C} (color : ∀ x y : C, ∃ z, z ≠ x ∧ z ≠ y)
    (hal : LeftOK l p c d e) : ∃ f, Allowed l p c d e f := by
  classical
  choose avoid avoids using color
  refine ⟨fun i j => avoid (Branch l c d i) (Branch l c d j), ?_⟩
  intro i j
  by_cases hp : p i j = true
  · simpa [hp, Branch] using hal i j hp
  · simpa [hp, Branch] using avoids (Branch l c d i) (Branch l c d j)

private theorem complete_one_pair {A C : Type*} {l : A → Bool} {p : A → A → Bool}
    {c d : A → C} {e : A → A → C} (color : ∀ x y : C, ∃ z, z ≠ x ∧ z ≠ y)
    (hal : LeftOK l p c d e) {i j : A} (hp : p i j = false) (z : C)
    (zi : z ≠ Branch l c d i) (zj : z ≠ Branch l c d j) :
    ∃ f, Allowed l p c d e f ∧ f i j = z := by
  classical
  obtain ⟨f, hf⟩ := complete_right color hal
  let f' (a b : A) := if (a,b) = (i,j) then z else f a b
  refine ⟨f', ?_, by simp [f']⟩
  intro a b
  by_cases same : (a,b) = (i,j)
  · have ea : a = i := congrArg Prod.fst same
    have eb : b = j := congrArg Prod.snd same
    subst a
    subst b
    simpa [f', hp, Branch] using And.intro zi zj
  · have ff : f' a b = f a b := ite_eq_right same
    simpa only [ff] using hf a b

private theorem cover_card_of_separation {A C W : Type*} [Fintype C] [DecidableEq C]
    [Fintype W] {k : ℕ} (l : A → Bool) (p : A → A → Bool)
    (c : W → A → C) (e : W → A → A → C)
    (hcover : ∃ covers : Fin k → (A → C) → (A → A → C) → Prop,
      ∀ c e, (∃ d f, Allowed l p c d e f) →
      ∃ a, ∃ σ : Equiv.Perm C, ∀ d f,
        Allowed l p c d e f ↔ covers a (σ ∘ d) (fun i j => σ (f i j)))
    (realizable : ∀ a, ∃ d f, Allowed l p (c a) d (e a) f)
    (separate : ∀ a b, (∀ d f, Allowed l p (c a) d (e a) f ↔
        Allowed l p (c b) d (e b) f) → a = b) :
    Fintype.card W ≤ k * (Fintype.card C).factorial := by
  classical
  obtain ⟨covers, hc⟩ := hcover
  choose label perm accepts using (fun a => hc (c a) (e a) (realizable a))
  let key (a : W) : Fin k × Equiv.Perm C := (label a, perm a)
  have injective : Function.Injective key := by
    intro a b h
    have el : label a = label b := congrArg Prod.fst h
    have ep : perm a = perm b := congrArg Prod.snd h
    apply separate a b
    intro d f
    rw [accepts a d f, accepts b d f, el, ep]
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective key injective

private theorem all_visible_floor {A C : Type*} [Fintype C] [DecidableEq C] {m k : ℕ}
    (l : A → Bool) (p : A → A → Bool) (u v : Fin m → A) (hu : Function.Injective u)
    (hleft : ∀ i, l (u i) = true) (hright : ∀ i, l (v i) = false)
    (visible : ∀ i, ∃ j, p (u i) (v j) = false ∨ p (v j) (u i) = false)
    (h0 h1 b0 b1 : C) (hh : h0 ≠ h1) (hb : b0 ≠ b1)
    (b0h0 : b0 ≠ h0) (b0h1 : b0 ≠ h1) (b1h0 : b1 ≠ h0) (b1h1 : b1 ≠ h1)
    (color : ∀ x y : C, ∃ z, z ≠ x ∧ z ≠ y)
    (hcover : ∃ covers : Fin k → (A → C) → (A → A → C) → Prop,
      ∀ c e, (∃ d f, Allowed l p c d e f) →
      ∃ a, ∃ σ : Equiv.Perm C, ∀ d f,
        Allowed l p c d e f ↔ covers a (σ ∘ d) (fun i j => σ (f i j))) :
    (Fintype.card C)^m ≤ k * (Fintype.card C).factorial := by
  classical
  have color' := color
  choose safe safe_spec using color'
  let c (a : Fin m → C) := Function.extend u a (fun _ => h0)
  let marker (x : C) := if x = b0 then b1 else b0
  have marker_self (x : C) : marker x ≠ x := by
    by_cases he : x = b0
    · simpa [marker, he] using Ne.symm hb
    · simpa [marker, he] using Ne.symm he
  have marker_allowed (x : C) {y : C} (hy : y = h0 ∨ y = h1) : marker x ≠ y := by
    unfold marker
    rcases hy with rfl | rfl <;> split <;> assumption
  let e (a : Fin m → C) (i j : A) : C :=
    if l i then
      if l j then safe (c a i) (c a j) else marker (c a i)
    else
      if l j then marker (c a j) else b0
  have assign (a : Fin m → C) (i : Fin m) : c a (u i) = a i := hu.extend_apply _ _ _
  have left_ok (a : Fin m → C) (d : A → C) (hd : ∀ i, d i = h0 ∨ d i = h1) :
      LeftOK l p (c a) d (e a) := by
    intro i j _
    by_cases I : l i = true
    · by_cases J : l j = true
      · simpa [e, Branch, I, J] using safe_spec (c a i) (c a j)
      · simpa [e, Branch, I, J] using And.intro (marker_self (c a i)) (marker_allowed (c a i) (hd j))
    · by_cases J : l j = true
      · simpa [e, Branch, I, J] using And.intro (marker_allowed (c a j) (hd i)) (marker_self (c a j))
      · have blocked (x : A) : b0 ≠ d x := (hd x).elim (fun h => h ▸ b0h0) (fun h => h ▸ b0h1)
        simpa [e, Branch, I, J] using And.intro (blocked i) (blocked j)
  have each (a : Fin m → C) : ∃ d f, Allowed l p (c a) d (e a) f :=
    ⟨fun _ => h0, complete_right color (left_ok a _ (fun _ => Or.inl rfl))⟩
  have distinct (a b : Fin m → C)
      (heq : ∀ d f, Allowed l p (c a) d (e a) f ↔ Allowed l p (c b) d (e b) f) : a = b := by
    ext i
    by_contra ne
    obtain ⟨j, hp⟩ := visible i
    let d (_ : A) := if b i = h0 then h1 else h0
    have hd (y : A) : d y = h0 ∨ d y = h1 := by dsimp [d]; split <;> simp
    have dz : b i ≠ d (v j) := by
      by_cases h : b i = h0 <;> simp [d, h, hh]
    have lhs : b i ≠ Branch l (c a) d (u i) := by simp [Branch, hleft, assign, Ne.symm ne]
    have rhs : b i ≠ Branch l (c a) d (v j) := by simpa [Branch, hright] using dz
    rcases hp with hp | hp
    · obtain ⟨f, hf, hvalue⟩ := complete_one_pair color (left_ok a d hd) hp (b i) lhs rhs
      have forbidden := ((heq d f).mp hf (u i) (v j)).1
      exact forbidden (by simp [hp, hvalue, hleft, assign])
    · obtain ⟨f, hf, hvalue⟩ := complete_one_pair color (left_ok a d hd) hp (b i) rhs lhs
      have forbidden := ((heq d f).mp hf (v j) (u i)).2
      exact forbidden (by simp [hp, hvalue, hleft, assign])
  simpa using cover_card_of_separation l p c e hcover each distinct

private def portColor {C : Type*} [DecidableEq C] (c0 b0 b1 b2 x : C) (forward : Bool) : C :=
  if x = c0 then b0 else if x = b0 then (if forward then b1 else b2)
    else if forward then x else b0

private def marks {C : Type*} [DecidableEq C] (c0 b0 b1 b2 x : C) : Finset C :=
  ({portColor c0 b0 b1 b2 x false, portColor c0 b0 b1 b2 x true} : Finset C).erase b0

private theorem marks_iff {C : Type*} [DecidableEq C] {c0 b0 b1 b2 x z : C}
    (hz : z ≠ b0) : z ∈ marks c0 b0 b1 b2 x ↔ ∃ b, portColor c0 b0 b1 b2 x b = z := by
  constructor
  · intro h
    have pair := (Finset.mem_erase.mp h).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at pair
    exact pair.elim (fun h => ⟨false,h.symm⟩) (fun h => ⟨true,h.symm⟩)
  · rintro ⟨b, he⟩
    apply Finset.mem_erase.mpr
    refine ⟨hz, ?_⟩
    rw [← he]
    cases b <;> simp

private theorem marks_injective {C : Type*} [DecidableEq C] {c0 b0 b1 b2 : C}
    (h10 : b0 ≠ c0) (h21 : b1 ≠ b0) (h31 : b2 ≠ b0) (h32 : b2 ≠ b1) :
    Function.Injective (marks c0 b0 b1 b2) := by
  have shape0 : marks c0 b0 b1 b2 c0 = ∅ := by simp [marks, portColor]
  have shape1 : marks c0 b0 b1 b2 b0 = {b2,b1} := by
    simp [marks, portColor, h10, h21.symm, h31.symm]
  have shapeOther {x : C} (ha : x ≠ c0) (hb : x ≠ b0) : marks c0 b0 b1 b2 x = {x} := by
    simp [marks, portColor, ha, hb, hb.symm]
  have size (x : C) : (marks c0 b0 b1 b2 x).card = if x = c0 then 0 else if x = b0 then 2 else 1 := by
    by_cases ha : x = c0
    · simp [ha, shape0]
    · by_cases hb : x = b0
      · simp [hb, shape1, h10, h32]
      · simp [ha, hb, shapeOther ha hb]
  intro a b eq
  have sizes := congrArg Finset.card eq
  rw [size, size] at sizes
  by_cases ha0 : a = c0
  · by_cases hb0 : b = c0
    · exact ha0.trans hb0.symm
    · by_cases hb1 : b = b0
      · simp [ha0, hb1, h10] at sizes
      · simp [ha0, hb0, hb1] at sizes
  · by_cases ha1 : a = b0
    · by_cases hb0 : b = c0
      · simp [ha1, hb0, h10] at sizes
      · by_cases hb1 : b = b0
        · exact ha1.trans hb1.symm
        · simp [ha1, hb0, hb1, h10] at sizes
    · have hb0 : b ≠ c0 := by intro e; simp [ha0, ha1, e] at sizes
      have hb1 : b ≠ b0 := by intro e; simp [ha0, ha1, e, h10] at sizes
      simpa [shapeOther ha0 ha1, shapeOther hb0 hb1] using eq

private theorem hidden_floor {A C : Type*} [Fintype C] [DecidableEq C] {m k : ℕ}
    (l : A → Bool) (p : A → A → Bool) (u : A) (v : Fin m → A) (hv : Function.Injective v)
    (hl : l u = true) (hr : ∀ j, l (v j) = false)
    (hidden : ∀ j, p u (v j) = true ∧ p (v j) u = true)
    (c0 b0 b1 b2 : C) (h10 : b0 ≠ c0) (h20 : b1 ≠ c0) (h30 : b2 ≠ c0)
    (h21 : b1 ≠ b0) (h31 : b2 ≠ b0) (h32 : b2 ≠ b1)
    (color : ∀ x y : C, ∃ z, z ≠ x ∧ z ≠ y)
    (hcover : ∃ covers : Fin k → (A → C) → (A → A → C) → Prop,
      ∀ c e, (∃ d f, Allowed l p c d e f) →
      ∃ a, ∃ σ : Equiv.Perm C, ∀ d f,
        Allowed l p c d e f ↔ covers a (σ ∘ d) (fun i j => σ (f i j))) :
    (Fintype.card C)^m ≤ k * (Fintype.card C).factorial := by
  classical
  let code := portColor c0 b0 b1 b2
  have code_safe (x : C) (b : Bool) : code x b ≠ c0 := by
    by_cases hx : x = c0 <;> by_cases hy : x = b0 <;> cases b <;>
      simp_all [code, portColor]
  have apart (j : Fin m) : u ≠ v j := by
    intro bad
    have colors := congrArg l bad
    rw [hl, hr] at colors
    contradiction
  let pair (w : Fin m × Bool) : A × A :=
    if w.2 then (u,v w.1) else (v w.1,u)
  have pair_injective : Function.Injective pair := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    cases a <;> cases b <;> simp [pair] at h ⊢
    · exact hv h
    · exact (apart j h.2).elim
    · exact (apart j h.1).elim
    · exact hv h
  let c (_ : Fin m → C) (_ : A) := c0
  let e (a : Fin m → C) (x y : A) : C :=
    Function.extend pair (fun w => code (a w.1) w.2) (fun _ => b0) (x,y)
  have pair_value (a : Fin m → C) (w : Fin m × Bool) :
      e a (pair w).1 (pair w).2 = code (a w.1) w.2 := by
    simp only [e, pair_injective.extend_apply]
  have left_ok (a : Fin m → C) (d : A → C)
      (safe_base : ∀ x, b0 ≠ d x) (safe_ports : ∀ j b, code (a j) b ≠ d (v j)) :
      LeftOK l p (c a) d (e a) := by
    intro x y _
    by_cases used : ∃ w, pair w = (x,y)
    · obtain ⟨⟨j,b⟩, h⟩ := used
      have ex : (pair (j,b)).1 = x := congrArg Prod.fst h
      have ey : (pair (j,b)).2 = y := congrArg Prod.snd h
      rw [← ex, ← ey, pair_value]
      cases b
      · simpa [pair, Branch, hl, hr, c] using And.intro (safe_ports j false) (code_safe (a j) false)
      · simpa [pair, Branch, hl, hr, c] using And.intro (code_safe (a j) true) (safe_ports j true)
    · have val : e a x y = b0 := by
        dsimp [e]
        exact Function.extend_apply' _ _ _ used
      have avoid (x : A) : b0 ≠ Branch l (c a) d x := by
        unfold Branch
        split
        · exact h10
        · exact safe_base x
      exact ⟨val ▸ avoid x, val ▸ avoid y⟩
  have each (a : Fin m → C) : ∃ d f, Allowed l p (c a) d (e a) f :=
    ⟨fun _ => c0, complete_right color (left_ok a _ (fun _ => h10) (fun j b => code_safe (a j) b))⟩
  let test (i : Fin m) (z : C) : A → C := Function.update (fun _ => c0) (v i) z
  have test_value (i : Fin m) (z : C) : test i z (v i) = z := by simp [test]
  have test_other (i j : Fin m) (z : C) (hne : j ≠ i) : test i z (v j) = c0 := by
    simp [test, hv.ne hne]
  have projection (a : Fin m → C) (i : Fin m) (z : C) (hz : z ≠ b0) :
      (∃ f, Allowed l p (c a) (test i z) (e a) f) ↔ ¬ ∃ b, code (a i) b = z := by
    constructor
    · rintro ⟨f,hf⟩ ⟨b,he⟩
      cases b
      · have edge := (hf (v i) u).1
        have ev : e a (v i) u = code (a i) false := by simpa [pair] using pair_value a (i,false)
        exact edge (by simp [ev, (hidden i).2, hr, he, test_value])
      · have edge := (hf u (v i)).2
        have ev : e a u (v i) = code (a i) true := by simpa [pair] using pair_value a (i,true)
        exact edge (by simp [ev, (hidden i).1, hr, he, test_value])
    · intro noPort
      apply complete_right color
      apply left_ok a (test i z)
      · intro x
        by_cases same : x = v i
        · simp [same, test_value, Ne.symm hz]
        · simp [test, same, h10]
      · intro j b
        by_cases same : j = i
        · subst j
          rw [test_value]
          exact fun he => noPort ⟨b,he⟩
        · rw [test_other i j z same]
          exact code_safe (a j) b
  have distinct (a b : Fin m → C)
      (heq : ∀ d f, Allowed l p (c a) d (e a) f ↔ Allowed l p (c b) d (e b) f) : a = b := by
    ext i
    apply marks_injective h10 h21 h31 h32
    ext z
    by_cases hz : z = b0
    · simp [hz, marks]
    · rw [marks_iff hz, marks_iff hz]
      have equivalence : (∃ f, Allowed l p (c a) (test i z) (e a) f) ↔
          (∃ f, Allowed l p (c b) (test i z) (e b) f) := exists_congr (heq (test i z))
      have anti := (projection a i z hz).symm.trans (equivalence.trans (projection b i z hz))
      change (¬ ∃ o, code (a i) o = z) ↔ (¬ ∃ o, code (b i) o = z) at anti
      change (∃ o, code (a i) o = z) ↔ (∃ o, code (b i) o = z)
      exact not_not.symm.trans ((not_congr anti).trans not_not)
  simpa using cover_card_of_separation l p c e hcover each distinct

/-- For every color alphabet of size at least three, arbitrary pair masks admit at least q^m
right residuals before permuting colors, when each side has m sampled branch vertices. -/
theorem all_alphabet_floor {A : Type*} {q m k : ℕ} (hq : 3 ≤ q)
    (l : A → Bool) (p : A → A → Bool) (u v : Fin m → A)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hleft : ∀ i, l (u i) = true) (hright : ∀ i, l (v i) = false)
    (hcover : ∃ covers : Fin k → (A → Fin q) → (A → A → Fin q) → Prop,
      ∀ c e, (∃ d f, Allowed l p c d e f) →
      ∃ a, ∃ σ : Equiv.Perm (Fin q), ∀ d f,
        Allowed l p c d e f ↔ covers a (σ ∘ d) (fun i j => σ (f i j))) :
    q^m ≤ k * q.factorial := by
  classical
  by_cases h4 : 4 ≤ q
  · let c0 : Fin q := ⟨0, by omega⟩
    let b0 : Fin q := ⟨1, by omega⟩
    let b1 : Fin q := ⟨2, by omega⟩
    let b2 : Fin q := ⟨3, by omega⟩
    have h10 : b0 ≠ c0 := by intro e; have h := congrArg Fin.val e; dsimp [b0,c0] at h; omega
    have h20 : b1 ≠ c0 := by intro e; have h := congrArg Fin.val e; dsimp [b1,c0] at h; omega
    have h30 : b2 ≠ c0 := by intro e; have h := congrArg Fin.val e; dsimp [b2,c0] at h; omega
    have h21 : b1 ≠ b0 := by intro e; have h := congrArg Fin.val e; dsimp [b1,b0] at h; omega
    have h31 : b2 ≠ b0 := by intro e; have h := congrArg Fin.val e; dsimp [b2,b0] at h; omega
    have h32 : b2 ≠ b1 := by intro e; have h := congrArg Fin.val e; dsimp [b2,b1] at h; omega
    have color (x y : Fin q) : ∃ z, z ≠ x ∧ z ≠ y := by
      by_cases h0x : c0 = x
      · by_cases h1y : b0 = y
        · exact ⟨b1, h0x ▸ h20, h1y ▸ h21⟩
        · exact ⟨b0, h0x ▸ h10, h1y⟩
      · by_cases h0y : c0 = y
        · by_cases h1x : b0 = x
          · exact ⟨b1, h1x ▸ h21, h0y ▸ h20⟩
          · exact ⟨b0, h1x, h0y ▸ h10⟩
        · exact ⟨c0, h0x, h0y⟩
    by_cases visible : ∀ i, ∃ j, p (u i) (v j) = false ∨ p (v j) (u i) = false
    · simpa using all_visible_floor l p u v hu hleft hright visible
        c0 b0 b1 b2 h10.symm h32.symm h20 h21 h30 h31 color hcover
    · push Not at visible
      obtain ⟨j, hidden⟩ := visible
      have hides (i : Fin m) : p (u j) (v i) = true ∧ p (v i) (u j) = true := by
        simpa using hidden i
      simpa using hidden_floor l p (u j) v hv (hleft j) hright hides
        c0 b0 b1 b2 h10 h20 h30 h21 h31 h32 color hcover
  · exact up_to_five_floor hq (by omega) l p u v hu hv hleft hright hcover

/-- The exact width floor in the additive-mask model for any alphabet size q ≥ 3. -/
theorem additive_all_alphabet_floor {N : Type*} {q m k : ℕ} (hq : 3 ≤ q) (r : N) (h : N → ℕ)
    (l : N → Fin (3*m) → Bool) (p : N → Fin (3*m) → Fin (3*m) → Bool) :
    let w := fun t => (Finset.univ.filter fun i => l t i = true).card
    0 < m → w r = 3*m →
    (∀ t, 1 < w t → ∃ a b, w t = w a + w b ∧ h a < h t ∧ h b < h t) →
    (∀ t, ∃ covers : Fin k → (Fin (3*m) → Fin q) → (Fin (3*m) → Fin (3*m) → Fin q) → Prop,
      ∀ c e, (∃ d f, Allowed (l t) (p t) c d e f) →
      ∃ a, ∃ σ : Equiv.Perm (Fin q), ∀ d f,
        Allowed (l t) (p t) c d e f ↔ covers a (σ ∘ d) (fun i j => σ (f i j))) →
    q^m ≤ k * q.factorial := by
  dsimp only
  intro hm hr hsplit hcover
  obtain ⟨t, hl, hh⟩ := balanced_weights
    (fun t => (Finset.univ.filter fun i => l t i = true).card) h r m hm hr hsplit
  obtain ⟨u, v, hu, hv, hlu, hlv⟩ := balanced_samples m (l t) hl hh
  exact all_alphabet_floor hq (l t) (p t) u v hu hv hlu hlv (hcover t)

end OrderedPairTernaryFloor
