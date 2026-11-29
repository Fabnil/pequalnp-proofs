import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.FirstPair46868

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 6 → Bool
abbrev F := X → Bool

def Cst (f : F) : Prop := ∃ b, f = fun _ => b

def Av (s : Set F) (f : F) : Prop := Cst f ∨ ∃ u ∈ s, f = u ∨ f = fun x => !u x

def comb (t : Bool) (a b : F) : F := fun x => if t then a x && b x else a x || b x

def rs (i : Fin 6) (c : Bool) (f : F) : F := fun x => f (Function.update x i c)

def Ind (i : Fin 6) (f : F) : Prop := ∀ x b, f (Function.update x i b) = f x

def Smp (i : Fin 6) (c : Bool) (f : F) : Prop := Ind i f ∨ Cst (rs i c f)

def LI (i : Fin 6) (f : F) : Prop := Ind i f ∨ ∃ e, f = fun x => xor (x i) e

def Prog : Set F → F → ℕ → Prop
  | s, f, 0 => Av s f
  | s, f, k + 1 => ∃ (t : Bool) (a b : F), Av s a ∧ Av s b ∧ Prog (insert (comb t a b) s) f k

theorem av_mem {s : Set F} {f} (h : f ∈ s) : Av s f := Or.inr ⟨f, h, Or.inl rfl⟩

theorem av_ins {s : Set F} {f} (g) (h : Av s f) : Av (insert g s) f := by
  rcases h with h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, Set.mem_insert_of_mem _ hu, h⟩

theorem av_not {s : Set F} {f} (h : Av s f) : Av s (fun x => !f x) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨!b, rfl⟩
  · exact Or.inr ⟨_, hu, Or.inr rfl⟩
  · exact Or.inr ⟨u, hu, Or.inl (by funext x; simp)⟩

theorem av_rs {s t : Set F} {i c} (hs : ∀ u ∈ s, Av t (rs i c u)) {f} (h : Av s f) :
    Av t (rs i c f) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · exact hs _ hu
  · exact av_not (hs _ hu)

theorem av_cheap {s : Set F} (t) {a b : F} (ha : Av s a) (hb : Av s b) (h : Cst a ∨ Cst b) :
    Av s (comb t a b) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e (fun _ => e) b = b by funext x; cases e <;> simp [comb]]
      exact hb
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e a (fun _ => e) = a by funext x; cases e <;> simp [comb]]
      exact ha
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩

theorem smp_av {s : Set F} {i c} (hs : ∀ u ∈ s, Smp i c u) {f} (h : Av s f) : Smp i c f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨b, h⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!b, by funext x; exact congrArg not (congrFun h x)⟩

theorem li_av {s : Set F} {i} (hs : ∀ u ∈ s, LI i u) {f} (h : Av s f) : LI i f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨e, rfl⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!e, by funext x; cases e <;> simp⟩

theorem restrict {i : Fin 6} {c : Bool} {s : Set F} {f k} (p : Prog s f k) :
    ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) →
    ∃ j ≤ k, Prog t (rs i c f) j ∧ (j = k → (∀ u ∈ s, Smp i c u) → Smp i c f) := by
  induction k generalizing s f with
  | zero => exact fun t hs => ⟨0, le_rfl, av_rs hs p, fun _ h' => smp_av h' p⟩
  | succ k ih =>
    rcases p with ⟨tag, a, b, ha, hb, tail⟩
    intro t hs
    have pa := av_rs hs ha
    have pb := av_rs hs hb
    by_cases hc : Cst (rs i c a) ∨ Cst (rs i c b)
    · obtain ⟨j, hj, q, _⟩ := ih tail t (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_cheap tag pa pb hc
        · exact hs _ hu)
      exact ⟨j, by omega, q, fun he => by omega⟩
    · obtain ⟨j, hj, q, act⟩ := ih tail (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (hs _ hu))
      refine ⟨j + 1, by omega, ⟨tag, rs i c a, rs i c b, pa, pb, q⟩, fun he ss => act (by omega) ?_⟩
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · have sa := (smp_av ss ha).resolve_right (fun h => hc (.inl h))
        have sb := (smp_av ss hb).resolve_right (fun h => hc (.inr h))
        exact Or.inl fun x e => by simp only [comb, sa x e, sb x e]
      · exact ss _ hu

theorem strict {i : Fin 6} {c : Bool} {s : Set F} {f k} (p : Prog s f k) (t : Set F)
    (hs : ∀ u ∈ s, Av t (rs i c u)) (hi : ∀ u ∈ s, Smp i c u) (hf : ¬ Smp i c f) :
    ∃ j, j + 1 ≤ k ∧ Prog t (rs i c f) j := by
  obtain ⟨j, hj, q, h⟩ := restrict p t hs
  exact ⟨j, lt_of_le_of_ne hj (fun he => hf (h he hi)), q⟩

theorem li_smp {i c f} (h : LI i f) : Smp i c f := by
  rcases h with h | ⟨e, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨xor c e, by funext x; simp [rs]⟩

theorem kill {i : Fin 6} {t : Bool} {a b : F} (h : (∃ e, a = fun x => xor (x i) e) ∨
    ∃ e, b = fun x => xor (x i) e) : ∃ c, Cst (rs i c (comb t a b)) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]

theorem double {i : Fin 6} {s : Set F} {f k} (p : Prog s f k) (hs : ∀ u ∈ s, LI i u)
    (hf : ∀ c, ¬ Smp i c f) :
    ∃ c, ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) → ∃ j, j + 2 ≤ k ∧ Prog t (rs i c f) j := by
  induction k generalizing s f with
  | zero => exact absurd (li_smp (li_av hs p)) (hf true)
  | succ k ih =>
    rcases p with ⟨tag, a, b, ha, hb, tail⟩
    by_cases hl : (∃ e, a = fun x => xor (x i) e) ∨ ∃ e, b = fun x => xor (x i) e
    · obtain ⟨c, hc⟩ := kill (t := tag) hl
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨j, hj, q⟩ := strict tail t (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inl hc
        · exact ht _ hu) (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inr hc
        · exact li_smp (hs _ hu)) (hf c)
      exact ⟨j, by omega, q⟩
    · have ia := (li_av hs ha).resolve_right (fun h => hl (.inl h))
      have ib := (li_av hs hb).resolve_right (fun h => hl (.inr h))
      obtain ⟨c, hc⟩ := ih tail (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inl fun x e => by simp only [comb, ia x e, ib x e]
        · exact hs _ hu) hf
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨j, hj, q⟩ := hc (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (ht _ hu))
      exact ⟨j + 1, by omega, ⟨tag, rs i c a, rs i c b, av_rs ht ha, av_rs ht hb, q⟩⟩

def stock : Set F := Set.range fun (i : Fin 6) (x : X) => x i

theorem stock_li (i) : ∀ u ∈ stock, LI i u := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inr ⟨false, by simp⟩
  · exact Or.inl fun x b => by simp [Function.update_of_ne h]

theorem stock_rs (i c) : ∀ u ∈ stock, Av stock (rs i c u) := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inl ⟨c, by funext x; simp [rs]⟩
  · exact Or.inr ⟨_, ⟨j, rfl⟩, Or.inl (by funext x; simp [rs, Function.update_of_ne h])⟩

def pt (n : ℕ) : X := fun i => n.testBit i

theorem good_at {i c f} (a b d : ℕ)
    (h : (f (Function.update (pt a) i true) != f (pt a)) &&
        (rs i c f (pt b) != rs i c f (pt d)) = true) : ¬ Smp i c f := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨ha, hb⟩ := h
  rintro (hi | ⟨v, e⟩)
  · exact ha (hi _ _)
  · rw [e] at hb
    simp at hb

def Low (n : ℕ) (f : F) : Prop := ∀ k, Prog stock f k → n ≤ k

theorem zero (f : F) : Low 0 f := fun _ _ => Nat.zero_le _

theorem one {n f} (i c) (h : ¬ Smp i c f) (t : Low n (rs i c f)) : Low (n + 1) f := by
  intro k p
  obtain ⟨j, hj, q⟩ := strict p stock (stock_rs i c) (fun u hu => li_smp (stock_li i u hu))
    h
  have := t j q
  omega

theorem two {n f} (i) (h0 : ¬ Smp i false f) (h1 : ¬ Smp i true f)
    (t0 : Low n (rs i false f)) (t1 : Low n (rs i true f)) : Low (n + 2) f := by
  intro k p
  obtain ⟨c, hc⟩ := double p (stock_li i) (by
    intro c
    cases c
    · exact h0
    · exact h1)
  obtain ⟨j, hj, q⟩ := hc stock (stock_rs i c)
  cases c
  · have := t0 j q
    omega
  · have := t1 j q
    omega

-- If no step can be saved by pinning an input, agreement of the initial
-- wires, apart from wires made constant by that pin, propagates to the output.
theorem av_agrees_or_pinned {s : Set F} {i : Fin 6} {c : Bool} {x y : X} {f : F}
    (hs : ∀ u ∈ s, u x = u y ∨ Cst (rs i c u)) (hf : Av s f) :
    f x = f y ∨ Cst (rs i c f) := by
  rcases hf with ⟨b, rfl⟩ | ⟨u, hu, h | h⟩
  · exact Or.inl rfl
  · rw [h]
    exact hs u hu
  · rw [h]
    rcases hs u hu with h' | ⟨b, h'⟩
    · exact Or.inl (congrArg not h')
    · exact Or.inr ⟨!b, by funext v; exact congrArg not (congrFun h' v)⟩

theorem restrict_agreement {i : Fin 6} {c : Bool} {s : Set F} {f : F} {k : Nat}
    (p : Prog s f k) (x y : X) :
    ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) →
      ∃ j ≤ k, Prog t (rs i c f) j ∧
        (j = k → (∀ u ∈ s, u x = u y ∨ Cst (rs i c u)) → f x = f y ∨ Cst (rs i c f)) := by
  induction k generalizing s f with
  | zero =>
    intro t hs
    exact ⟨0, le_rfl, av_rs hs p, fun _ hag => av_agrees_or_pinned hag p⟩
  | succ k ih =>
    rcases p with ⟨tag, a, b, ha, hb, tail⟩
    intro t hs
    have pa := av_rs hs ha
    have pb := av_rs hs hb
    by_cases hc : Cst (rs i c a) ∨ Cst (rs i c b)
    · obtain ⟨j, hj, q, _⟩ := restrict tail t (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact av_cheap tag pa pb hc
        · exact hs u hu)
      exact ⟨j, by omega, q, fun h => by omega⟩
    · obtain ⟨j, hj, q, Hag⟩ := ih tail
        (insert (comb tag (rs i c a) (rs i c b)) t) (by
          intro u hu
          rcases Set.mem_insert_iff.mp hu with rfl | hu
          · exact av_mem (Set.mem_insert _ _)
          · exact av_ins _ (hs u hu))
      refine ⟨j + 1, by omega, ⟨tag, rs i c a, rs i c b, pa, pb, q⟩, ?_⟩
      intro hjk h
      apply Hag (by omega)
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · have ea := (av_agrees_or_pinned h ha).resolve_right (fun h' => hc (.inl h'))
        have eb := (av_agrees_or_pinned h hb).resolve_right (fun h' => hc (.inr h'))
        exact Or.inl (by simp only [comb, ea, eb])
      · exact h _ hu

theorem rest_agrees {n k : Nat} {f g : F} {i : Fin 6} {c : Bool} {x y : X}
    (tail : Prog (insert g stock) f k) (bound : Low n (rs i c f)) (hk : k ≤ n)
    (hpin : Av stock (rs i c g)) (hnonc : ¬ Cst (rs i c f))
    (hxy : ∀ r, r ≠ i → x r = y r) (hg : g x = g y) : f x = f y := by
  obtain ⟨j, hj, p, ag⟩ := restrict_agreement tail x y stock (by
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact hpin
    · exact stock_rs i c u hu)
  have hl := bound j p
  refine (ag (by omega) ?_).resolve_right hnonc
  intro u hu
  rcases Set.mem_insert_iff.mp hu with rfl | hu
  · exact Or.inl hg
  · obtain ⟨r, rfl⟩ := hu
    by_cases hr : r = i
    · subst r
      exact Or.inr ⟨c, by funext v; simp [rs]⟩
    · exact Or.inl (hxy r hr)

def EssentialAfter (f : F) (i j : Fin 6) : Prop :=
  ∀ d : Bool, ∃ x y : X, x j = d ∧ y j = d ∧
    (∀ r, r ≠ i → x r = y r) ∧ f x ≠ f y

def Literal (i : Fin 6) (phase : Bool) : F := fun x => xor (x i) phase

theorem literal_av (i : Fin 6) (phase : Bool) : Av stock (Literal i phase) := by
  cases phase
  · exact Or.inr ⟨fun x => x i, ⟨i, rfl⟩, Or.inl (by funext x; simp [Literal])⟩
  · exact Or.inr ⟨fun x => x i, ⟨i, rfl⟩, Or.inr (by funext x; simp [Literal])⟩

theorem av_stock_shape {f : F} (h : Av stock f) : Cst f ∨ ∃ i e, f = Literal i e := by
  rcases h with hc | ⟨u, ⟨i, rfl⟩, rfl | rfl⟩
  · exact Or.inl hc
  · exact Or.inr ⟨i, false, by funext x; simp [Literal]⟩
  · exact Or.inr ⟨i, true, by funext x; simp [Literal]⟩

theorem unary_av (i : Fin 6) (g : Bool → Bool) : Av stock (fun x => g (x i)) := by
  cases hf : g false <;> cases ht : g true
  · exact Or.inl ⟨false, by funext x; cases h : x i <;> simp [hf, ht]⟩
  · have h : (fun x : X => g (x i)) = Literal i false := by
      funext x
      cases hx : x i <;> simp [Literal, hx, hf, ht]
    rw [h]
    exact literal_av i false
  · have h : (fun x : X => g (x i)) = Literal i true := by
      funext x
      cases hx : x i <;> simp [Literal, hx, hf, ht]
    rw [h]
    exact literal_av i true
  · exact Or.inl ⟨true, by funext x; cases h : x i <;> simp [hf, ht]⟩

theorem comb_swap (tag : Bool) (a b : F) : comb tag a b = comb tag b a := by
  funext x
  cases tag <;> simp [comb, Bool.and_comm, Bool.or_comm]

theorem prog_covered {s : Set F} {k : Nat} {f : F} (p : Prog s f k) :
    ∀ t : Set F, (∀ u ∈ s, Av t u) → Prog t f k := by
  have forward {r t : Set F} (h : ∀ u ∈ r, Av t u) {v} (hv : Av r v) : Av t v := by
    rcases hv with hc | ⟨u, hu, rfl | rfl⟩
    · exact Or.inl hc
    · exact h _ hu
    · exact av_not (h _ hu)
  induction k generalizing s f with
  | zero => exact fun t h => forward h p
  | succ k ih =>
    intro t h
    rcases p with ⟨tag, a, b, ha, hb, tail⟩
    refine ⟨tag, a, b, forward h ha, forward h hb, ih tail _ ?_⟩
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact av_mem (Set.mem_insert _ _)
    · exact av_ins _ (h _ hu)

theorem first_literal_excluded {f : F} {n k : Nat} {i j : Fin 6} {tag ai aj : Bool}
    (hf : EssentialAfter f i j) (high : ∃ c, Low n (rs i c f) ∧ ¬ Cst (rs i c f))
    (hk : k ≤ n) :
    ¬ Prog (insert (comb tag (Literal i ai) (Literal j aj)) stock) f k := by
  intro tail
  obtain ⟨c, hbound, hnc⟩ := high
  obtain ⟨x, y, hx, hy, hxy, hne⟩ := hf (xor (!tag) aj)
  have hpin : Av stock (rs i c (comb tag (Literal i ai) (Literal j aj))) := by
    have hl : Cst (rs i c (Literal i ai)) := ⟨xor c ai, by funext v; simp [Literal, rs]⟩
    exact av_cheap tag (av_rs (stock_rs i c) (literal_av i ai))
      (av_rs (stock_rs i c) (literal_av j aj)) (Or.inl hl)
  have hg : comb tag (Literal i ai) (Literal j aj) x =
      comb tag (Literal i ai) (Literal j aj) y := by
    cases tag <;> cases aj <;> simp [comb, Literal, hx, hy]
  exact hne (rest_agrees tail hbound hk hpin hnc hxy hg)

theorem lower_first_pair {f : F} {n : Nat} (hbase : Low (n + 1) f)
    (hcover : ∀ i j : Fin 6, i ≠ j →
      (EssentialAfter f i j ∧ ∃ c, Low n (rs i c f) ∧ ¬ Cst (rs i c f)) ∨
      (EssentialAfter f j i ∧ ∃ c, Low n (rs j c f) ∧ ¬ Cst (rs j c f))) : Low (n + 2) f := by
  intro k p
  by_contra h
  have hl := hbase k p
  have hk : k = n + 1 := by omega
  subst k
  rcases p with ⟨tag, a, b, ha, hb, tail⟩
  have expensive : ¬ Av stock (comb tag a b) := by
    intro hc
    have shorter : Prog stock f n := prog_covered tail stock (by
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact hc
      · exact av_mem hu)
    have := hbase n shorter
    omega
  rcases av_stock_shape ha with hc | ⟨i, ai, rfl⟩
  · exact expensive (av_cheap tag ha hb (.inl hc))
  rcases av_stock_shape hb with hc | ⟨j, aj, rfl⟩
  · exact expensive (av_cheap tag ha hb (.inr hc))
  by_cases hij : i = j
  · subst j
    exact expensive (unary_av i (fun z => if tag then xor z ai && xor z aj else xor z ai || xor z aj))
  rcases hcover i j hij with ⟨hij', high⟩ | ⟨hji', high⟩
  · exact first_literal_excluded hij' high le_rfl tail
  · rw [comb_swap] at tail
    exact first_literal_excluded hji' high le_rfl tail

def renameInput (e : Fin 6 ≃ Fin 6) (f : F) : F := fun x => f (x ∘ e)

theorem av_renamed (e : Fin 6 ≃ Fin 6) {s : Set F} {f : F} (h : Av s f) :
    Av (renameInput e '' s) (renameInput e f) := by
  rcases h with ⟨v, rfl⟩ | ⟨u, hu, eq | eq⟩
  · exact Or.inl ⟨v, rfl⟩
  · rw [eq]
    exact av_mem ⟨u, hu, rfl⟩
  · rw [eq]
    exact av_not (av_mem ⟨u, hu, rfl⟩ : Av (renameInput e '' s) (renameInput e u))

theorem prog_renamed (e : Fin 6 ≃ Fin 6) {s : Set F} {f : F} {k : Nat}
    (p : Prog s f k) : Prog (renameInput e '' s) (renameInput e f) k := by
  induction k generalizing s f with
  | zero => exact av_renamed e p
  | succ k ih =>
    rcases p with ⟨tag,a,b,ha,hb,tail⟩
    have q := ih tail
    rw [Set.image_insert_eq] at q
    exact ⟨tag,renameInput e a,renameInput e b,av_renamed e ha,av_renamed e hb,q⟩

theorem rename_stock (e : Fin 6 ≃ Fin 6) : renameInput e '' stock = stock := by
  ext f
  constructor
  · rintro ⟨u, ⟨i,rfl⟩, rfl⟩
    exact ⟨e i, rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨fun x => x (e.symm i), ⟨e.symm i,rfl⟩, ?_⟩
    funext x
    simp [renameInput]

theorem rename_inverse (e : Fin 6 ≃ Fin 6) (f : F) :
    renameInput e.symm (renameInput e f) = f := by
  funext x
  have h : (x ∘ e.symm) ∘ e = x := by
    funext i
    simp
  exact congrArg f h

theorem lower_renamed (e : Fin 6 ≃ Fin 6) {f : F} {n : Nat} (hl : Low n f) :
    Low n (renameInput e f) := by
  intro k p
  have q := prog_renamed e.symm p
  rw [rename_stock, rename_inverse] at q
  exact hl _ q

theorem positive_lower_nonconstant {f : F} {n : Nat} (h : Low (n+1) f) : ¬ Cst f := by
  intro hc
  have p : Prog stock f 0 := Or.inl hc
  have hp := h _ p
  omega

theorem essential_after_at {f : F} {i j : Fin 6} (hij : i ≠ j) (a b : Nat)
    (ha : (pt a j = false ∧ f (pt a) ≠ f (Function.update (pt a) i (!(pt a i)))) ∧
      (pt b j = true ∧ f (pt b) ≠ f (Function.update (pt b) i (!(pt b i))))) :
    EssentialAfter f i j := by
  have general (d : Bool) (w : Nat) (hw : pt w j = d)
      (hneq : f (pt w) ≠ f (Function.update (pt w) i (!(pt w i)))) :
      ∃ x y : X, x j = d ∧ y j = d ∧ (∀ r, r ≠ i → x r = y r) ∧ f x ≠ f y := by
    refine ⟨pt w, Function.update (pt w) i (!(pt w i)), hw, ?_, ?_, hneq⟩
    · rw [Function.update_of_ne hij.symm, hw]
    · intro r hr
      rw [Function.update_of_ne hr]
  intro d
  cases d
  · exact general false a ha.1.1 ha.1.2
  · exact general true b ha.2.1 ha.2.2


def target : F := fun x => Nat.testBit (4277071594 * 2 ^ 32 + 4008372904) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem lower11_of_cofactors (h0 : Low 9 (rs 0 false target))
    (h2 : Low 9 (rs 2 false target)) : Low 11 target := by
  have same3 : renameInput (Equiv.swap (2 : Fin 6) (3 : Fin 6)) (rs 2 false target) = rs 3 false target := by
    apply funext
    decide +kernel
  have h3 : Low 9 (rs 3 false target) := same3 ▸ lower_renamed (Equiv.swap (2 : Fin 6) (3 : Fin 6)) h2
  have same4 : renameInput (Equiv.swap (2 : Fin 6) (4 : Fin 6)) (rs 2 false target) = rs 4 false target := by
    apply funext
    decide +kernel
  have h4 : Low 9 (rs 4 false target) := same4 ▸ lower_renamed (Equiv.swap (2 : Fin 6) (4 : Fin 6)) h2
  have same5 : renameInput (Equiv.swap (2 : Fin 6) (5 : Fin 6)) (rs 2 false target) = rs 5 false target := by
    apply funext
    decide +kernel
  have h5 : Low 9 (rs 5 false target) := same5 ▸ lower_renamed (Equiv.swap (2 : Fin 6) (5 : Fin 6)) h2
  apply lower_first_pair (n := 9)
  · exact one 0 false (good_at 2 60 0 (by decide +kernel)) h0
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact Or.inl ⟨essential_after_at (by decide) 4 2 (by decide +kernel),
      ⟨false, h0, positive_lower_nonconstant h0⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 2 4 (by decide +kernel),
      ⟨false, h0, positive_lower_nonconstant h0⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 2 8 (by decide +kernel),
      ⟨false, h0, positive_lower_nonconstant h0⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 2 16 (by decide +kernel),
      ⟨false, h0, positive_lower_nonconstant h0⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 2 32 (by decide +kernel),
      ⟨false, h0, positive_lower_nonconstant h0⟩⟩
  · exact Or.inr ⟨essential_after_at (by decide) 4 2 (by decide +kernel),
      ⟨false, h0, positive_lower_nonconstant h0⟩⟩
  · exact (hij rfl).elim
  · exact Or.inr ⟨essential_after_at (by decide) 1 10 (by decide +kernel),
      ⟨false, h2, positive_lower_nonconstant h2⟩⟩
  · exact Or.inr ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h3, positive_lower_nonconstant h3⟩⟩
  · exact Or.inr ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h4, positive_lower_nonconstant h4⟩⟩
  · exact Or.inr ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h5, positive_lower_nonconstant h5⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 10 1 (by decide +kernel),
      ⟨false, h2, positive_lower_nonconstant h2⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 10 (by decide +kernel),
      ⟨false, h2, positive_lower_nonconstant h2⟩⟩
  · exact (hij rfl).elim
  · exact Or.inl ⟨essential_after_at (by decide) 1 10 (by decide +kernel),
      ⟨false, h2, positive_lower_nonconstant h2⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 18 (by decide +kernel),
      ⟨false, h2, positive_lower_nonconstant h2⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 34 (by decide +kernel),
      ⟨false, h2, positive_lower_nonconstant h2⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 6 1 (by decide +kernel),
      ⟨false, h3, positive_lower_nonconstant h3⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h3, positive_lower_nonconstant h3⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h3, positive_lower_nonconstant h3⟩⟩
  · exact (hij rfl).elim
  · exact Or.inl ⟨essential_after_at (by decide) 1 18 (by decide +kernel),
      ⟨false, h3, positive_lower_nonconstant h3⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 34 (by decide +kernel),
      ⟨false, h3, positive_lower_nonconstant h3⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 6 1 (by decide +kernel),
      ⟨false, h4, positive_lower_nonconstant h4⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h4, positive_lower_nonconstant h4⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h4, positive_lower_nonconstant h4⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 10 (by decide +kernel),
      ⟨false, h4, positive_lower_nonconstant h4⟩⟩
  · exact (hij rfl).elim
  · exact Or.inl ⟨essential_after_at (by decide) 1 34 (by decide +kernel),
      ⟨false, h4, positive_lower_nonconstant h4⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 6 1 (by decide +kernel),
      ⟨false, h5, positive_lower_nonconstant h5⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h5, positive_lower_nonconstant h5⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 6 (by decide +kernel),
      ⟨false, h5, positive_lower_nonconstant h5⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 10 (by decide +kernel),
      ⟨false, h5, positive_lower_nonconstant h5⟩⟩
  · exact Or.inl ⟨essential_after_at (by decide) 1 18 (by decide +kernel),
      ⟨false, h5, positive_lower_nonconstant h5⟩⟩
  · exact (hij rfl).elim

def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

theorem witness_mono : Monotone2 witness := by simp [Monotone2, witness]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : X, witness.eval (List.ofFn x) = target x := by decide +kernel

theorem upper13 : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ 13 ∧
    ∀ x : X, C.eval (List.ofFn x) = target x :=
  ⟨witness, witness_mono, by decide, witness_eval⟩

end PEqualNP.Outside.FirstPair46868

#print axioms PEqualNP.Outside.FirstPair46868.lower11_of_cofactors
#print axioms PEqualNP.Outside.FirstPair46868.upper13

namespace Certificate46868

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 32

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

def norm (w : W) : W := if w.getLsbD 31 then ~~~w else w

theorem norm_not (w : W) : norm (~~~w) = norm w := by
  unfold norm
  simp only [BitVec.getLsbD_not, show decide (31 < 32) = true by decide, Bool.true_and]
  cases w.getLsbD 31 <;> simp [BitVec.not_not]

theorem norm_fixed (w : W) : norm (norm w) = norm w := by
  have h : norm w = w ∨ norm w = ~~~w := by unfold norm; split <;> simp_all
  rcases h with h | h
  · rw [h]; exact h
  · rw [h, norm_not, h]

def ops (a b : W) : List W :=
  [norm (a &&& b), norm (a ||| b), norm (a &&& ~~~b), norm (b &&& ~~~a)].filter (· != 0)

abbrev gate (a b : W) : Finset W := (ops a b).toFinset

theorem gate_comm (a b : W) : gate a b = gate b a := by
  ext z
  simp [ops, BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

abbrev Cut := Fin 32 × Fin 32

def cutBit (c : Cut) (w : W) : Bool := w.getLsbD c.1.val != w.getLsbD c.2.val

theorem cut_not (c : Cut) (w : W) : cutBit c (~~~w) = cutBit c w := by
  simp [cutBit, c.1.isLt, c.2.isLt]

theorem cut_norm (c : Cut) (w : W) : cutBit c (norm w) = cutBit c w := by
  unfold norm
  split <;> simp [cut_not]

theorem cut_gate (c : Cut) (a b z : W) (hz : z ∈ gate a b)
    (hd : cutBit c z = true) : cutBit c a = true ∨ cutBit c b = true := by
  by_contra! h
  have ha : a.getLsbD c.1.val = a.getLsbD c.2.val := by simpa [cutBit] using h.1
  have hb : b.getLsbD c.1.val = b.getLsbD c.2.val := by simpa [cutBit] using h.2
  have hz' := (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
  rcases hz' with rfl | rfl | rfl | rfl <;> rw [cut_norm] at hd <;>
    simp only [cutBit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
      c.1.isLt, c.2.isLt, decide_true, Bool.true_and, ha, hb] at hd <;> simp at hd

def wireMask (cs : List Cut) (w : W) : Nat :=
  cs.foldr (fun c mask => Nat.bit (cutBit c w) mask) 0

theorem wireMask_bit (cs : List Cut) (w : W) (i : Nat) :
    (wireMask cs w).testBit i = (cs[i]?.map fun c => cutBit c w).getD false := by
  induction cs generalizing i with
  | nil => simp [wireMask]
  | cons c cs ih =>
    cases i with
    | zero => simp [wireMask]
    | succ i => simpa [wireMask, Nat.testBit_bit_succ] using ih i

def unionMask (cs : List Cut) (ws : List W) : Nat :=
  ws.foldr (fun w mask => wireMask cs w ||| mask) 0

theorem unionMask_bit (cs : List Cut) (ws : List W) (i : Nat) :
    (unionMask cs ws).testBit i = true ↔ ∃ w ∈ ws, (wireMask cs w).testBit i = true := by
  induction ws with
  | nil => simp [unionMask]
  | cons w ws ih =>
    change ((wireMask cs w ||| unionMask cs ws).testBit i = true) ↔ _
    simp [ih]

def covers (cs : List Cut) (g : W) (ws : List W) : Bool :=
  wireMask cs g &&& unionMask cs ws == wireMask cs g

theorem covers_of_live (cs : List Cut) (g : W) (ws : List W) (k : Nat)
    (h : live gate g k ws.toFinset) : covers cs g ws = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hg : (wireMask cs g).testBit i
  · simp
  · have hg' := hg
    rw [wireMask_bit] at hg'
    cases hcs : cs[i]? with
    | none => simp [hcs] at hg'
    | some c =>
      obtain ⟨w, hw, hd⟩ := live_separates (fun w => cutBit c w = true)
        (by simpa [hcs] using hg') (cut_gate c) h
      have hu : (unionMask cs ws).testBit i = true := (unionMask_bit cs ws i).mpr
        ⟨w, List.mem_toFinset.mp hw, by simpa [wireMask_bit, hcs] using hd⟩
      simp [hu]

def children (cs : List Cut) (g : W) (fuel : Nat) (ws : List W) : List (List W) :=
  (pairs ws).flatMap fun (a, b, rest) =>
    (ops a b).flatMap fun w =>
      if (a :: b :: rest).contains w then []
      else (keepChoices a b rest).filterMap fun kept =>
        if decide (kept.length ≤ fuel) && covers cs g (w :: kept) then some (w :: kept) else none

theorem children_complete (cs : List Cut) {g : W} {fuel : Nat} {ws : List W}
    (hn : ws.Nodup) (h : live gate g (fuel+1) ws.toFinset) :
    g ∈ ws ∨ ∃ child ∈ children cs g fuel ws, child.Nodup ∧ live gate g fuel child.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · left
    apply List.mem_toFinset.mp
    rw [done]
    simp
  · right
    obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have step {u v : W} (hpair : (u,v,r) ∈ pairs ws) (perm : ws.Perm (u :: v :: r))
        (hset : ws.toFinset = insert u (insert v needed)) (hop : z ∈ gate u v) :
        ∃ child ∈ children cs g fuel ws, child.Nodup ∧ live gate g fuel child.toFinset := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live gate g fuel (z :: kept).toFinset := by simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have hnew : z ∉ u :: v :: r := by
        intro hz
        exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hz))
      refine ⟨z :: kept, ?_, hnd, hl⟩
      unfold children
      apply List.mem_flatMap.mpr ⟨(u, v, r), hpair, ?_⟩
      apply List.mem_flatMap.mpr ⟨z, List.mem_toFinset.mp hop, ?_⟩
      simp only [List.contains_eq_mem, decide_eq_true_eq, hnew, ite_false, List.mem_filterMap]
      exact ⟨kept, hk, by simp [show kept.length ≤ fuel by omega, covers_of_live cs g _ fuel hl]⟩
    rcases hm with direct | swap
    · exact step direct hp hs hz
    · exact step swap (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (gate_comm a b ▸ hz)

def rowOK (cs : List Cut) (g : W) (fuel : Nat) (closed : List W → Bool) (ws : List W) : Bool :=
  !ws.contains g && match fuel with
  | 0 => true
  | k+1 => (children cs g k ws).all closed

theorem row_reject (cs : List Cut) (g : W) {fuel : Nat} {closed : List W → Bool} {ws : List W}
    (hn : ws.Nodup) (hrow : rowOK cs g fuel closed ws = true)
    (hprev : ∀ k, fuel = k+1 → ∀ child, child.Nodup → closed child = true →
      ¬live gate g k child.toFinset) : ¬live gate g fuel ws.toFinset := by
  intro proof
  have hx : g ∉ ws := by
    have hgoal := (Bool.and_eq_true_iff.mp hrow).1
    simpa using hgoal
  cases fuel with
  | zero => exact hx (List.mem_toFinset.mp (proof.symm ▸ Finset.mem_singleton_self g))
  | succ k =>
    rcases children_complete cs hn proof with here | ⟨child, hc, hnchild, later⟩
    · exact hx here
    · exact hprev k rfl child hnchild (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hrow).2 child hc) later

abbrev AssignmentPerm := Equiv.Perm (Fin 32)

def lastAssignment : Fin 32 := ⟨31, by decide⟩

def swizzle (u : AssignmentPerm) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 32 => w.getLsbD (u i).val)).cast (by simp)

theorem swizzle_bit (u : AssignmentPerm) (w : W) (i : Fin 32) :
    (swizzle u w).getLsbD i.val = w.getLsbD (u i).val := by
  simp only [swizzle, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]

theorem word_ext {x y : W} (h : ∀ i : Fin 32, x.getLsbD i.val = y.getLsbD i.val) : x = y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simpa only [BitVec.getLsbD_eq_getElem hi] using h ⟨i, hi⟩

theorem swizzle_injective (u : AssignmentPerm) : Function.Injective (swizzle u) := by
  intro a b h
  apply word_ext
  intro i
  have e := congrArg (fun w : W => w.getLsbD (u.symm i).val) h
  simpa only [swizzle_bit, Equiv.apply_symm_apply] using e

theorem swizzle_and (u : AssignmentPerm) (a b : W) :
    swizzle u (a &&& b) = swizzle u a &&& swizzle u b := by
  apply word_ext; intro i
  simp only [BitVec.getLsbD_and, swizzle_bit]

theorem swizzle_or (u : AssignmentPerm) (a b : W) :
    swizzle u (a ||| b) = swizzle u a ||| swizzle u b := by
  apply word_ext; intro i
  simp only [BitVec.getLsbD_or, swizzle_bit]

theorem swizzle_not (u : AssignmentPerm) (a : W) : swizzle u (~~~a) = ~~~swizzle u a := by
  apply word_ext; intro i
  simp only [BitVec.getLsbD_not, swizzle_bit, i.isLt, (u i).isLt, decide_true, Bool.true_and]

theorem swizzle_zero (u : AssignmentPerm) : swizzle u 0 = 0 := by
  apply word_ext; intro i
  change (swizzle u (0#32)).getLsbD i.val = (0#32).getLsbD i.val
  simp only [swizzle_bit, BitVec.getLsbD_zero]

theorem swizzle_norm (u : AssignmentPerm) (hu : u lastAssignment = lastAssignment) (a : W) :
    swizzle u (norm a) = norm (swizzle u a) := by
  have e : (swizzle u a).getLsbD 31 = a.getLsbD 31 := by
    have e' := swizzle_bit u a lastAssignment
    rw [hu] at e'
    exact e'
  simp only [norm, e]
  split <;> simp [swizzle_not]

theorem gate_swizzle (u : AssignmentPerm) (hu : u lastAssignment = lastAssignment)
    {a b z : W} (hz : z ∈ gate a b) : swizzle u z ∈ gate (swizzle u a) (swizzle u b) := by
  have old := List.mem_filter.mp (List.mem_toFinset.mp hz)
  have nz : swizzle u z ≠ 0 := by
    intro eq
    have hzero := swizzle_injective u (eq.trans (swizzle_zero u).symm)
    simpa [hzero] using old.2
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨?_, by simpa using nz⟩
  have zin := old.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at zin ⊢
  rcases zin with rfl | rfl | rfl | rfl <;>
    simp [swizzle_norm u hu, swizzle_or, swizzle_and, swizzle_not]

theorem live_swizzle (u : AssignmentPerm) (hu : u lastAssignment = lastAssignment)
    {g : W} (hg : swizzle u g = g) {fuel : Nat} {s : Finset W} (h : live gate g fuel s) :
    live gate g fuel (s.image (swizzle u)) := by
  induction fuel generalizing s with
  | zero =>
    change s = {g} at h
    show s.image (swizzle u) = {g}
    simp [h, hg]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, he, tail⟩
    · exact .inl (ih skip)
    · have under : swizzle u z ∉ s.image (swizzle u) := by
        intro hv
        obtain ⟨v, hvs, eq⟩ := Finset.mem_image.mp hv
        exact hout (swizzle_injective u eq ▸ hvs)
      refine .inr ⟨swizzle u a, Finset.mem_image_of_mem _ ha, swizzle u b,
        Finset.mem_image_of_mem _ hb, fun eq => hab (swizzle_injective u eq), swizzle u z,
        gate_swizzle u hu hz, under, rest.image (swizzle u), ?_, ?_⟩
      · simp [he]
      · simpa using ih tail

def sorted (ws : List W) : List W := ws.mergeSort (fun a b => a.toNat ≤ b.toNat)

theorem swizzle_list (u : AssignmentPerm) (hu : u lastAssignment = lastAssignment)
    {g : W} (hg : swizzle u g = g) {fuel : Nat} {ws : List W} (h : live gate g fuel ws.toFinset) :
    live gate g fuel (sorted (ws.map (swizzle u))).toFinset := by
  have hs := live_swizzle u hu hg h
  convert hs using 1
  ext w
  have hp := List.mergeSort_perm (ws.map (swizzle u)) (fun a b : W => decide (a.toNat ≤ b.toNat))
  simp [sorted, hp.mem_iff]

theorem swizzle_sorted_nodup (u : AssignmentPerm) {ws : List W} (h : ws.Nodup) :
    (sorted (ws.map (swizzle u))).Nodup := by
  apply (List.mergeSort_perm ..).nodup_iff.mpr
  exact List.Nodup.map (swizzle_injective u) h

def symLookup (perms : List AssignmentPerm) (inPrevious : List W → Bool) (ws : List W) : Bool :=
  perms.any fun u => inPrevious (sorted (ws.map (swizzle u)))

theorem symLookup_reject (perms : List AssignmentPerm) (inPrevious : List W → Bool)
    {g : W} {fuel : Nat} {ws : List W}
    (hPerms : ∀ u ∈ perms, u lastAssignment = lastAssignment ∧ swizzle u g = g)
    (hPrev : ∀ ts, ts.Nodup → inPrevious ts = true → ¬live gate g fuel ts.toFinset)
    (hn : ws.Nodup) (hlookup : symLookup perms inPrevious ws = true) : ¬live gate g fuel ws.toFinset := by
  obtain ⟨u, hu, found⟩ := List.any_eq_true.mp hlookup
  have rules := hPerms u hu
  intro h
  exact hPrev _ (swizzle_sorted_nodup u hn) found (swizzle_list u rules.1 rules.2 h)

inductive StateTree where
  | empty
  | branch (key : Nat) (less greater : StateTree)

def StateTree.contains (code : Nat) : StateTree → Bool
  | .empty => false
  | .branch key less greater =>
    if code = key then true
    else if code < key then less.contains code else greater.contains code

def StateTree.allKeys (p : Nat → Bool) : StateTree → Bool
  | .empty => true
  | .branch key less greater => p key && (less.allKeys p && greater.allKeys p)

theorem StateTree.allKeys_of_contains (tree : StateTree) (p : Nat → Bool) (code : Nat)
    (hcheck : tree.allKeys p = true) (hhit : tree.contains code = true) : p code = true := by
  induction tree with
  | empty => simp [contains] at hhit
  | branch key less greater hl hr =>
    have check := Bool.and_eq_true_iff.mp hcheck
    by_cases eq : code = key
    · exact eq.symm ▸ check.1
    · have sub := Bool.and_eq_true_iff.mp check.2
      by_cases lt : code < key
      · exact hl sub.1 (by simpa [contains, eq, lt] using hhit)
      · exact hr sub.2 (by simpa [contains, eq, lt] using hhit)

private def radix : Nat := 4294967296

def encode : List W → Nat
  | [] => 1
  | w :: rest => w.toNat + radix * encode rest

def decode : Nat → Nat → List W
  | 0, _ => []
  | k+1, code =>
    if code = 1 then [] else BitVec.ofNat 32 code :: decode k (code / radix)

theorem encode_positive (ws : List W) : 0 < encode ws := by
  induction ws with
  | nil => decide
  | cons w rest ih =>
    have pos : 0 < radix * encode rest := Nat.mul_pos (by decide) ih
    exact Nat.lt_of_lt_of_le pos (Nat.le_add_left ..)

theorem decode_encode (ws : List W) (k : Nat) (hw : ws.length ≤ k) : decode k (encode ws) = ws := by
  induction ws generalizing k with
  | nil => cases k <;> rfl
  | cons w rest ih =>
    cases k with
    | zero => simp at hw
    | succ k =>
      have hk : rest.length ≤ k := Nat.le_of_succ_le_succ hw
      have hlt : w.toNat < radix := w.isLt
      have mul : radix ≤ radix * encode rest := by
        exact Nat.le_mul_of_pos_right _ (encode_positive rest)
      have ne : w.toNat + radix * encode rest ≠ 1 := by
        have one : 1 < radix := by decide
        omega
      have div : (w.toNat + radix * encode rest) / radix = encode rest := by
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt, Nat.zero_add]
      have word : BitVec.ofNat 32 (w.toNat + radix * encode rest) = w := by
        apply BitVec.eq_of_toNat_eq
        change (w.toNat + radix * encode rest) % radix = w.toNat
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      simp only [encode, decode, ne, ite_false, div, word, ih k hk]

def checkLevel (cs : List Cut) (g : W) (perms : List AssignmentPerm)
    (tables : Nat → StateTree) (fuel : Nat) : Bool :=
  let previous := symLookup perms (fun ws => (tables (fuel-1)).contains (encode ws))
  (tables fuel).allKeys fun key =>
    let ws := decode (fuel+1) key
    decide ws.Nodup && rowOK cs g fuel previous ws

theorem checked_tables_reject (cs : List Cut) (g : W) (perms : List AssignmentPerm)
    (tables : Nat → StateTree) (fuel : Nat) (ws : List W)
    (hPerms : ∀ u ∈ perms, u lastAssignment = lastAssignment ∧ swizzle u g = g)
    (hLevels : ∀ k ≤ fuel, checkLevel cs g perms tables k = true)
    (hNodup : ws.Nodup) (hit : (tables fuel).contains (encode ws) = true) :
    ¬live gate g fuel ws.toFinset := by
  induction fuel generalizing ws with
  | zero =>
    intro hLive
    have hw := live_card hLive
    rw [List.toFinset_card_of_nodup hNodup] at hw
    have ok := (tables 0).allKeys_of_contains _ _ (hLevels 0 (Nat.le_refl 0)) hit
    have hrow := (Bool.and_eq_true_iff.mp ok).2
    rw [decode_encode ws 1 hw] at hrow
    exact row_reject cs g hNodup hrow (by simp) hLive
  | succ k ih =>
    intro hLive
    have hw := live_card hLive
    rw [List.toFinset_card_of_nodup hNodup] at hw
    have ok := (tables (k+1)).allKeys_of_contains _ _ (hLevels _ (Nat.le_refl _)) hit
    have hrow := (Bool.and_eq_true_iff.mp ok).2
    rw [decode_encode ws (k+1+1) hw] at hrow
    apply row_reject cs g hNodup hrow ?_ hLive
    intro j he child hn entry
    have eq : j = k := Nat.succ.inj he.symm
    subst j
    apply symLookup_reject _ _ hPerms ?_ hn entry
    intro ts hts found
    exact ih ts (fun j hj => hLevels j (Nat.le_succ_of_le hj)) hts found

theorem checked_tables_refute_build (cs : List Cut) (g : W) (perms : List AssignmentPerm)
    (tables : Nat → StateTree) (fuel : Nat) (roots : List W)
    (hPerms : ∀ u ∈ perms, u lastAssignment = lastAssignment ∧ swizzle u g = g)
    (hLevels : ∀ k ≤ fuel, checkLevel cs g perms tables k = true)
    (hNodup : roots.Nodup) (hit : (tables fuel).contains (encode roots) = true)
    (essential : ∀ x ∈ roots, ∃ c : Cut, cutBit c g = true ∧
      ∀ y ∈ roots, cutBit c y = true → y = x) : ¬build gate g fuel roots.toFinset := by
  intro h
  obtain ⟨s, hs, hl⟩ := compress h
  have eq : s = roots.toFinset := by
    apply Finset.Subset.antisymm hs
    intro x hx
    obtain ⟨c, hg, he⟩ := essential x (List.mem_toFinset.mp hx)
    obtain ⟨y, hy, hd⟩ := live_separates (fun w => cutBit c w = true) hg (cut_gate c) hl
    exact he y (List.mem_toFinset.mp (hs hy)) hd ▸ hy
  exact checked_tables_reject cs g perms tables fuel roots hPerms hLevels hNodup hit (eq ▸ hl)

def wordAvailable (bank : Finset W) (w : W) : Prop := norm w = 0 ∨ norm w ∈ bank

def wordReachable (bank : Finset W) (w : W) : Prop := wordAvailable bank w ∨
  ∃ a ∈ bank, ∃ b ∈ bank, a ≠ b ∧ ∃ z ∈ gate a b, wordAvailable (insert z bank) w

theorem norm_sides (w : W) : w = norm w ∨ w = ~~~norm w := by
  unfold norm
  split <;> simp

theorem wordAvailable_not {bank : Finset W} {w : W} :
    wordAvailable bank (~~~w) ↔ wordAvailable bank w := by
  simp only [wordAvailable, norm_not]

theorem wordReachable_not {bank : Finset W} {w : W} :
    wordReachable bank (~~~w) ↔ wordReachable bank w := by
  simp only [wordReachable, wordAvailable_not]

theorem wordAvailable_insert {bank : Finset W} {w : W} (z : W) (h : wordAvailable bank w) :
    wordAvailable (insert z bank) w := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (Finset.mem_insert_of_mem h)

theorem word_and_reach {bank : Finset W} {x y : W}
    (hx : wordAvailable bank x) (hy : wordAvailable bank y) : wordReachable bank (x &&& y) := by
  have zero : wordAvailable bank (0#32) := .inl (by decide)
  let a := norm x
  let b := norm y
  have ha : a = 0 ∨ a ∈ bank := hx
  have hb : b = 0 ∨ b ∈ bank := hy
  by_cases ha0 : a = 0
  · rcases norm_sides x with e | e
    · rw [show x = (0#32) from e.trans ha0, BitVec.zero_and]
      exact .inl zero
    · rw [show x = ~~~(0#32) from e.trans (congrArg (~~~·) ha0)]
      change wordReachable bank (BitVec.allOnes 32 &&& y)
      rw [BitVec.allOnes_and]
      exact .inl hy
  by_cases hb0 : b = 0
  · rcases norm_sides y with e | e
    · rw [show y = (0#32) from e.trans hb0, BitVec.and_zero]
      exact .inl zero
    · rw [show y = ~~~(0#32) from e.trans (congrArg (~~~·) hb0)]
      change wordReachable bank (x &&& BitVec.allOnes 32)
      rw [BitVec.and_allOnes]
      exact .inl hx
  have hma := ha.resolve_left ha0
  have hmb := hb.resolve_left hb0
  have xs : x = a ∨ x = ~~~a := norm_sides x
  have ys : y = b ∨ y = ~~~b := norm_sides y
  by_cases eq : a = b
  · have hword : wordAvailable bank a := .inr ((norm_fixed x).symm ▸ hma)
    have hdual : wordAvailable bank (~~~a) := wordAvailable_not.mpr hword
    rw [← eq] at ys
    rcases xs with ex | ex <;> rcases ys with ey | ey <;> rw [ex, ey]
    · rw [BitVec.and_self]; exact .inl hword
    · rw [BitVec.and_not_self]; exact .inl zero
    · rw [BitVec.not_and_self]; exact .inl zero
    · rw [BitVec.and_self]; exact .inl hdual
  have lift (z : W) (h : norm z ∈
      [norm (a &&& b), norm (a ||| b), norm (a &&& ~~~b), norm (b &&& ~~~a)]) : wordReachable bank z := by
    by_cases e : norm z = 0
    · exact .inl (.inl e)
    · have hop : norm z ∈ gate a b :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h, by simpa only [bne_iff_ne] using e⟩)
      exact .inr ⟨a, hma, b, hmb, eq, norm z, hop, .inr (Finset.mem_insert_self ..)⟩
  rcases xs with ex | ex <;> rcases ys with ey | ey <;> rw [ex, ey]
  · exact lift _ (by simp)
  · exact lift _ (by simp)
  · exact lift _ (by simp [BitVec.and_comm (~~~a) b])
  · exact lift _ (by simp only [← BitVec.not_or, norm_not]; simp)

theorem word_or_reach {bank : Finset W} {x y : W}
    (hx : wordAvailable bank x) (hy : wordAvailable bank y) : wordReachable bank (x ||| y) := by
  have h := word_and_reach (wordAvailable_not.mpr hx) (wordAvailable_not.mpr hy)
  simpa only [BitVec.not_and, BitVec.not_not] using wordReachable_not.mpr h

section ProgramProjection

variable {D : Type}

def fromFunction (points : Fin 32 → D) (f : D → Bool) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 32 => f (points i))).cast (by simp)

theorem fromFunction_bit (points : Fin 32 → D) (f : D → Bool) (i : Fin 32) :
    (fromFunction points f).getLsbD i.val = f (points i) := by
  simp only [fromFunction, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]

def freeAvailable (s : Set (D → Bool)) (f : D → Bool) : Prop :=
  (∃ value : Bool, f = fun _ => value) ∨ ∃ a ∈ s, f = a ∨ f = fun x => !a x

def combine (t : Bool) (a b : D → Bool) : D → Bool :=
  fun x => if t then a x && b x else a x || b x

def freeProgram : Set (D → Bool) → (D → Bool) → Nat → Prop
  | s, f, 0 => freeAvailable s f
  | s, f, k+1 => ∃ (t : Bool) (a b : D → Bool), freeAvailable s a ∧ freeAvailable s b ∧
      freeProgram (insert (combine t a b) s) f k

theorem fromFunction_const (points : Fin 32 → D) (value : Bool) :
    fromFunction points (fun _ => value) = (if value then ~~~(0#32) else 0#32) := by
  apply word_ext; intro i
  rw [fromFunction_bit]
  cases value
  · change false = (0#32).getLsbD i.val
    rw [BitVec.getLsbD_zero]
  · change true = (~~~(0#32)).getLsbD i.val
    simp only [BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and, BitVec.getLsbD_zero, Bool.not_false]

theorem fromFunction_not (points : Fin 32 → D) (f : D → Bool) :
    fromFunction points (fun x => !f x) = ~~~fromFunction points f := by
  apply word_ext; intro i
  simp only [fromFunction_bit, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]

theorem fromFunction_combine (points : Fin 32 → D) (t : Bool) (a b : D → Bool) :
    fromFunction points (combine t a b) =
      if t then fromFunction points a &&& fromFunction points b
      else fromFunction points a ||| fromFunction points b := by
  apply word_ext; intro i
  cases t <;> simp only [fromFunction_bit, combine, Bool.false_eq_true, ite_false, ite_true,
    BitVec.getLsbD_and, BitVec.getLsbD_or]

theorem available_project (points : Fin 32 → D) {s : Set (D → Bool)} {f : D → Bool}
    {bank : Finset W} (inv : ∀ w ∈ s, wordAvailable bank (fromFunction points w))
    (h : freeAvailable s f) : wordAvailable bank (fromFunction points f) := by
  rcases h with ⟨value, rfl⟩ | ⟨w, hw, rfl | rfl⟩
  · have zero : wordAvailable bank (0#32) := .inl (by decide)
    rw [fromFunction_const]
    cases value
    · exact zero
    · exact wordAvailable_not.mpr zero
  · exact inv _ hw
  · rw [fromFunction_not]
    exact wordAvailable_not.mpr (inv _ hw)

theorem program_project (points : Fin 32 → D) {s : Set (D → Bool)} {f : D → Bool}
    {k : Nat} (p : freeProgram s f k) (nonzero : norm (fromFunction points f) ≠ 0) :
    ∀ bank : Finset W, (∀ w ∈ s, wordAvailable bank (fromFunction points w)) →
      build gate (norm (fromFunction points f)) k bank := by
  induction k generalizing s with
  | zero =>
    intro bank inv
    exact (available_project points inv p).resolve_left nonzero
  | succ k ih =>
    intro bank inv
    rcases p with ⟨t,a,b,ha,hb,rest⟩
    have wa := available_project points inv ha
    have wb := available_project points inv hb
    have hz : wordReachable bank (fromFunction points (combine t a b)) := by
      rw [fromFunction_combine]
      cases t
      · exact word_or_reach wa wb
      · exact word_and_reach wa wb
    rcases hz with held | ⟨u, hu, v, hv, hne, z, hz, added⟩
    · refine .inl (ih rest bank ?_)
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact held
      · exact inv _ hw
    · refine .inr ⟨u,hu,v,hv,hne,z,hz,ih rest (insert z bank) ?_⟩
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact added
      · exact wordAvailable_insert _ (inv _ hw)

theorem build_grow {g : W} {roots : Finset W} {k m : Nat}
    (h : build gate g k roots) (hk : k ≤ m) : build gate g m roots := by
  induction hk with
  | refl => exact h
  | step _ ih => exact .inl ih

theorem program_lower_of_reject (points : Fin 32 → D) {s : Set (D → Bool)} {f : D → Bool}
    {bank : Finset W} {fuel : Nat} (inv : ∀ w ∈ s, wordAvailable bank (fromFunction points w))
    (nonzero : norm (fromFunction points f) ≠ 0)
    (reject : ¬build gate (norm (fromFunction points f)) fuel bank) :
    ∀ k, freeProgram s f k → fuel + 1 ≤ k := by
  intro k p
  by_contra! neg
  exact reject (build_grow (program_project points p nonzero bank inv) (by omega))

end ProgramProjection

end Certificate46868

namespace Certificate46868.Projection

open PEqualNP.Outside.FirstPair46868 in
def points (pinned : Fin 6) (row : Fin 32) : X :=
  fun i => if i = pinned then false else row.val.testBit (if i < pinned then i.val else i.val - 1)

def inputWords : List W := [65535, 16711935, 252645135, 858993459, 1431655765]

open PEqualNP.Outside.FirstPair46868 in
theorem inputStock0 (f : F) (hf : f ∈ stock) :
    wordAvailable inputWords.toFinset (fromFunction (points 0) f) := by
  obtain ⟨i, rfl⟩ := hf
  fin_cases i <;> unfold wordAvailable <;> decide +kernel

open PEqualNP.Outside.FirstPair46868 in
theorem inputStock2 (f : F) (hf : f ∈ stock) :
    wordAvailable inputWords.toFinset (fromFunction (points 2) f) := by
  obtain ⟨i, rfl⟩ := hf
  fin_cases i <;> unfold wordAvailable <;> decide +kernel

open PEqualNP.Outside.FirstPair46868 in
set_option maxHeartbeats 3000000 in
theorem pin0Word : norm (fromFunction (points 0) (rs 0 false target)) = (358045567 : W) := by
  decide +kernel

open PEqualNP.Outside.FirstPair46868 in
set_option maxHeartbeats 3000000 in
theorem pin2Word : norm (fromFunction (points 2) (rs 2 false target)) = (286594391 : W) := by
  decide +kernel

theorem inputWordsNodup : inputWords.Nodup := by decide

private theorem eachInputWord {p : W → Prop} (h0 : p 65535) (h1 : p 16711935)
    (h2 : p 252645135) (h3 : p 858993459) (h4 : p 1431655765) :
    ∀ y ∈ inputWords, p y := by
  intro y hy
  simp only [inputWords, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem inputCuts0 : ∀ x ∈ inputWords, ∃ c : Cut, cutBit c (358045567 : W) = true ∧
    ∀ y ∈ inputWords, cutBit c y = true → y = x := by
  intro x hx
  simp only [inputWords, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨3,19⟩, by decide, by apply eachInputWord <;> decide⟩
  · exact ⟨⟨3,11⟩, by decide, by apply eachInputWord <;> decide⟩
  · exact ⟨⟨3,7⟩, by decide, by apply eachInputWord <;> decide⟩
  · exact ⟨⟨5,7⟩, by decide, by apply eachInputWord <;> decide⟩
  · exact ⟨⟨6,7⟩, by decide, by apply eachInputWord <;> decide⟩

theorem inputCuts2 : ∀ x ∈ inputWords, ∃ c : Cut, cutBit c (286594391 : W) = true ∧
    ∀ y ∈ inputWords, cutBit c y = true → y = x := by
  intro x hx
  simp only [inputWords, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨1,17⟩, by decide, by apply eachInputWord <;> decide⟩
  · exact ⟨⟨1,9⟩, by decide, by apply eachInputWord <;> decide⟩
  · exact ⟨⟨1,5⟩, by decide, by apply eachInputWord <;> decide⟩
  · exact ⟨⟨1,3⟩, by decide, by apply eachInputWord <;> decide⟩
  · exact ⟨⟨2,3⟩, by decide, by apply eachInputWord <;> decide⟩

open PEqualNP.Outside.FirstPair46868 in
theorem programTransfer {s : Set F} {f : F} {k : Nat} (p : Prog s f k) : freeProgram s f k := by
  induction k generalizing s with
  | zero => exact p
  | succ k ih =>
    obtain ⟨t,a,b,ha,hb,tail⟩ := p
    exact ⟨t,a,b,ha,hb,ih tail⟩

open PEqualNP.Outside.FirstPair46868 in
theorem lower11_of_certificate (h0 : ¬build gate (358045567 : W) 8 inputWords.toFinset)
    (h2 : ¬build gate (286594391 : W) 8 inputWords.toFinset) : Low 11 target := by
  apply lower11_of_cofactors
  · intro k p
    exact program_lower_of_reject (points 0) inputStock0 (by rw [pin0Word]; decide)
      (by rwa [pin0Word]) k (programTransfer p)
  · intro k p
    exact program_lower_of_reject (points 2) inputStock2 (by rw [pin2Word]; decide)
      (by rwa [pin2Word]) k (programTransfer p)

end Certificate46868.Projection
