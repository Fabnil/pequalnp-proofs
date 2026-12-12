import Mathlib.Data.Fin.Basic

namespace ChvatalParsimony

abbrev Node (V C : Type) := Sum (V × Bool) (C × Fin 3)

def arc {V C : Type} (lit : C → V → Bool → Prop) :
    Node V C → Node V C → Prop
  | .inl (v,b), .inl (w,d) => v = w ∧ b ≠ d
  | .inr (c,i), .inr (h,j) => c = h ∧ j = i + 1
  | .inr (c,_), .inl (v,b) => lit c v b
  | _, _ => False

def isKernel {V C : Type} (lit : C → V → Bool → Prop) (K : Node V C → Bool) : Prop :=
  (∀ x y, K x = true → K y = true → ¬ arc lit x y) ∧
    (∀ x, K x = false → ∃ y, arc lit x y ∧ K y = true)

def satisfies {V C : Type} (lit : C → V → Bool → Prop) (a : V → Bool) : Prop :=
  ∀ c, ∃ v, lit c v (a v)

def readAssignment {V C : Type} (K : Node V C → Bool) (v : V) : Bool :=
  K (.inl (v,true))

def assignmentKernel {V C : Type} (a : V → Bool) : Node V C → Bool
  | .inl (v,b) => b == a v
  | .inr _ => false

theorem kernel_canonical {V C : Type} (lit : C → V → Bool → Prop) (K : Node V C → Bool)
    (hK : isKernel lit K) :
    satisfies lit (readAssignment K) ∧ K = assignmentKernel (readAssignment K) := by
  obtain ⟨hInd, hAbs⟩ := hK
  have hk (v : V) : K (.inl (v,readAssignment K v)) = true := by
    match h : K (.inl (v,true)) with
    | true =>
      simp only [readAssignment, h]
    | false =>
      obtain ⟨y, he, hy⟩ := hAbs (.inl (v,true)) h
      cases y with
      | inl p =>
        obtain ⟨w,b⟩ := p
        change v = w ∧ true ≠ b at he
        obtain ⟨rfl, he⟩ := he
        cases b with
        | false => simpa only [readAssignment, h] using hy
        | true => exact False.elim (he rfl)
      | inr p => exact False.elim he
  have ha (v : V) (b : Bool) (hb : K (.inl (v,b)) = true) : b = readAssignment K v := by
    by_cases he : b = readAssignment K v
    · exact he
    · exact False.elim (hInd _ _ hb (hk v) ⟨rfl,he⟩)
  have hTwin (c : C) : ∃ i : Fin 3, K (.inr (c,i)) = false ∧ K (.inr (c,i+1)) = false := by
    match h0 : K (.inr (c,0)) with
    | true =>
      have h1 : K (.inr (c,1)) = false := by
        cases hj : K (.inr (c,1))
        · rfl
        · exact False.elim (hInd _ _ h0 hj ⟨rfl,rfl⟩)
      have h2 : K (.inr (c,2)) = false := by
        cases hj : K (.inr (c,2))
        · rfl
        · exact False.elim (hInd _ _ hj h0 ⟨rfl,rfl⟩)
      exact ⟨1,h1,h2⟩
    | false =>
      match h1 : K (.inr (c,1)) with
      | false => exact ⟨0,h0,h1⟩
      | true =>
        have h2 : K (.inr (c,2)) = false := by
          cases hj : K (.inr (c,2))
          · rfl
          · exact False.elim (hInd _ _ h1 hj ⟨rfl,rfl⟩)
        exact ⟨2,h2,h0⟩
  have hs : satisfies lit (readAssignment K) := by
    intro c
    obtain ⟨i,hi,hj⟩ := hTwin c
    obtain ⟨x,e,hx⟩ := hAbs (.inr (c,i)) hi
    cases x with
    | inl p =>
      obtain ⟨v,b⟩ := p
      change lit c v b at e
      exact ⟨v, ha v b hx ▸ e⟩
    | inr p =>
      obtain ⟨d,j⟩ := p
      change c = d ∧ j = i+1 at e
      obtain ⟨rfl,rfl⟩ := e
      exact Bool.noConfusion (hj ▸ hx)
  refine ⟨hs, ?_⟩
  funext x
  cases x with
  | inl p =>
    obtain ⟨v,b⟩ := p
    cases h : K (.inl (v,b))
    · have hne : b ≠ readAssignment K v := by
        intro e
        subst b
        exact Bool.noConfusion (h ▸ hk v)
      simp [assignmentKernel, hne]
    · simp [assignmentKernel, ha v b h]
  | inr p =>
    obtain ⟨c,i⟩ := p
    obtain ⟨v,hv⟩ := hs c
    cases h : K (.inr (c,i))
    · rfl
    · exact False.elim (hInd _ _ h (hk v) hv)

theorem assignment_isKernel {V C : Type} (lit : C → V → Bool → Prop) (a : V → Bool)
    (ha : satisfies lit a) : isKernel lit (assignmentKernel a) := by
  constructor
  · intro x y hx hy h
    cases x with
    | inl p =>
      cases y with
      | inl q =>
        obtain ⟨v,b⟩ := p
        obtain ⟨w,d⟩ := q
        change v = w ∧ b ≠ d at h
        obtain ⟨rfl,hBd⟩ := h
        have hb : b = a v := by simpa [assignmentKernel] using hx
        have hd : d = a v := by simpa [assignmentKernel] using hy
        exact hBd (hb.trans hd.symm)
      | inr q => exact Bool.noConfusion hy
    | inr p => exact Bool.noConfusion hx
  · intro x hx
    cases x with
    | inl p =>
      obtain ⟨v,b⟩ := p
      have hne : b ≠ a v := by simpa [assignmentKernel] using hx
      exact ⟨.inl (v,a v), ⟨rfl,hne⟩, by simp [assignmentKernel]⟩
    | inr p =>
      obtain ⟨c,i⟩ := p
      obtain ⟨v,hv⟩ := ha c
      exact ⟨.inl (v,a v), hv, by simp [assignmentKernel]⟩

def satisfyingAssignmentsEquivKernels {V C : Type} (lit : C → V → Bool → Prop) :
    {a : V → Bool // satisfies lit a} ≃ {K : Node V C → Bool // isKernel lit K} where
  toFun a := ⟨assignmentKernel a.1, assignment_isKernel lit a.1 a.2⟩
  invFun K := ⟨readAssignment K.1, (kernel_canonical lit K.1 K.2).1⟩
  left_inv a := by
    apply Subtype.ext
    funext v
    cases h : a.1 v <;> simp [readAssignment, assignmentKernel, h]
  right_inv K := Subtype.ext (kernel_canonical lit K.1 K.2).2.symm

end ChvatalParsimony
