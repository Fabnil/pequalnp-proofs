import Mathlib

namespace OnePhaseStage

abbrev Signature := Bool × Bool
abbrev Rails := Bool × Bool
abbrev Raw := Signature × Rails

def majorityBit (a b c : Bool) : Bool :=
  if a = b then a else c

def majorityPair (a b c : Bool × Bool) : Bool × Bool :=
  (majorityBit a.1 b.1 c.1, majorityBit a.2 b.2 c.2)

def majority (a b c : Raw) : Raw :=
  (majorityPair a.1 b.1 c.1, majorityPair a.2 b.2 c.2)

def allows (s : Signature) (r : Rails) : Prop :=
  r.1 = (if r.1 ^^ r.2 then s.2 else s.1)

instance (s : Signature) (r : Rails) : Decidable (allows s r) := by
  unfold allows
  infer_instance

def admissible (S : Set Signature) (x : Raw) : Prop :=
  x.1 ∈ S ∧ allows x.1 x.2

def Closed (S : Set Signature) : Prop :=
  ∀ x y z, admissible S x → admissible S y → admissible S z →
    admissible S (majority x y z)

theorem equal_signature_iff (w a b : Bool) :
    allows (w, w) (a, b) ↔ a = w := by
  cases w <;> cases a <;> cases b <;> decide

theorem unequal_signature_iff (w a b : Bool) :
    allows (w, !w) (a, b) ↔ b = w := by
  cases w <;> cases a <;> cases b <;> decide

theorem no_two_equal_and_unequal {S : Set Signature} (cl : Closed S) (e d : Bool)
    (e₀ : (e, e) ∈ S) (e₁ : (!e, !e) ∈ S) (neq : (d, !d) ∈ S) : False := by
  have bad := (cl ((e, e), (e, !d)) ((!e, !e), (!e, !d)) ((d, !d), (false, d))
    ⟨e₀, (equal_signature_iff _ _ _).mpr rfl⟩
    ⟨e₁, (equal_signature_iff _ _ _).mpr rfl⟩
    ⟨neq, (unequal_signature_iff _ _ _).mpr rfl⟩).2
  cases e <;> cases d <;> exact (by decide : ¬ allows _ _) bad

theorem no_two_unequal_and_equal {S : Set Signature} (cl : Closed S) (e d : Bool)
    (d₀ : (d, !d) ∈ S) (d₁ : (!d, d) ∈ S) (eq : (e, e) ∈ S) : False := by
  have hd₁ : allows (!d, d) (!e, !d) := by cases d <;> cases e <;> decide
  have bad := (cl ((d, !d), (!e, d)) ((!d, d), (!e, !d)) ((e, e), (e, false))
    ⟨d₀, (unequal_signature_iff _ _ _).mpr rfl⟩
    ⟨d₁, hd₁⟩
    ⟨eq, (equal_signature_iff _ _ _).mpr rfl⟩).2
  cases e <;> cases d <;> exact (by decide : ¬ allows _ _) bad

/-- Uniform equality and uniform complementation are the only alternatives
to having a constant output under one of the two phases. -/
theorem signature_classification {S : Set Signature} (cl : Closed S) :
    (∀ s ∈ S, s.1 = s.2) ∨ (∀ s ∈ S, s.1 ≠ s.2) ∨
      (∃ a, ∀ s ∈ S, s.1 = a) ∨ (∃ b, ∀ s ∈ S, s.2 = b) := by
  classical
  by_cases equal : ∀ s ∈ S, s.1 = s.2
  · exact Or.inl equal
  by_cases unequal : ∀ s ∈ S, s.1 ≠ s.2
  · exact Or.inr (Or.inl unequal)
  push Not at equal
  push Not at unequal
  obtain ⟨⟨a, b⟩, hD, hdiff⟩ := equal
  obtain ⟨⟨c, f⟩, hE, hsame⟩ := unequal
  change a ≠ b at hdiff
  change c = f at hsame
  subst f
  have eqn : b = !a := by cases a <;> cases b <;> simp_all
  subst b
  have onlyTwo : ∀ x ∈ S, x = (c, c) ∨ x = (a, !a) := by
    intro ⟨u, v⟩ hx
    by_cases same : u = v
    · subst v
      left
      by_cases h : u = c
      · simp [h]
      · have hn : u = !c := by cases u <;> cases c <;> simp_all
        exact (no_two_equal_and_unequal cl c a hE (hn ▸ hx) hD).elim
    · right
      have hv : v = !u := by cases u <;> cases v <;> simp_all
      subst v
      by_cases h : u = a
      · simp [h]
      · have hn : u = !a := by cases u <;> cases a <;> simp_all
        have hd : (!a, a) ∈ S := by simpa [hn] using hx
        exact (no_two_unequal_and_equal cl c a hD hd hE).elim
  by_cases h : a = c
  · refine Or.inr (Or.inr (Or.inl ⟨c, ?_⟩))
    intro x hx
    rcases onlyTwo x hx with rfl | rfl
    · rfl
    · exact h
  · have h' : (!a) = c := by cases a <;> cases c <;> simp_all
    refine Or.inr (Or.inr (Or.inr ⟨c, ?_⟩))
    intro x hx
    rcases onlyTwo x hx with rfl | rfl
    · rfl
    · exact h'

def SignedCopy {I X : Type} (state : X → I → Bool) (g : X → Bool) : Prop :=
  (∃ value, ∀ x, g x = value) ∨
    (∃ i sign, ∀ x, g x = (state x i ^^ sign))

def OnePredecessor {I X : Type} (state : X → I → Bool) (f : X → Bool → Bool) : Prop :=
  (∃ compute : Bool → Bool, ∀ x p, f x p = compute p) ∨
    (∃ (i : I) (compute : Bool → Bool → Bool), ∀ x p, f x p = compute (state x i) p)

private theorem factorCopy {I X : Type} (state : X → I → Bool) (f : X → Bool → Bool)
    (g : X → Bool) (copy : SignedCopy state g) (compute : Bool → Bool → Bool)
    (factor : ∀ x p, f x p = compute (g x) p) : OnePredecessor state f := by
  rcases copy with ⟨value, constant⟩ | ⟨i, sign, signed⟩
  · exact Or.inl ⟨compute value, fun x p => (factor x p).trans (congrArg (fun b => compute b p) (constant x))⟩
  · exact Or.inr ⟨i, fun b => compute (b ^^ sign), fun x p =>
      (factor x p).trans (congrArg (fun b => compute b p) (signed x))⟩

/-- Signed coordinate behavior in both fixed phases and a closed rail relation
force a single predecessor independent of the phase. -/
theorem one_predecessor {I X : Type} (state : X → I → Bool) (f : X → Bool → Bool)
    (copyZero : SignedCopy state (fun x => f x false))
    (copyOne : SignedCopy state (fun x => f x true))
    (cl : Closed (Set.range fun x => (f x false, f x true))) :
    OnePredecessor state f := by
  rcases signature_classification cl with equal | unequal | ⟨v, constZero⟩ | ⟨v, constOne⟩
  · apply factorCopy state f (fun x => f x false) copyZero (fun b _ => b)
    intro x p
    cases p
    · rfl
    · exact (equal _ (Set.mem_range_self x)).symm
  · apply factorCopy state f (fun x => f x false) copyZero (fun b p => b ^^ p)
    intro x p
    cases p
    · simp
    · have h : f x false ≠ f x true := unequal _ (Set.mem_range_self x)
      cases hz : f x false <;> cases ho : f x true <;> simp_all
  · apply factorCopy state f (fun x => f x true) copyOne (fun b p => if p then b else v)
    intro x p
    cases p
    · exact constZero _ (Set.mem_range_self x)
    · rfl
  · apply factorCopy state f (fun x => f x false) copyZero (fun b p => if p then v else b)
    intro x p
    cases p
    · rfl
    · exact constOne _ (Set.mem_range_self x)

structure TwoPairWord where
  state : Bool
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def phaseOne (x : TwoPairWord) : Bool := x.a ^^ x.b

def phaseTwo (x : TwoPairWord) : Bool := x.c ^^ x.d

def TwoPairWord.majority (x y z : TwoPairWord) : TwoPairWord :=
  ⟨majorityBit x.state y.state z.state, majorityBit x.a y.a z.a,
    majorityBit x.b y.b z.b, majorityBit x.c y.c z.c, majorityBit x.d y.d z.d⟩

def andShift (x : TwoPairWord) : Bool := x.state ^^ (phaseOne x && phaseTwo x)

private theorem mateValue (x : TwoPairWord) : x.b = (x.a ^^ phaseOne x) := by
  cases ha : x.a <;> cases hb : x.b <;> simp [phaseOne, ha, hb]

/-- A single Boolean state cannot be toggled by the conjunction of two
independent phases when the next state is represented by the first rail. -/
theorem no_reversible_and_shift (S : Set TwoPairWord)
    (closed : ∀ x y z, x ∈ S → y ∈ S → z ∈ S → x.majority y z ∈ S)
    (valid : ∀ x ∈ S, x.a = andShift x)
    (total : ∀ s p q, ∃ x ∈ S, x.state = s ∧ phaseOne x = p ∧ phaseTwo x = q) :
    False := by
  obtain ⟨x, hx, sx, px, qx⟩ := total false true false
  obtain ⟨y, hy, sy, py, qy⟩ := total false true true
  obtain ⟨z, hz, sz, pz, qz⟩ := total true false false
  have ax : x.a = false := by simpa [andShift, sx, px, qx] using valid x hx
  have ay : y.a = true := by simpa [andShift, sy, py, qy] using valid y hy
  have az : z.a = true := by simpa [andShift, sz, pz, qz] using valid z hz
  have bx : x.b = true := by simpa [ax, px] using mateValue x
  have by' : y.b = false := by simpa [ay, py] using mateValue y
  have bz : z.b = true := by simpa [az, pz] using mateValue z
  have bad := valid (x.majority y z) (closed x y z hx hy hz)
  simp [andShift, phaseOne, TwoPairWord.majority, majorityBit,
    sx, sy, ax, ay, az, bx, by', bz] at bad

end OnePhaseStage

#print axioms OnePhaseStage.signature_classification
#print axioms OnePhaseStage.one_predecessor
#print axioms OnePhaseStage.no_reversible_and_shift
