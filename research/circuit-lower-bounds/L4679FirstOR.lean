import PEqualNP.Defs

namespace PEqualNP.Research.L4679FirstOR

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def extend (s : List Nat) (x : List Bool) : List Bool :=
  x ++ [s.any fun i => x.getD i false]

def prefixOR (C : Circuit) (s : List Nat) : Circuit :=
  ⟨⟨.or, s⟩ :: C.gates, C.output⟩

theorem prefix_size (C : Circuit) (s : List Nat) : (prefixOR C s).size = C.size + 1 := rfl

theorem prefix_output (C : Circuit) (s : List Nat) : (prefixOR C s).output = C.output := rfl

theorem prefix_gate_succ (C : Circuit) (s : List Nat) (j : Nat) :
    gateAt (prefixOR C s) (j + 1) = gateAt C j := rfl

/-- The prefixed gate supplies exactly the extra input. All wire values keep their indices. -/
theorem prefix_wires (C : Circuit) (s : List Nat) (x : List Bool) :
    (prefixOR C s).wires x = C.wires (extend s x) := by
  simp [prefixOR, Circuit.wires, extend, GateOp.eval, List.any_map]

theorem prefix_eval (C : Circuit) (s : List Nat) (x : List Bool) :
    (prefixOR C s).eval x = C.eval (extend s x) := by
  simp only [Circuit.eval, prefix_wires, prefix_output]

theorem prefix_monotone_iff (C : Circuit) (s : List Nat) :
    Monotone2 (prefixOR C s) ↔ s.length ≤ 2 ∧ Monotone2 C := by
  constructor
  · intro h
    refine ⟨(h ⟨.or, s⟩ (List.mem_cons_self ..)).2, ?_⟩
    exact fun g hg => h g (List.mem_cons_of_mem _ hg)
  · rintro ⟨hs, h⟩ g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨by simp, hs⟩
    · exact h g hg

theorem prefix_readsBack_iff {n : Nat} (C : Circuit) (s : List Nat) :
    ReadsBack n (prefixOR C s) ↔ (∀ w ∈ s, w < n) ∧ ReadsBack (n + 1) C := by
  constructor
  · intro h
    constructor
    · intro w hw
      have e := h 0 (by simp [prefixOR]) w hw
      simpa using e
    · intro j hj w hw
      have hj' : j + 1 < (prefixOR C s).gates.length := by
        simp only [prefixOR, List.length_cons]
        omega
      have e := h (j + 1) hj' w (by simpa only [prefix_gate_succ] using hw)
      omega
  · rintro ⟨hs, h⟩ j hj w hw
    cases j with
    | zero => simpa using hs w hw
    | succ j =>
      have hj' : j < C.gates.length := by
        simp only [prefixOR, List.length_cons] at hj
        omega
      have e := h j hj' w (by simpa only [prefix_gate_succ] using hw)
      omega

def DeskOrder (C : Circuit) : Prop :=
  ∀ j : Fin C.gates.length, ∀ w ∈ (C.gates.get j).inputs, w < 27 + j.val

theorem deskOrder_iff (C : Circuit) : DeskOrder C ↔ ReadsBack 27 C := by
  constructor
  · intro h j hj w hw
    have g : gateAt C j = C.gates.get ⟨j, hj⟩ := List.getD_eq_getElem _ _ hj
    rw [g] at hw
    exact h ⟨j, hj⟩ w hw
  · intro h j w hw
    have g : gateAt C j.val = C.gates.get j := List.getD_eq_getElem _ _ j.isLt
    exact h j.val j.isLt w (g.symm ▸ hw)

def differences : Finset (Fin 13) := {0, 1, 3, 9}

def incidentInput (p l : Fin 13) : List Bool :=
  (List.ofFn fun i : Fin 13 => decide (i = p)) ++
  List.ofFn fun i : Fin 13 => decide (i = l)

def quadrangleInput (Q : Finset (Fin 13)) : List Bool :=
  (List.ofFn fun i : Fin 13 => decide (i ∈ Q)) ++
  List.ofFn fun i : Fin 13 => decide (∀ p ∈ Q, p - i ∉ differences)

def Passes (eval : List Bool → Bool) : Prop :=
  (∀ p l : Fin 13, p - l ∈ differences → eval (incidentInput p l) = true) ∧
  ∀ Q : Finset (Fin 13), Q.card = 4 →
    (∀ l : Fin 13, {p ∈ Q | p - l ∈ differences}.card ≤ 2) →
    eval (quadrangleInput Q) = false

theorem prefix_tests_iff (C : Circuit) (s : List Nat) :
    Passes (prefixOR C s).eval ↔ Passes (fun x => C.eval (extend s x)) := by
  have e : (prefixOR C s).eval = fun x => C.eval (extend s x) := funext (prefix_eval C s)
  rw [e]

def choices : List (List Nat) :=
  [[], [0], [13], [0, 1], [0, 2], [0, 13], [0, 14], [0, 15], [0, 17], [0, 20],
    [13, 14], [13, 15]]

theorem choices_shape {s : List Nat} (hs : s ∈ choices) :
    s.length ≤ 2 ∧ ∀ w ∈ s, w < 26 := by
  simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

def DeskPositive : Prop :=
  ∀ (C : Circuit) (s : List Nat), s ∈ choices → Monotone2 C → DeskOrder C →
    Passes (fun x => C.eval (extend s x)) → 63 ≤ C.size

def OrdinaryWitness : Prop :=
  ∃ (D : Circuit) (s : List Nat), s ∈ choices ∧ D.gates.head? = some ⟨.or, s⟩ ∧
    Monotone2 D ∧ ReadsBack 26 D ∧ Passes D.eval ∧ D.size ≤ 63

theorem prefix_eq_of_head {D : Circuit} {s : List Nat}
    (h : D.gates.head? = some ⟨.or, s⟩) :
    prefixOR ⟨D.gates.tail, D.output⟩ s = D := by
  cases D with
  | mk gs out =>
    cases gs with
    | nil => simp at h
    | cons g gs =>
      change some g = some ⟨.or, s⟩ at h
      cases Option.some.inj h
      rfl

theorem desk_not_iff : ¬ DeskPositive ↔ OrdinaryWitness := by
  classical
  constructor
  · intro h
    unfold DeskPositive at h
    push Not at h
    obtain ⟨C, s, hs, mono, ordered, passes, smaller⟩ := h
    obtain ⟨arity, raw⟩ := choices_shape hs
    refine ⟨prefixOR C s, s, hs, rfl, (prefix_monotone_iff C s).mpr ⟨arity, mono⟩,
      (prefix_readsBack_iff C s).mpr ⟨raw, (deskOrder_iff C).mp ordered⟩,
      (prefix_tests_iff C s).mpr passes, ?_⟩
    rw [prefix_size]
    omega
  · rintro ⟨D, s, hs, head, mono, order, passes, short⟩ h
    let C : Circuit := ⟨D.gates.tail, D.output⟩
    have he : prefixOR C s = D := prefix_eq_of_head head
    have hmono := (prefix_monotone_iff C s).mp (he.symm ▸ mono)
    have horder := (prefix_readsBack_iff C s).mp (he.symm ▸ order)
    have hpasses := (prefix_tests_iff C s).mp (he.symm ▸ passes)
    have lower := h C s hs hmono.2 ((deskOrder_iff C).mpr horder.2) hpasses
    rw [← he, prefix_size] at short
    omega

/-- This equivalence uses the literal Desk statement of the refute card. -/
theorem exact_card_iff : (¬ (have x1 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))}; have x2 : (List Bool → Bool) → Prop := fun (x2 : List Bool → Bool) => (∀ (x3 x4 : Fin (13 : ℕ)), x3 - x4 ∈ x1 → x2 ((List.ofFn fun (x6 : Fin (13 : ℕ)) => Decidable.decide (x6 = x3)) ++ List.ofFn fun (x6 : Fin (13 : ℕ)) => Decidable.decide (x6 = x4)) = Bool.true) ∧ ∀ (x3 : Finset (Fin (13 : ℕ))), x3.card = (4 : ℕ) → (∀ (x5 : Fin (13 : ℕ)), {x6 ∈ x3 | x6 - x5 ∈ x1}.card ≤ (2 : ℕ)) → x2 ((List.ofFn fun (x6 : Fin (13 : ℕ)) => Decidable.decide (x6 ∈ x3)) ++ List.ofFn fun (x6 : Fin (13 : ℕ)) => Decidable.decide (∀ x7 ∈ x3, x7 - x6 ∉ x1)) = Bool.false; have x3 : PEqualNP.CircuitLowerBounds.Circuit → List ℕ → Prop := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 : List ℕ) => x2 fun (x5 : List Bool) => x3.eval (x5 ++ [x4.any fun (x6 : ℕ) => x5.getD x6 Bool.false]); have x4 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x4 : PEqualNP.CircuitLowerBounds.Circuit) => ∀ (x5 : Fin x4.gates.length), ∀ x6 ∈ (x4.gates.get x5).inputs, x6 < (27 : ℕ) + ↑x5; have x5 : List (List ℕ) := [[], [(0 : ℕ)], [(13 : ℕ)], [(0 : ℕ), (1 : ℕ)], [(0 : ℕ), (2 : ℕ)], [(0 : ℕ), (13 : ℕ)], [(0 : ℕ), (14 : ℕ)], [(0 : ℕ), (15 : ℕ)], [(0 : ℕ), (17 : ℕ)], [(0 : ℕ), (20 : ℕ)], [(13 : ℕ), (14 : ℕ)], [(13 : ℕ), (15 : ℕ)]]; ∀ (x6 : PEqualNP.CircuitLowerBounds.Circuit), ∀ x7 ∈ x5, PEqualNP.MetaComplexity.Monotone2 x6 → x4 x6 → x3 x6 x7 → (63 : ℕ) ≤ x6.size)) ↔ OrdinaryWitness := by
  change (¬ DeskPositive) ↔ OrdinaryWitness
  exact desk_not_iff

end PEqualNP.Research.L4679FirstOR
