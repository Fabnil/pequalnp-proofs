import Mathlib

namespace QuadraticModelCells

variable {I J : Type}

abbrev Orientation (I J : Type) := (I → Bool) × (J → Bool) × (I → Bool)

def privateRoot (a u v : Bool) : Bool := (a ^^ u) && v

def RawFiber (x : I → J → Bool) (u v : I → Bool) (g : Orientation I J) : Prop :=
  (∀ i j, i ≠ j → (g.1 i || g.1 j) = true) ∧
  (∀ i j, (g.1 i || (g.2.1 j ^^ x i j)) = true) ∧
  (∀ i, let a' := g.1 i ^^ u i
        let h := g.2.2 i
        let k := h ^^ v i
        ((a' || !h) && (!a' || !k)) = true)

def Core (x : I → J → Bool) (a : I → Bool) (b : J → Bool) : Prop :=
  (∀ i j, a i = false → a j = false → i = j) ∧
  (∀ i j, a i = false → b j = !x i j)

theorem private_root_iff (a u v h : Bool) :
    (((a ^^ u) || !h) && (!(a ^^ u) || !(h ^^ v))) = true ↔
      h = privateRoot a u v := by
  cases a <;> cases u <;> cases v <;> cases h <;> decide

private theorem edge_iff (a b x : Bool) :
    (a || (b ^^ x)) = true ↔ (a = false → b = !x) := by
  cases a <;> cases b <;> cases x <;> decide

theorem rawFiber_iff (x : I → J → Bool) (u v : I → Bool) (g : Orientation I J) :
    RawFiber x u v g ↔ Core x g.1 g.2.1 ∧
      g.2.2 = fun i => privateRoot (g.1 i) (u i) (v i) := by
  classical
  have rows : (∀ i j, i ≠ j → (g.1 i || g.1 j) = true) ↔
      (∀ i j, g.1 i = false → g.1 j = false → i = j) := by
    constructor
    · intro f i j hi hj
      by_contra hn
      simpa [hi, hj] using f i j hn
    · intro f i j hn
      cases hi : g.1 i <;> cases hj : g.1 j <;> simp
      exact (hn (f i j hi hj)).elim
  simp only [RawFiber, Core, rows, edge_iff, private_root_iff, funext_iff, and_assoc]

variable [DecidableEq I]

def singleRow (i : I) (j : I) : Bool := decide (j ≠ i)

theorem singleRow_false_iff (i j : I) : singleRow i j = false ↔ j = i := by
  simp [singleRow]

def rowOf : (J → Bool) ⊕ I → I → Bool
  | .inl _ => fun _ => true
  | .inr i => singleRow i

def columnOf (x : I → J → Bool) : (J → Bool) ⊕ I → J → Bool
  | .inl b => b
  | .inr i => fun j => !x i j

def assignment (x : I → J → Bool) (u v : I → Bool) (s : (J → Bool) ⊕ I) :
    Orientation I J :=
  (rowOf s, columnOf x s, fun i => privateRoot (rowOf s i) (u i) (v i))

theorem assigned_model (x : I → J → Bool) (u v : I → Bool) (s : (J → Bool) ⊕ I) :
    RawFiber x u v (assignment x u v s) := by
  refine (rawFiber_iff x u v _).mpr ⟨?_, rfl⟩
  cases s with
  | inl b => simp [Core, assignment, rowOf]
  | inr i =>
    change Core x (singleRow i) (fun j => !x i j)
    constructor
    · intro j k hj hk
      exact ((singleRow_false_iff i j).mp hj).trans ((singleRow_false_iff i k).mp hk).symm
    · intro j k hj
      rw [(singleRow_false_iff i j).mp hj]

noncomputable def modelsEquiv (x : I → J → Bool) (u v : I → Bool) :
    ((J → Bool) ⊕ I) ≃ {g : Orientation I J // RawFiber x u v g} := by
  classical
  let enc : (J → Bool) ⊕ I → {g : Orientation I J // RawFiber x u v g} :=
    fun s => ⟨assignment x u v s, assigned_model x u v s⟩
  apply Equiv.ofBijective enc
  constructor
  · intro s t h
    have ha := congrArg (fun g : {g : Orientation I J // RawFiber x u v g} => g.1.1) h
    have hb := congrArg (fun g : {g : Orientation I J // RawFiber x u v g} => g.1.2.1) h
    change rowOf s = rowOf t at ha
    change columnOf x s = columnOf x t at hb
    cases s with
    | inl b =>
      cases t with
      | inl b' => simpa [columnOf] using hb
      | inr i => simpa [rowOf, singleRow] using congrFun ha i
    | inr i =>
      cases t with
      | inl b => simpa [rowOf, singleRow] using congrFun ha i
      | inr j =>
        have hj : singleRow j i = false := by simpa [rowOf, singleRow] using (congrFun ha i).symm
        exact congrArg Sum.inr ((singleRow_false_iff j i).mp hj)
  · intro g
    obtain ⟨core, eqh⟩ := (rawFiber_iff x u v g.1).mp g.2
    by_cases hasZero : ∃ i, g.1.1 i = false
    · obtain ⟨i, hi⟩ := hasZero
      have row_eq : g.1.1 = singleRow i := by
        funext j
        by_cases hji : j = i
        · subst j
          simpa [singleRow] using hi
        · have hnj : g.1.1 j ≠ false := fun hf => hji (core.1 j i hf hi)
          simpa [singleRow, hji] using Bool.eq_true_of_not_eq_false hnj
      have col_eq : g.1.2.1 = fun j => !x i j := funext fun j => core.2 i j hi
      refine ⟨Sum.inr i, Subtype.ext ?_⟩
      change (singleRow i, (fun j => !x i j), fun j => privateRoot (singleRow i j) (u j) (v j)) = g.1
      rw [← row_eq, ← col_eq, ← eqh]
    · have row_eq : g.1.1 = fun _ => true := by
        funext j
        exact Bool.eq_true_of_not_eq_false (fun h => hasZero ⟨j, h⟩)
      refine ⟨Sum.inl g.1.2.1, Subtype.ext ?_⟩
      change ((fun _ => true), g.1.2.1, fun j => privateRoot true (u j) (v j)) = g.1
      have eqh' := eqh
      rw [row_eq] at eqh'
      rw [← row_eq, ← eqh']

theorem exact_cardinality [Fintype I] [Fintype J]
    (x : I → J → Bool) (u v : I → Bool) :
    Nat.card {g : Orientation I J // RawFiber x u v g} =
      2 ^ Fintype.card J + Fintype.card I := by
  rw [← Nat.card_congr (modelsEquiv x u v)]
  classical
  simp [Nat.card_eq_fintype_card]

theorem selector_correct (x : I → J → Bool) (u v : I → Bool) :
    RawFiber x u v (fun _ => true, fun _ => true, fun i => (!u i) && v i) := by
  simpa [assignment, rowOf, columnOf, privateRoot] using
    assigned_model x u v (Sum.inl fun _ => true)

theorem model_lists_recover_matrix (x y : I → J → Bool) (u v u' v' : I → Bool)
    (same : ∀ g, RawFiber x u v g ↔ RawFiber y u' v' g) : x = y := by
  funext i j
  have prop := (same (assignment x u v (Sum.inr i))).mp (assigned_model x u v (Sum.inr i))
  have core := ((rawFiber_iff y u' v' _).mp prop).1
  have eq := core.2 i j ((singleRow_false_iff i i).mpr rfl)
  change (!x i j) = !y i j at eq
  exact Bool.not_injective eq

omit [DecidableEq I] in
/-- Affine private outputs satisfy this rectangular identity. No valid selector
can satisfy it, even with arbitrary row and column output functions. -/
theorem no_affine_private_selector [Nontrivial I] (x : I → J → Bool)
    (s : (I → Bool) → (I → Bool) → Orientation I J)
    (valid : ∀ u v, RawFiber x u v (s u v))
    (rectangular : ∀ i u u' v v',
      ((s u v).2.2 i ^^ (s u v').2.2 i) = ((s u' v).2.2 i ^^ (s u' v').2.2 i)) :
    False := by
  let zero : I → Bool := fun _ => false
  let one : I → Bool := fun _ => true
  let u : I → Bool := (s zero one).2.2
  have hZero (w : I → Bool) (i : I) : (s w zero).2.2 i = false := by
    have h := congrFun ((rawFiber_iff x w zero _).mp (valid w zero)).2 i
    simpa [privateRoot, zero] using h
  have allFalse (i : I) : (s u one).1 i = false := by
    have h := rectangular i u zero one zero
    have same : (s u one).2.2 i = u i := by
      simpa [hZero, u] using h
    have h' := congrFun ((rawFiber_iff x u one _).mp (valid u one)).2 i
    have eq : u i = ((s u one).1 i ^^ u i) := by
      simpa [same, privateRoot, one] using h'
    have aux (a b : Bool) : b = (a ^^ b) → a = false := by
      cases a <;> cases b <;> decide
    exact aux _ _ eq
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  exact hij (((rawFiber_iff x u one _).mp (valid u one)).1.1 i j (allFalse i) (allFalse j))

end QuadraticModelCells

#print axioms QuadraticModelCells.exact_cardinality
#print axioms QuadraticModelCells.selector_correct
#print axioms QuadraticModelCells.model_lists_recover_matrix
#print axioms QuadraticModelCells.no_affine_private_selector
