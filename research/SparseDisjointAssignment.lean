import DisjointAffineCompression

/-!
# A sparse 3DM family for the disjoint-support maximum-gate lower bound

Use the accepted large-girth switch of L-meta-61145 on rows indexed by
pairs `(i,j)`, with labels `(i,j,i)`. The row-permutation argument is
adapted from `WeightedHighGirthTriples.lean`. Here the objective is an
additive binary weight rather than a polynomial. Each assignment entry
is read at its designated triple. All unmarked weights are zero. The
selected marked triples of a perfect cover give exactly its permutation
and the score is preserved cover by cover.

Injective input specialization preserves the maximum count and
disjointness of positive affine supports. It therefore transfers the
lower bound for assignment to the fixed degree-three boards. For
`n = 512*t`, fixed incidence girth parameter `h` gives at most
`(48*2^h+1)*n^2` triples. Parameter `log2 n` gives at most `49*n^3`
triples. The allowed additive error in both families is `15*n/8192`.
-/

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit Gate MaxOnly child child_lt eval)

variable {V U : Type} {s : ℕ}

private noncomputable def specializeAffineGate (σ : V → ℝ ⊕ U) {j : ℕ} : Gate V j → Gate U j
  | .input i => match σ i with
    | .inl c => .affine c (fun _ => 0) (fun _ => le_rfl)
    | .inr u => .input u
  | .affine bias a nn => .affine bias a nn
  | .nonlinear f mono l r => .nonlinear f mono l r

/-- Fix some raw coordinates to real constants and rename the others. -/
noncomputable def specializeAffine (C : Circuit V s) (σ : V → ℝ ⊕ U) : Circuit U s where
  gates g := specializeAffineGate σ (C.gates g)
  output := C.output

private theorem specializeAffine_gate (C : Circuit V s) (σ : V → ℝ ⊕ U) (g : Fin s) :
    (specializeAffine C σ).gates g = specializeAffineGate σ (C.gates g) := rfl

@[simp] theorem specializeAffine_output (C : Circuit V s) (σ : V → ℝ ⊕ U) :
    (specializeAffine C σ).output = C.output := rfl

theorem specializeAffine_eval (C : Circuit V s) (σ : V → ℝ ⊕ U) (w : U → ℝ) (g : Fin s) :
    eval (specializeAffine C σ) w g = eval C (fun i => (σ i).elim id w) g := by
  conv_lhs => rw [eval]
  conv_rhs => rw [eval]
  cases gate : C.gates g with
  | input i =>
    cases wire : σ i <;> simp [specializeAffine_gate, specializeAffineGate, gate, wire]
  | affine bias a nn =>
    simp only [specializeAffine_gate, specializeAffineGate, gate]
    apply congrArg (fun z : ℝ => bias + z)
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun z : ℝ => a j * z) (specializeAffine_eval C σ w (child g j))
  | nonlinear f mono l r =>
    simp only [specializeAffine_gate, specializeAffineGate, gate]
    rw [specializeAffine_eval C σ w (child g l), specializeAffine_eval C σ w (child g r)]
termination_by g.val
decreasing_by all_goals exact child_lt _ _

theorem specializeAffine_maxOnly (C : Circuit V s) (σ : V → ℝ ⊕ U) (maxOnly : MaxOnly C) :
    MaxOnly (specializeAffine C σ) := by
  intro g f mono l r gate z
  cases source : C.gates g with
  | input i =>
    cases wire : σ i <;> simp [specializeAffine_gate, specializeAffineGate, source, wire] at gate
  | affine bias a nn => simp [specializeAffine_gate, specializeAffineGate, source] at gate
  | nonlinear f₀ mono₀ l₀ r₀ =>
    have shape : (Gate.nonlinear (V := U) f₀ mono₀ l₀ r₀) = .nonlinear f mono l r := by
      simpa only [specializeAffine_gate, specializeAffineGate, source] using gate
    have functionEq := (Gate.nonlinear.inj shape).1
    simpa only [functionEq] using maxOnly g f₀ mono₀ l₀ r₀ source z

theorem specializeAffine_nonlinearGates (C : Circuit V s) (σ : V → ℝ ⊕ U) :
    (specializeAffine C σ).nonlinearGates = C.nonlinearGates := by
  ext g
  simp only [Circuit.mem_nonlinearGates, Circuit.isNonlinear]
  cases gate : C.gates g with
  | input i =>
    cases wire : σ i <;> simp [specializeAffine_gate, specializeAffineGate, gate, wire]
  | affine bias a nn => simp [specializeAffine_gate, specializeAffineGate, gate]
  | nonlinear f mono l r => simp [specializeAffine_gate, specializeAffineGate, gate]

theorem specializeAffine_rawSupport (C : Circuit V s) (σ : V → ℝ ⊕ U) (g : Fin s) :
    rawVariableSupport (specializeAffine C σ) g = {u | ∃ v ∈ rawVariableSupport C g, σ v = .inr u} := by
  ext u
  conv_lhs => rw [rawVariableSupport]
  conv_rhs => rw [rawVariableSupport]
  cases gate : C.gates g with
  | input i =>
    cases wire : σ i <;> simp [specializeAffine_gate, specializeAffineGate, gate, wire, eq_comm]
  | affine bias a nn =>
    simp only [specializeAffine_gate, specializeAffineGate, gate, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, active, member⟩
      rw [specializeAffine_rawSupport C σ (child g j)] at member
      obtain ⟨v, hit, wire⟩ := member
      exact ⟨v, ⟨j, active, hit⟩, wire⟩
    · rintro ⟨v, ⟨j, active, hit⟩, wire⟩
      refine ⟨j, active, ?_⟩
      rw [specializeAffine_rawSupport C σ (child g j)]
      exact ⟨v, hit, wire⟩
  | nonlinear f mono l r =>
    simp only [specializeAffine_gate, specializeAffineGate, gate, Set.mem_ofPred_eq, Set.mem_union]
    rw [specializeAffine_rawSupport C σ (child g l), specializeAffine_rawSupport C σ (child g r)]
    constructor
    · rintro (⟨v, hit, wire⟩ | ⟨v, hit, wire⟩)
      · exact ⟨v, Or.inl hit, wire⟩
      · exact ⟨v, Or.inr hit, wire⟩
    · rintro ⟨v, hit | hit, wire⟩
      · exact Or.inl ⟨v, hit, wire⟩
      · exact Or.inr ⟨v, hit, wire⟩
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- Distinct variable wires remain distinct, so disjoint affine supports survive. -/
theorem specializeAffine_disjoint (C : Circuit V s) (σ : V → ℝ ⊕ U) (disjoint : RawAffineDisjoint C)
    (injective : ∀ v v' u, σ v = .inr u → σ v' = .inr u → v = v') :
    RawAffineDisjoint (specializeAffine C σ) := by
  intro g bias a nn gate i j different ai aj
  cases source : C.gates g with
  | input v =>
    cases wire : σ v with
    | inl c =>
      have shape : (Gate.affine (V := U) c (fun _ : Fin g.val => 0) (fun _ => le_rfl)) =
          .affine bias a nn := by
        simpa only [specializeAffine_gate, specializeAffineGate, source, wire] using gate
      have zero := (Gate.affine.inj shape).2
      rw [← zero] at ai
      exact (lt_irrefl _ ai).elim
    | inr u => simp [specializeAffine_gate, specializeAffineGate, source, wire] at gate
  | affine b a₀ nn₀ =>
    have shape : (Gate.affine (V := U) b a₀ nn₀) = .affine bias a nn := by
      simpa only [specializeAffine_gate, specializeAffineGate, source] using gate
    obtain ⟨rfl, rfl⟩ := Gate.affine.inj shape
    have apart := Set.disjoint_left.mp (disjoint g b a₀ nn₀ source i j different ai aj)
    rw [specializeAffine_rawSupport C σ (child g i), specializeAffine_rawSupport C σ (child g j)]
    refine Set.disjoint_left.mpr ?_
    intro u left right
    obtain ⟨v, hit, wire⟩ := left
    obtain ⟨v', hit', wire'⟩ := right
    have same := injective v v' u wire wire'
    exact apart hit (same.symm ▸ hit')
  | nonlinear f mono l r => simp [specializeAffine_gate, specializeAffineGate, source] at gate

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.SparseAssignment

open PEqualNP.Outside.L_meta_61145 (Menu Old)
open scoped BigOperators

def pairAt (n : Nat) : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm

def permRows (n : Nat) (r : Fin (n*n)) (i : Fin 3) : Fin n :=
  if i = 1 then (pairAt n r).2 else (pairAt n r).1

def fullMenu (n : Nat) : Menu n := fun _ => Finset.univ

theorem permRows_injective (n : Nat) : Function.Injective (permRows n) := by
  intro r u eq
  apply (pairAt n).injective
  apply Prod.ext
  · simpa [permRows] using congrFun eq (0 : Fin 3)
  · simpa [permRows] using congrFun eq (1 : Fin 3)

private theorem row_unique {n : Nat} {R : Finset (Fin (n*n))}
    (old : Old (permRows n) (fullMenu n) R) (b : Fin 3) (i : Fin n) :
    ∃! r, r ∈ R ∧ permRows n r b = i := by
  have one : (R.filter (fun r => permRows n r b = i)).card = 1 := by
    simpa [fullMenu] using old b i
  simpa only [Finset.mem_filter] using Finset.card_eq_one_iff_existsUnique.mp one

private noncomputable def sourceRow {n : Nat} {R : Finset (Fin (n*n))}
    (old : Old (permRows n) (fullMenu n) R) (i : Fin n) : Fin (n*n) :=
  Classical.choose (row_unique old 0 i).exists

private theorem source_spec {n : Nat} {R : Finset (Fin (n*n))}
    (old : Old (permRows n) (fullMenu n) R) (i : Fin n) :
    sourceRow old i ∈ R ∧ (pairAt n (sourceRow old i)).1 = i := by
  have h := Classical.choose_spec (row_unique old 0 i).exists
  simpa [sourceRow,permRows] using h

private theorem source_eq {n : Nat} {R : Finset (Fin (n*n))}
    (old : Old (permRows n) (fullMenu n) R) {r : Fin (n*n)} (hr : r ∈ R) :
    sourceRow old (pairAt n r).1 = r := by
  let i := (pairAt n r).1
  apply (row_unique old 0 i).unique
  · simpa [permRows] using source_spec old i
  · exact ⟨hr,by simp [permRows,i]⟩

private noncomputable def permOfRows {n : Nat} {R : Finset (Fin (n*n))}
    (old : Old (permRows n) (fullMenu n) R) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => (pairAt n (sourceRow old i)).2) (by
    constructor
    · intro i j same
      have eq : sourceRow old i = sourceRow old j := (row_unique old 1
        (pairAt n (sourceRow old j)).2).unique
        ⟨(source_spec old i).1,by simpa [permRows] using same⟩
        ⟨(source_spec old j).1,by simp [permRows]⟩
      exact ((source_spec old i).2.symm.trans (congrArg (fun r => (pairAt n r).1) eq)).trans
        (source_spec old j).2
    · intro j
      obtain ⟨r,⟨hr,hj⟩,_⟩ := row_unique old 1 j
      refine ⟨(pairAt n r).1,?_⟩
      change (pairAt n (sourceRow old (pairAt n r).1)).2 = j
      rw [source_eq old hr]
      simpa [permRows] using hj)

private theorem mem_iff_pair {n : Nat} {R : Finset (Fin (n*n))}
    (old : Old (permRows n) (fullMenu n) R) (r : Fin (n*n)) :
    r ∈ R ↔ (pairAt n r).2 = permOfRows old (pairAt n r).1 := by
  change r ∈ R ↔ (pairAt n r).2 = (pairAt n (sourceRow old (pairAt n r).1)).2
  constructor
  · intro hr
    rw [source_eq old hr]
  · intro h
    have spec := source_spec old (pairAt n r).1
    have eq : r = sourceRow old (pairAt n r).1 :=
      (pairAt n).injective (Prod.ext spec.2.symm h)
    exact eq.symm ▸ spec.1

private def rowIndex (n : Nat) (σ : Equiv.Perm (Fin n)) : Fin n ↪ Fin (n*n) :=
  ⟨fun i => (pairAt n).symm (i,σ i),
    fun _ _ eq => congrArg Prod.fst ((pairAt n).symm.injective eq)⟩

@[simp] private theorem pairAt_rowIndex (n : Nat) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    pairAt n (rowIndex n σ i) = (i,σ i) :=
  (pairAt n).apply_symm_apply _

def rowsOfPerm (n : Nat) (σ : Equiv.Perm (Fin n)) : Finset (Fin (n*n)) :=
  Finset.univ.map (rowIndex n σ)

theorem mem_rowsOfPerm (n : Nat) (σ : Equiv.Perm (Fin n)) (r : Fin (n*n)) :
    r ∈ rowsOfPerm n σ ↔ (pairAt n r).2 = σ (pairAt n r).1 := by
  unfold rowsOfPerm
  constructor
  · intro mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp mem
    simp
  · intro eq
    refine Finset.mem_map.mpr ⟨(pairAt n r).1,Finset.mem_univ _,?_⟩
    apply (pairAt n).injective
    rw [pairAt_rowIndex,← eq]

theorem rowsOfPerm_old (n : Nat) (σ : Equiv.Perm (Fin n)) :
    Old (permRows n) (fullMenu n) (rowsOfPerm n σ) := by
  intro b j
  simp only [fullMenu,Finset.mem_univ,ite_true]
  rw [Finset.card_eq_one_iff_existsUnique]
  let i := if b = 1 then σ.symm j else j
  refine ⟨rowIndex n σ i,?_ ,?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    by_cases hb : b = 1 <;> simp [permRows,i,hb]
  · intro r hr
    obtain ⟨mem,coord⟩ := Finset.mem_filter.mp hr
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp mem
    apply congrArg (rowIndex n σ)
    by_cases hb : b = 1
    · have e : σ a = j := by simpa [permRows,hb] using coord
      simpa [i,hb] using congrArg σ.symm e
    · simpa [permRows,i,hb] using coord

noncomputable def perm_row_equiv (n : Nat) :
    {R : Finset (Fin (n*n)) // Old (permRows n) (fullMenu n) R} ≃ Equiv.Perm (Fin n) where
  toFun R := permOfRows R.property
  invFun σ := ⟨rowsOfPerm n σ,rowsOfPerm_old n σ⟩
  left_inv := by
    rintro ⟨R,old⟩
    apply Subtype.ext
    ext r
    exact (mem_rowsOfPerm n (permOfRows old) r).trans (mem_iff_pair old r).symm
  right_inv := by
    intro σ
    apply Equiv.ext
    intro i
    have mem : rowIndex n σ i ∈ rowsOfPerm n σ :=
      Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have e := (mem_iff_pair (rowsOfPerm_old n σ) (rowIndex n σ i)).mp mem
    simpa using e.symm

@[simp] theorem perm_row_equiv_symm_val (n : Nat) (σ : Equiv.Perm (Fin n)) :
    ((perm_row_equiv n).symm σ).val = rowsOfPerm n σ := rfl

theorem perm_weight {n : Nat} {A : Type*} [CommMonoid A] (w : Fin n × Fin n → A)
    (R : Finset (Fin (n*n))) (old : Old (permRows n) (fullMenu n) R) :
    (∏ r ∈ R, w (pairAt n r)) = ∏ i, w (i,perm_row_equiv n ⟨R,old⟩ i) := by
  let σ := perm_row_equiv n ⟨R,old⟩
  have eq : rowsOfPerm n σ = R := congrArg Subtype.val ((perm_row_equiv n).left_inv ⟨R,old⟩)
  change (∏ r ∈ R, w (pairAt n r)) = ∏ i, w (i,σ i)
  rw [← eq,rowsOfPerm,Finset.prod_map]
  simp

end PEqualNP.ResolutionCover.SparseAssignment

namespace PEqualNP.ResolutionCover.SparseAssignment

open PEqualNP.Outside.L_meta_61145

variable {h s : ℕ}

noncomputable def assignmentBoard (hs : 0 < s) (K : Switch h s) (n : ℕ) : Finset Triple :=
  boardOf (encodeEmb (E := permRows n) hs K)

abbrev AssignmentCover (hs : 0 < s) (K : Switch h s) (n : ℕ) :=
  {W : Finset Triple // W ⊆ assignmentBoard hs K n ∧ BoardValid (3*s*(n*n)) (fullMenu n) W}

/-- The marked triple for each matrix entry is its diagonal row tag. -/
noncomputable def assignmentMark (hs : 0 < s) (K : Switch h s) (n : ℕ) :
    (Fin n × Fin n) ↪ ↥(assignmentBoard hs K n) where
  toFun a := ⟨diagonal n ((pairAt n).symm a),
    Finset.mem_map.mpr ⟨Sum.inr ((pairAt n).symm a), Finset.mem_univ _, rfl⟩⟩
  inj' := fun _ _ eq => (pairAt n).symm.injective (diag_inj n (congrArg Subtype.val eq))

private noncomputable def assignmentReadEquiv (hs : 0 < s) (K : Switch h s) (n : ℕ) :
    AssignmentCover hs K n ≃ {R : Finset (Fin (n*n)) // Old (permRows n) (fullMenu n) R} := by
  have correctness := all_covers (concreteCover (E := permRows n) hs K) hs
    (fun _ => rfl) (fullMenu n)
  let read (W : AssignmentCover hs K n) :
      {R : Finset (Fin (n*n)) // Old (permRows n) (fullMenu n) R} :=
    ⟨readBoard n (n*n) W.val, (correctness.2 W.val W.property.1 W.property.2).1⟩
  refine Equiv.ofBijective read ⟨?_, ?_⟩
  · intro W Z equal
    have same : readBoard n (n*n) W.val = readBoard n (n*n) Z.val := congrArg Subtype.val equal
    obtain ⟨R, _, unique⟩ := correctness.1 _ (read W).property
    exact Subtype.ext ((unique W.val ⟨W.property.1, W.property.2, rfl⟩).trans
      (unique Z.val ⟨Z.property.1, Z.property.2, same.symm⟩).symm)
  · intro R
    obtain ⟨W, exactCover, _⟩ := correctness.1 R.val R.property
    exact ⟨⟨W, exactCover.1, exactCover.2.1⟩, Subtype.ext exactCover.2.2⟩

/-- The entire valid cover is determined by the assignment permutation read
from its marked triples. -/
noncomputable def assignmentCoverEquiv (hs : 0 < s) (K : Switch h s) (n : ℕ) :
    AssignmentCover hs K n ≃ Equiv.Perm (Fin n) :=
  (assignmentReadEquiv hs K n).trans (perm_row_equiv n)

theorem assignment_mark_iff (hs : 0 < s) (K : Switch h s) (n : ℕ)
    (W : AssignmentCover hs K n) (a : Fin n × Fin n) :
    (assignmentMark hs K n a).val ∈ W.val ↔ a.2 = (assignmentCoverEquiv hs K n W) a.1 := by
  classical
  let p := assignmentCoverEquiv hs K n W
  have read : readBoard n (n*n) W.val = rowsOfPerm n p := by
    have same := congrArg Subtype.val ((perm_row_equiv n).symm_apply_apply (assignmentReadEquiv hs K n W))
    exact same.symm
  change diagonal n ((pairAt n).symm a) ∈ W.val ↔ a.2 = p a.1
  calc
    _ ↔ (pairAt n).symm a ∈ readBoard n (n*n) W.val := by
      simp [readBoard]
      rfl
    _ ↔ _ := by rw [read, mem_rowsOfPerm, (pairAt n).apply_symm_apply]

end PEqualNP.ResolutionCover.SparseAssignment

namespace PEqualNP.ResolutionCover.SparseAssignment

open PEqualNP.Outside.L_meta_61145 (BoardValid IsActive Triple)
open PEqualNP.ProofComplexity (Satisfies)

/-- The triples whose corresponding Boolean flags are true. -/
def selectedTriples (B : Finset Triple) (b : ↥B → Bool) : Finset Triple :=
  (Finset.univ.filter (fun t => b t = true)).image Subtype.val

theorem selectedTriples_subset (B : Finset Triple) (b : ↥B → Bool) :
    selectedTriples B b ⊆ B := by
  intro t ht
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
  exact r.property

@[simp] theorem mem_selectedTriples (B : Finset Triple) (b : ↥B → Bool) (t : ↥B) :
    t.val ∈ selectedTriples B b ↔ b t = true := by
  rw [selectedTriples, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, eq⟩
    have same : r = t := Subtype.ext eq
    simpa only [same] using (Finset.mem_filter.mp hr).2
  · intro truth
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, truth⟩, rfl⟩

def flagsOfTriples (B W : Finset Triple) (t : ↥B) : Bool := decide (t.val ∈ W)

theorem selectedTriples_flags (B W : Finset Triple) (sub : W ⊆ B) :
    selectedTriples B (flagsOfTriples B W) = W := by
  ext t
  constructor
  · intro hit
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hit
    exact of_decide_eq_true (Finset.mem_filter.mp hr).2
  · intro hit
    let row : ↥B := ⟨t, sub hit⟩
    exact (mem_selectedTriples B (flagsOfTriples B W) row).mpr (decide_eq_true hit)

theorem fullMenu_isActive {n q : ℕ} (i : Fin 3) (j : ℕ) :
    IsActive q (fullMenu n) i j ↔ j < n + q := by
  constructor
  · rintro (⟨a, _, rfl⟩ | ⟨_, upper⟩)
    · exact a.isLt.trans_le (Nat.le_add_right _ _)
    · exact upper
  · intro upper
    by_cases old : j < n
    · exact Or.inl ⟨⟨j, old⟩, Finset.mem_univ _, rfl⟩
    · exact Or.inr ⟨Nat.le_of_not_lt old, upper⟩

private theorem selectedTriples_count (B : Finset Triple) (b : ↥B → Bool) (i : Fin 3) (j : ℕ) :
    (((Finset.univ : Finset ↥B).filter (fun t => t.val i = j)).filter
      (fun t => b t = true)).card =
      (@Finset.filter Triple (fun t => t i = j) (fun _ => Classical.propDecidable _)
        (selectedTriples B b)).card := by
  have same : (@Finset.filter Triple (fun t => t i = j) (fun _ => Classical.propDecidable _)
      (selectedTriples B b)) = (selectedTriples B b).filter (fun t => t i = j) := by
    ext t
    simp only [Finset.mem_filter]
  rw [same]
  unfold selectedTriples
  rw [Finset.filter_image, Finset.card_image_of_injective _ Subtype.val_injective]
  simp only [Finset.filter_filter, and_comm]

/-- On a board whose vertex labels fill `0, ..., n+q-1`, perfect CNF
satisfaction is precisely cover validity for the full menu. -/
theorem perfectCNF_iff_full_cover (B : Finset Triple) (n q : ℕ)
    (vertices : ∀ i j, PerfectCover.incident B (i, j) ↔ j < n + q) (b : ↥B → Bool) :
    Satisfies b (PerfectCover.perfectCNF B) ↔ BoardValid q (fullMenu n) (selectedTriples B b) := by
  classical
  rw [PerfectCover.perfectCNF, boardCNF, satisfies_cover_iff]
  unfold BoardValid
  simp only [Prod.forall, selectedTriples_count, vertices, fullMenu_isActive]
  constructor <;> intro valid i j
  all_goals
    have count := valid i j
    by_cases active : j < n + q <;> simp only [active, ite_true, ite_false] at count ⊢
    all_goals
      convert count using 1
      apply congrArg Finset.card
      ext t
      simp only [Finset.mem_filter]

end PEqualNP.ResolutionCover.SparseAssignment

namespace PEqualNP.ResolutionCover.SparseAssignment

open PEqualNP.Outside.L_meta_61145 (Triple Switch NoShort BoardValid boardOf encodeEmb
  concreteCover board_card encoded_noShort abstract_degrees map_tagCount switch_exists)
open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (perfectCNF incident)
open Polytope (weightedScore point)
open Assignment (Input score specializeAffine specializeAffine_eval specializeAffine_maxOnly
  specializeAffine_nonlinearGates specializeAffine_disjoint RawAffineDisjoint)
open AffineMonotone (Circuit MaxOnly eval)
open scoped BigOperators

variable {h z n s : ℕ}

theorem assignment_board_geometry (hz : 0 < z) (K : Switch h z) (n : ℕ) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (assignmentBoard hz K n).card = (6*z+1)*(n*n) ∧ NoShort h (assignmentBoard hz K n) ∧
    (∀ t ∈ assignmentBoard hz K n, ∀ i, t i < n+3*z*(n*n)) ∧
    ∀ i j, ((assignmentBoard hz K n).filter (fun t => t i = j)).card ≤ 3 := by
  classical
  let emb := encodeEmb (E := permRows n) hz K
  let M := concreteCover (E := permRows n) hz K
  refine ⟨board_card emb, encoded_noShort hz K, ?_, ?_⟩
  · intro t ht i
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ht
    exact M.bounded a i
  · intro i j
    unfold assignmentBoard boardOf
    rw [map_tagCount]
    have bound := abstract_degrees M hz i j
    by_cases old : j < n
    · exact (by simpa [old] using bound : _ ≤ (1 : ℕ)).trans (by decide)
    · simpa [old] using bound

private theorem assignment_board_incident (hz : 0 < z) (K : Switch h z) (n : ℕ)
    (i : Fin 3) (j : ℕ) : incident (assignmentBoard hz K n) (i,j) ↔ j < n+3*z*(n*n) := by
  classical
  constructor
  · rintro ⟨t, inBoard, label⟩
    have range := (assignment_board_geometry hz K n).2.2.1 t inBoard i
    change t i = j at label
    simpa only [label] using range
  · intro inside
    let W := (assignmentCoverEquiv hz K n).symm (Equiv.refl (Fin n))
    let rows := @Finset.filter Triple (fun t => t i = j)
      (fun _ => Classical.propDecidable _) W.val
    have one : rows.card = 1 := by
      have count := W.property.2 i j
      simpa only [ite_eq_left ((fullMenu_isActive i j).mpr inside)] using count
    have positive : 0 < rows.card := by rw [one]; exact Nat.zero_lt_one
    obtain ⟨t, ht⟩ := Finset.card_pos.mp positive
    obtain ⟨member, label⟩ :=
      (@Finset.mem_filter Triple (fun v => v i = j) (fun _ => Classical.propDecidable _)
        W.val t).mp ht
    exact ⟨t, W.property.1 member, label⟩

/-- Read the marked coordinates from one binary assignment block. -/
noncomputable def assignmentInputMark (hz : 0 < z) (K : Switch h z) (n : ℕ) :
    Input n 1 ↪ ↥(assignmentBoard hz K n) :=
  (⟨Prod.snd, fun _ _ eq => Prod.ext (Subsingleton.elim _ _) eq⟩ :
    Input n 1 ↪ (Fin n × Fin n)).trans (assignmentMark hz K n)

private noncomputable def markOrZero {A U : Type} (mark : U ↪ A) (a : A) : ℝ ⊕ U := by
  classical
  exact if existsMark : ∃ u, mark u = a then .inr (Classical.choose existsMark) else .inl 0

private theorem markOrZero_hits {A U : Type} (mark : U ↪ A) (u : U) :
    markOrZero mark (mark u) = .inr u := by
  classical
  unfold markOrZero
  split
  · rename_i existsMark
    exact congrArg Sum.inr (mark.injective (Classical.choose_spec existsMark))
  · rename_i miss
    exact (miss ⟨u, rfl⟩).elim

private theorem markOrZero_source {A U : Type} (mark : U ↪ A) {a : A} {u : U}
    (hit : markOrZero mark a = .inr u) : mark u = a := by
  classical
  unfold markOrZero at hit
  split at hit
  · rename_i existsMark
    rw [← Sum.inr.inj hit]
    exact Classical.choose_spec existsMark
  · cases hit

private theorem marked_score {A U : Type} [Fintype A] [Fintype U] (mark : U ↪ A)
    (w : U → ℝ) (b : A → Bool) :
    weightedScore (fun a => (markOrZero mark a).elim id w) (point b) =
      ∑ u, w u * point b (mark u) := by
  classical
  unfold weightedScore
  calc
    _ = ∑ a ∈ Finset.univ.map mark, (markOrZero mark a).elim id w * point b a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ outside
      have noMark : ¬ ∃ u, mark u = a := by
        rintro ⟨u, eq⟩
        exact outside (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, eq⟩)
      simp [markOrZero, noMark]
    _ = _ := by simp only [Finset.sum_map, markOrZero_hits, Sum.elim_inr]

/-- The projection reads distinct marked triples and sends every other triple to zero. -/
noncomputable def assignmentProjection (hz : 0 < z) (K : Switch h z) (n : ℕ) :
    ↥(assignmentBoard hz K n) → ℝ ⊕ Input n 1 :=
  markOrZero (assignmentInputMark hz K n)

private theorem assignmentProjection_binary (hz : 0 < z) (K : Switch h z)
    (w : Input n 1 → ℝ) (binary : ∀ a, w a = 0 ∨ w a = 1) (v : ↥(assignmentBoard hz K n)) :
    (assignmentProjection hz K n v).elim id w = 0 ∨
      (assignmentProjection hz K n v).elim id w = 1 := by
  classical
  unfold assignmentProjection markOrZero
  split
  · exact binary _
  · exact Or.inl rfl

/-- The weight of a lifted cover is the score of its unique assignment permutation. -/
theorem projected_cover_score (hz : 0 < z) (K : Switch h z) (n : ℕ) (w : Input n 1 → ℝ)
    (W : AssignmentCover hz K n) (b : ↥(assignmentBoard hz K n) → Bool)
    (flags : ∀ v, b v = true ↔ v.val ∈ W.val) :
    weightedScore (fun v => (assignmentProjection hz K n v).elim id w) (point b) =
      score w (fun _ => assignmentCoverEquiv hz K n W) := by
  classical
  let P := assignmentCoverEquiv hz K n W
  have observed (i j : Fin n) :
      b (assignmentInputMark hz K n (0,(i,j))) = true ↔ j = P i :=
    (flags _).trans (assignment_mark_iff hz K n W (i,j))
  simp only [assignmentProjection, marked_score, score, Fintype.sum_prod_type, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j : Fin n, w (0,(i,j)) * point b (assignmentInputMark hz K n (0,(i,j)))) =
    w (0,(i,P i))
  rw [Finset.sum_eq_single (P i)]
  · simp [point, (observed i (P i)).mpr rfl]
  · intro j _ different
    have off : b (assignmentInputMark hz K n (0,(i,j))) = false := by
      cases bit : b (assignmentInputMark hz K n (0,(i,j))) with
      | false => rfl
      | true => exact (different ((observed i j).mp bit)).elim
    simp [point, off]
  · simp

/-- The same additive error on the fixed 3DM board gives an assignment approximation
after projecting its binary weights. -/
theorem assignment_approximates_of_board (hz : 0 < z) (K : Switch h z) (n : ℕ)
    (F : (↥(assignmentBoard hz K n) → ℝ) → ℝ) (ε : ℝ)
    (approx : BinaryWeights.Approximates (assignmentBoard hz K n) F ε) :
    Assignment.Approximates n 1
      (fun w => F (fun v => (assignmentProjection hz K n v).elim id w)) ε := by
  classical
  let B := assignmentBoard hz K n
  intro w binary
  let vWeight (v : ↥B) := (assignmentProjection hz K n v).elim id w
  obtain ⟨lower, b, bValid, upper⟩ := approx vWeight (assignmentProjection_binary hz K w binary)
  have valid (b' : ↥B → Bool) :=
    perfectCNF_iff_full_cover B n (3*z*(n*n)) (assignment_board_incident hz K n) b'
  constructor
  · intro P
    let W := (assignmentCoverEquiv hz K n).symm (P 0)
    let b' := flagsOfTriples B W.val
    have selected : selectedTriples B b' = W.val := selectedTriples_flags B W.val W.property.1
    have correct : Satisfies b' (perfectCNF B) := by
      apply (valid b').mpr
      rw [selected]
      exact W.property.2
    have flags (v : ↥B) : b' v = true ↔ v.val ∈ W.val := by
      rw [← selected]
      exact (mem_selectedTriples B b' v).symm
    have pEq : P = fun _ => assignmentCoverEquiv hz K n W := by
      funext i
      change P i = assignmentCoverEquiv hz K n ((assignmentCoverEquiv hz K n).symm (P 0))
      rw [Equiv.apply_symm_apply, Subsingleton.elim i (0 : Fin 1)]
    calc
      score w P = score w (fun _ => assignmentCoverEquiv hz K n W) := congrArg (score w) pEq
      _ = weightedScore vWeight (point b') := (projected_cover_score hz K n w W b' flags).symm
      _ ≤ F vWeight + ε := lower b' correct
  · let W : AssignmentCover hz K n :=
      ⟨selectedTriples B b, selectedTriples_subset B b, (valid b).mp bValid⟩
    refine ⟨fun _ => assignmentCoverEquiv hz K n W, ?_⟩
    have flags (v : ↥B) : b v = true ↔ v.val ∈ W.val := (mem_selectedTriples B b v).symm
    rw [← projected_cover_score hz K n w W b flags]
    exact upper

/-- A sparse switch board transfers the maximum-gate lower bound for binary assignment. -/
theorem assignment_board_maxima_lower (hz : 0 < z) (K : Switch h z)
    (t : ℕ) (positive : 0 < t) (C : Circuit ↥(assignmentBoard hz K (512*t)) s)
    (maxOnly : MaxOnly C) (disjoint : RawAffineDisjoint C) (ε : ℝ)
    (nonneg : 0 ≤ ε) (error : ε ≤ 15 * ((512*t : ℕ) : ℝ) / 8192)
    (approx : BinaryWeights.Approximates (assignmentBoard hz K (512*t))
      (fun w => eval C w C.output) ε) :
    2^(8*t) ≤ 2*(512*t+1)*((512*t)^2+1)*(C.nonlinearGates.card+1) := by
  let σ := assignmentProjection hz K (512*t)
  let D := specializeAffine C σ
  have injective : ∀ v v' u, σ v = .inr u → σ v' = .inr u → v = v' := by
    intro v v' u a b
    exact (markOrZero_source (assignmentInputMark hz K (512*t)) a).symm.trans
      (markOrZero_source (assignmentInputMark hz K (512*t)) b)
  have equivEval (w : Input (512*t) 1 → ℝ) :
      eval D w D.output = eval C (fun v => (σ v).elim id w) C.output := by
    simpa [D] using specializeAffine_eval C σ w C.output
  have approxD : Assignment.Approximates (512*t) 1 (fun w => eval D w D.output) ε := by
    rw [funext equivEval]
    exact assignment_approximates_of_board hz K _ (fun w => eval C w C.output) ε approx
  have answer := Assignment.disjoint_assignment_maxima_large_error t positive D
    (specializeAffine_maxOnly C σ maxOnly)
    (specializeAffine_disjoint C σ disjoint injective) ε nonneg error approxD
  simpa only [D, specializeAffine_nonlinearGates] using answer

/-- For fixed girth, the hard boards are quadratic in the assignment dimension.
They have degree at most three and at least one perfect cover. -/
theorem degree_three_assignment_maxima_family (h t : ℕ) (hTwo : 2 ≤ h) (positive : 0 < t) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ B : Finset Triple,
      B.card ≤ (48*2^h+1)*(512*t)^2 ∧ NoShort h B ∧
      (∀ i j, (B.filter (fun r => r i = j)).card ≤ 3) ∧
      (∃ b, Satisfies b (perfectCNF B)) ∧
      ∀ (s : ℕ) (C : Circuit ↥B s), MaxOnly C → RawAffineDisjoint C →
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 15 * ((512*t : ℕ) : ℝ) / 8192 →
          BinaryWeights.Approximates B (fun w => eval C w C.output) ε →
          2^(8*t) ≤ 2*(512*t+1)*((512*t)^2+1)*(C.nonlinearGates.card+1) := by
  classical
  obtain ⟨z, hz, cap, ⟨K⟩⟩ := switch_exists h hTwo
  let n := 512*t
  let B := assignmentBoard hz K n
  obtain ⟨card, girth, _, degree⟩ := assignment_board_geometry hz K n
  have size : B.card ≤ (48*2^h+1)*n^2 := by
    rw [show B.card = (6*z+1)*(n*n) from card, pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  let W := (assignmentCoverEquiv hz K n).symm (Equiv.refl (Fin n))
  let b := flagsOfTriples B W.val
  have valid : Satisfies b (perfectCNF B) := by
    apply (perfectCNF_iff_full_cover B n (3*z*(n*n)) (assignment_board_incident hz K n) b).mpr
    rw [show selectedTriples B b = W.val from selectedTriples_flags B W.val W.property.1]
    exact W.property.2
  exact ⟨B, size, girth, degree, ⟨b, valid⟩, fun s C m d ε e er a =>
    assignment_board_maxima_lower hz K t positive C m d ε e er a⟩

/-- The same transfer on boards with logarithmic incidence girth. -/
theorem logarithmic_girth_assignment_maxima_family (t : ℕ) (positive : 0 < t) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let n := 512*t
    ∃ B : Finset Triple,
      B.card ≤ 49*n^3 ∧ NoShort (Nat.log2 n) B ∧
      (∀ i j, (B.filter (fun r => r i = j)).card ≤ 3) ∧
      (∃ b, Satisfies b (perfectCNF B)) ∧
      ∀ (s : ℕ) (C : Circuit ↥B s), MaxOnly C → RawAffineDisjoint C →
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 15 * (n : ℝ) / 8192 →
          BinaryWeights.Approximates B (fun w => eval C w C.output) ε →
          2^(8*t) ≤ 2*(n+1)*(n^2+1)*(C.nonlinearGates.card+1) := by
  classical
  let n := 512*t
  have nz : n ≠ 0 := by dsimp [n]; omega
  have logAtLeastTwo : 2 ≤ Nat.log2 n := (Nat.le_log2 nz).mpr (by dsimp [n]; omega)
  obtain ⟨B, size, girth, degree, existsCover, lower⟩ :=
    degree_three_assignment_maxima_family (Nat.log2 n) t logAtLeastTwo positive
  have factor : 48 * 2 ^ Nat.log2 n + 1 ≤ 49*n := by
    have power := Nat.log2_self_le nz
    omega
  refine ⟨B, size.trans ?_, girth, degree, existsCover, lower⟩
  calc
    _ ≤ (49*n)*n^2 := Nat.mul_le_mul_right _ factor
    _ = _ := by ring

end PEqualNP.ResolutionCover.SparseAssignment
