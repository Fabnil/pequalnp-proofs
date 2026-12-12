import Mathlib.Basic.ExistsUnique
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace PrivateCycle

def gate (hit next : Bool) : Bool := !(hit || next)

def returnBit (hits : List Bool) (z : Bool) : Bool := hits.foldr gate z

def labelBits (hits : List Bool) (z : Bool) : List Bool :=
  match hits with
  | [] => []
  | h :: t => returnBit (h :: t) z :: labelBits t z

inductive Chain (z : Bool) : List Bool → List Bool → Prop
  | nil : Chain z [] []
  | cons {hits bits : List Bool} (hit : Bool) :
      Chain z hits bits → Chain z (hit :: hits) (gate hit (bits.headD z) :: bits)

def Cyclic (hits bits : List Bool) : Prop := Chain (bits.headD false) hits bits

theorem head_labelBits (hits : List Bool) (z : Bool) :
    (labelBits hits z).headD z = returnBit hits z := by
  cases hits <;> rfl

theorem head_labelBits_of_nonempty {hits : List Bool} (hne : hits ≠ []) (z : Bool) :
    (labelBits hits z).headD false = returnBit hits z := by
  cases hits with
  | nil => exact False.elim (hne rfl)
  | cons h t => rfl

theorem chain_iff {hits bits : List Bool} {z : Bool} :
    Chain z hits bits ↔ bits = labelBits hits z := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | @cons hits bits hit hc ih =>
      subst bits
      rw [head_labelBits]
      rfl
  · intro h
    subst bits
    induction hits with
    | nil => exact .nil
    | cons hit hits ih =>
      simpa only [head_labelBits, returnBit, List.foldr_cons, labelBits] using
        (Chain.cons hit ih)

def boundaryEquiv (hits : List Bool) (hne : hits ≠ []) :
    {z : Bool // returnBit hits z = z} ≃ {bits : List Bool // Cyclic hits bits} where
  toFun z := ⟨labelBits hits z.1, by
    unfold Cyclic
    rw [head_labelBits_of_nonempty hne, z.2]
    exact chain_iff.mpr rfl⟩
  invFun bits := ⟨bits.1.headD false, by
    have h := congrArg (fun t : List Bool => t.headD false) (chain_iff.mp bits.2)
    exact (h.trans (head_labelBits_of_nonempty hne _)).symm⟩
  left_inv z := Subtype.ext ((head_labelBits_of_nonempty hne _).trans z.2)
  right_inv bits := Subtype.ext (chain_iff.mp bits.2).symm

theorem constant_if_exit {hits : List Bool} (h : true ∈ hits) (a b : Bool) :
    returnBit hits a = returnBit hits b := by
  induction hits with
  | nil => simp at h
  | cons hit hits ih =>
    rcases List.mem_cons.mp h with hh | hh
    · subst hit
      rfl
    · simp only [returnBit, List.foldr_cons]
      exact congrArg (gate hit) (ih hh)

theorem returnBit_no_exit {hits : List Bool} (h : true ∉ hits) (z : Bool) :
    returnBit hits z = if hits.length % 2 = 0 then z else !z := by
  induction hits with
  | nil => rfl
  | cons hit hits ih =>
    have ht : true ∉ hits := fun ht => h (List.mem_cons_of_mem _ ht)
    have hf : hit = false := by cases hit <;> simp_all
    subst hit
    have heq : returnBit (false :: hits) z = !(returnBit hits z) := rfl
    rw [heq, ih ht, List.length_cons]
    by_cases he : hits.length % 2 = 0
    · have hn : ¬ (hits.length + 1) % 2 = 0 := by omega
      simp [he, hn]
    · have he' : (hits.length + 1) % 2 = 0 := by omega
      simp [he, he']

theorem unique_if_exit {hits : List Bool} (h : true ∈ hits) :
    ∃! bits : List Bool, Cyclic hits bits := by
  have hne : hits ≠ [] := by
    intro e
    subst hits
    simp at h
  let z := returnBit hits false
  have hf : returnBit hits z = z := constant_if_exit h z false
  let eq := boundaryEquiv hits hne
  refine ⟨(eq ⟨z,hf⟩).1, (eq ⟨z,hf⟩).2, ?_⟩
  intro bits hb
  have he : eq.symm ⟨bits,hb⟩ = ⟨z,hf⟩ := by
    apply Subtype.ext
    have hfix := (eq.symm ⟨bits,hb⟩).2
    exact hfix.symm.trans (constant_if_exit h _ _)
  exact congrArg Subtype.val (eq.symm_apply_eq.mp he)

theorem no_label_if_odd {hits : List Bool} (none : true ∉ hits)
    (odd : hits.length % 2 ≠ 0) : ¬ ∃ bits : List Bool, Cyclic hits bits := by
  have hne : hits ≠ [] := by rintro rfl; exact odd rfl
  rintro ⟨bits, hb⟩
  let z := (boundaryEquiv hits hne).symm ⟨bits,hb⟩
  have hz := z.2
  rw [returnBit_no_exit none, ite_eq_right odd] at hz
  cases he : z.1 <;> simp [he] at hz

theorem even_labels {hits : List Bool} (hne : hits ≠ []) (none : true ∉ hits)
    (even : hits.length % 2 = 0) :
    (∀ bits, Cyclic hits bits ↔ bits = labelBits hits false ∨ bits = labelBits hits true) ∧
    labelBits hits false ≠ labelBits hits true := by
  have fixed (z : Bool) : returnBit hits z = z := by simp [returnBit_no_exit none, even]
  let eq := boundaryEquiv hits hne
  constructor
  · intro bits
    constructor
    · intro hb
      let z := eq.symm ⟨bits,hb⟩
      have hb' : labelBits hits z.1 = bits := congrArg Subtype.val (eq.apply_symm_apply ⟨bits,hb⟩)
      cases hz : z.1 with
      | false => exact Or.inl (hz ▸ hb'.symm)
      | true => exact Or.inr (hz ▸ hb'.symm)
    · rintro (rfl | rfl)
      · exact (eq ⟨false,fixed false⟩).2
      · exact (eq ⟨true,fixed true⟩).2
  · intro he
    have he' := congrArg (fun bits : List Bool => bits.headD false) he
    rw [head_labelBits_of_nonempty hne, head_labelBits_of_nonempty hne, fixed, fixed] at he'
    exact Bool.noConfusion he'

def triangleHits (hits : Fin 3 → Bool) : List Bool := [hits 0, hits 1, hits 2]

def triangleRule (hits bits : Fin 3 → Bool) : Prop :=
  ∀ i, bits i = gate (hits i) (bits (i+1))

def triangleBits (hits : Fin 3 → Bool) (z : Bool) (i : Fin 3) : Bool :=
  if i.val = 0 then z else if i.val = 1 then gate (hits 1) (gate (hits 2) z) else gate (hits 2) z

theorem triangle_return {hits bits : Fin 3 → Bool} (h : triangleRule hits bits) :
    returnBit (triangleHits hits) (bits 0) = bits 0 := by
  have h0 : bits 0 = gate (hits 0) (bits 1) := h 0
  have h1 : bits 1 = gate (hits 1) (bits 2) := h 1
  have h2 : bits 2 = gate (hits 2) (bits 0) := h 2
  change gate (hits 0) (gate (hits 1) (gate (hits 2) (bits 0))) = bits 0
  rw [← h2, ← h1, ← h0]

theorem triangle_filled {hits : Fin 3 → Bool} {z : Bool}
    (h : returnBit (triangleHits hits) z = z) : triangleRule hits (triangleBits hits z) := by
  intro i
  fin_cases i
  · exact h.symm
  · rfl
  · rfl

theorem triangle_eq_fill {hits bits : Fin 3 → Bool} (h : triangleRule hits bits) :
    bits = triangleBits hits (bits 0) := by
  funext i
  fin_cases i
  · rfl
  · have h1 : bits 1 = gate (hits 1) (bits 2) := h 1
    have h2 : bits 2 = gate (hits 2) (bits 0) := h 2
    exact h1.trans (congrArg (gate (hits 1)) h2)
  · exact h 2

theorem triangle_mem (hits : Fin 3 → Bool) :
    true ∈ triangleHits hits ↔ ∃ i, hits i = true := by
  constructor
  · intro h
    simp only [triangleHits, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · change hits 0 = true at h
      simp [triangleHits, h]
    · change hits 1 = true at h
      simp [triangleHits, h]
    · change hits 2 = true at h
      simp [triangleHits, h]

theorem triangle_exit {hits bits : Fin 3 → Bool} (h : triangleRule hits bits) :
    ∃ i, hits i = true := by
  rw [← triangle_mem]
  by_cases he : true ∈ triangleHits hits
  · exact he
  · have hf := triangle_return h
    have hn : (triangleHits hits).length % 2 ≠ 0 := by
      change 3 % 2 ≠ 0
      decide
    rw [returnBit_no_exit he, ite_eq_right hn] at hf
    cases hz : bits 0 <;> simp [hz] at hf

def selectTriangle (hits : Fin 3 → Bool) : Fin 3 → Bool :=
  triangleBits hits (returnBit (triangleHits hits) false)

theorem selectTriangle_rule {hits : Fin 3 → Bool} (h : ∃ i, hits i = true) :
    triangleRule hits (selectTriangle hits) :=
  triangle_filled (constant_if_exit ((triangle_mem hits).mpr h) _ _)

theorem triangle_canonical {hits bits : Fin 3 → Bool} (h : triangleRule hits bits) :
    bits = selectTriangle hits := by
  have hz : bits 0 = returnBit (triangleHits hits) false :=
    (triangle_return h).symm.trans
      (constant_if_exit ((triangle_mem hits).mpr (triangle_exit h)) _ _)
  rw [triangle_eq_fill h, hz]
  rfl

end PrivateCycle

namespace PrivateExitKernel

open PrivateCycle

abbrev Formula (n m : ℕ) := Fin m → Fin 3 → Fin n × Bool
abbrev Port (m : ℕ) := Fin (3*m+2)
abbrev Vertex (n m : ℕ) := Sum (Fin n × Port m × Bool) (Fin m × Fin 3)

def occurrence (c : Fin m) (i : Fin 3) : Port m :=
  ⟨3*c.val+i.val, by have := c.isLt; have := i.isLt; omega⟩

theorem occurrence_injective {c d : Fin m} {i j : Fin 3}
    (h : occurrence c i = occurrence d j) : c = d ∧ i = j := by
  have hv : 3*c.val+i.val = 3*d.val+j.val := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

def exitPort (φ : Formula n m) (c : Fin m) (i : Fin 3) : Vertex n m :=
  .inl ((φ c i).1, occurrence c i, !(φ c i).2)

def nextVar {n m : ℕ} : (Fin n × Port m × Bool) → (Fin n × Port m × Bool)
  | (v, j, false) => (v, j, true)
  | (v, j, true) => (v, j+1, false)

def outNeighbors (φ : Formula n m) : Vertex n m → List (Vertex n m)
  | .inl p => [.inl (nextVar p)]
  | .inr (c,i) => [.inr (c,i+1), exitPort φ c i]

def edge (φ : Formula n m) (x y : Vertex n m) : Prop := y ∈ outNeighbors φ x

def Kernel (φ : Formula n m) (K : Vertex n m → Bool) : Prop :=
  (∀ x y, K x = true → K y = true → ¬ edge φ x y) ∧
  (∀ x, K x = false → ∃ y, edge φ x y ∧ K y = true)

def Equations (φ : Formula n m) (K : Vertex n m → Bool) : Prop :=
  ∀ x, K x = !(List.any (outNeighbors φ x) K)

theorem kernel_iff_equations {φ : Formula n m} {K : Vertex n m → Bool} :
    Kernel φ K ↔ Equations φ K := by
  constructor
  · rintro ⟨hInd,hAbs⟩ x
    cases hx : K x
    · obtain ⟨y,hy,hK⟩ := hAbs x hx
      have ht : (outNeighbors φ x).any K = true :=
        List.any_eq_true.mpr ⟨y,hy,hK⟩
      exact congrArg Bool.not ht.symm
    · have hf : (outNeighbors φ x).any K = false :=
        List.any_eq_false.mpr fun y hy hK => hInd x y hx hK hy
      exact congrArg Bool.not hf.symm
  · intro h
    constructor
    · intro x y hx hy he
      have ht : (outNeighbors φ x).any K = true :=
        List.any_eq_true.mpr ⟨y,he,hy⟩
      have eq := h x
      rw [hx, ht] at eq
      exact Bool.noConfusion eq
    · intro x hx
      have eq := h x
      rw [hx] at eq
      have ha : (outNeighbors φ x).any K = true := by
        cases h' : (outNeighbors φ x).any K <;> simp [h'] at eq ⊢
      exact List.any_eq_true.mp ha

def literalTrue (φ : Formula n m) (a : Fin n → Bool) (c : Fin m) (i : Fin 3) : Bool :=
  a (φ c i).1 == (φ c i).2

def Satisfies (φ : Formula n m) (a : Fin n → Bool) : Prop :=
  ∀ c, ∃ i, literalTrue φ a c i = true

def readAssignment (K : Vertex n m → Bool) (v : Fin n) : Bool := K (.inl (v,0,false))

def varLabel (a : Fin n → Bool) (p : Fin n × Port m × Bool) : Bool :=
  if p.2.2 then !(a p.1) else a p.1

def fromAssignment (φ : Formula n m) (a : Fin n → Bool) : Vertex n m → Bool
  | .inl p => varLabel a p
  | .inr (c,i) => selectTriangle (literalTrue φ a c) i

theorem port_label {φ : Formula n m} (a : Fin n → Bool) (c : Fin m) (i : Fin 3) :
    fromAssignment φ a (exitPort φ c i) = literalTrue φ a c i := by
  cases hb : (φ c i).2 <;> cases ha : a (φ c i).1 <;>
    simp [fromAssignment, exitPort, varLabel, literalTrue, hb, ha]

theorem var_canonical {φ : Formula n m} {K : Vertex n m → Bool}
    (h : Equations φ K) (p : Fin n × Port m × Bool) :
    K (.inl p) = varLabel (readAssignment K) p := by
  obtain ⟨v,j,b⟩ := p
  have h0 (j : Port m) : K (.inl (v,j,false)) = !(K (.inl (v,j,true))) := by
    simpa [outNeighbors, nextVar] using h (.inl (v,j,false))
  have h1 (j : Port m) : K (.inl (v,j,true)) = !(K (.inl (v,j+1,false))) := by
    simpa [outNeighbors, nextVar] using h (.inl (v,j,true))
  have hstep (j : Port m) : K (.inl (v,j,false)) = K (.inl (v,j+1,false)) := by
    rw [h0, h1, Bool.not_not]
  have hall (k : ℕ) (hk : k < 3*m+2) :
      K (.inl (v,(⟨k,hk⟩ : Port m),false)) = readAssignment K v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < 3*m+2 := by omega
      have he : (⟨k,hk'⟩ : Port m) + 1 = ⟨k+1,hk⟩ := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one]
        change (k+1) % (3*m+2) = k+1
        exact Nat.mod_eq_of_lt hk
      exact (he ▸ hstep ⟨k,hk'⟩).symm.trans (ih hk')
  cases b with
  | false => exact hall j.val j.isLt
  | true =>
    change K (.inl (v,j,true)) = !(readAssignment K v)
    rw [h1, hall (j+1).val (j+1).isLt]

theorem canonical_port {φ : Formula n m} {K : Vertex n m → Bool}
    (h : Equations φ K) (c : Fin m) (i : Fin 3) :
    K (exitPort φ c i) = literalTrue φ (readAssignment K) c i := by
  unfold exitPort
  rw [var_canonical h]
  exact port_label _ _ _

theorem extension_equations {φ : Formula n m} {a : Fin n → Bool} (h : Satisfies φ a) :
    Equations φ (fromAssignment φ a) := by
  intro x
  cases x with
  | inl p =>
    obtain ⟨v,j,b⟩ := p
    cases b <;> simp [outNeighbors,nextVar,fromAssignment,varLabel]
  | inr p =>
    obtain ⟨c,i⟩ := p
    have hc := (selectTriangle_rule (h c)) i
    change fromAssignment φ a (.inr (c,i)) =
      !(fromAssignment φ a (.inr (c,i+1)) || (fromAssignment φ a (exitPort φ c i) || false))
    rw [port_label]
    simpa [fromAssignment, gate, Bool.or_comm] using hc

theorem canonical_kernel {φ : Formula n m} {K : Vertex n m → Bool} (h : Equations φ K) :
    Satisfies φ (readAssignment K) ∧ K = fromAssignment φ (readAssignment K) := by
  have hclause (c : Fin m) :
      triangleRule (literalTrue φ (readAssignment K) c) (fun i => K (.inr (c,i))) := by
    intro i
    simpa [outNeighbors, canonical_port h, gate, Bool.or_comm] using h (.inr (c,i))
  refine ⟨fun c => triangle_exit (hclause c), ?_⟩
  funext x
  cases x with
  | inl p => exact var_canonical h p
  | inr p =>
    obtain ⟨c,i⟩ := p
    exact congrFun (triangle_canonical (hclause c)) i

def assignmentsEquivKernels (φ : Formula n m) :
    {a : Fin n → Bool // Satisfies φ a} ≃ {K : Vertex n m → Bool // Kernel φ K} where
  toFun a := ⟨fromAssignment φ a.1, kernel_iff_equations.mpr (extension_equations a.2)⟩
  invFun K := ⟨readAssignment K.1, (canonical_kernel (kernel_iff_equations.mp K.2)).1⟩
  left_inv _ := rfl
  right_inv K := Subtype.ext (canonical_kernel (kernel_iff_equations.mp K.2)).2.symm

theorem outDegreeBound (φ : Formula n m) (x : Vertex n m) :
    (outNeighbors φ x).length ≤ 2 := by
  cases x with
  | inl p => simp [outNeighbors]
  | inr p => obtain ⟨c,i⟩ := p; simp [outNeighbors]

theorem nextVar_injective : Function.Injective (@nextVar n m) := by
  intro x y he
  obtain ⟨v,j,b⟩ := x
  obtain ⟨w,k,c⟩ := y
  cases b <;> cases c
  · simpa [nextVar] using he
  · simp [nextVar] at he
  · simp [nextVar] at he
  · simpa [nextVar] using he

theorem variable_pred_unique (φ : Formula n m)
    {p q : Fin n × Port m × Bool} {y : Vertex n m}
    (hp : edge φ (.inl p) y) (hq : edge φ (.inl q) y) : p = q := by
  have h₁ : y = .inl (nextVar p) := by simpa [edge,outNeighbors] using hp
  have h₂ : y = .inl (nextVar q) := by simpa [edge,outNeighbors] using hq
  exact nextVar_injective (Sum.inl.inj (h₁.symm.trans h₂))

theorem exitPort_injective (φ : Formula n m) {c d : Fin m} {i j : Fin 3}
    (h : exitPort φ c i = exitPort φ d j) : c = d ∧ i = j :=
  occurrence_injective (congrArg (fun z : Fin n × Port m × Bool => z.2.1) (Sum.inl.inj h))

theorem clause_pred_unique (φ : Formula n m)
    {c d : Fin m} {i j : Fin 3} {y : Vertex n m}
    (hp : edge φ (.inr (c,i)) y) (hq : edge φ (.inr (d,j)) y) : c = d ∧ i = j := by
  cases y with
  | inl p =>
    have h₁ : Sum.inl p = exitPort φ c i := by simpa [edge,outNeighbors] using hp
    have h₂ : Sum.inl p = exitPort φ d j := by simpa [edge,outNeighbors] using hq
    exact exitPort_injective φ (h₁.symm.trans h₂)
  | inr p =>
    have h₁ : p = (c,i+1) := by simpa [edge,outNeighbors,exitPort] using hp
    have h₂ : p = (d,j+1) := by simpa [edge,outNeighbors,exitPort] using hq
    simpa using h₁.symm.trans h₂

theorem port_succ_ne (j : Port m) : j+1 ≠ j := by
  intro h
  have e := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one] at e
  have hj := j.isLt
  by_cases hj' : j.val + 1 < 3*m+2
  · rw [Nat.mod_eq_of_lt hj'] at e
    omega
  · have en : j.val+1 = 3*m+2 := by omega
    rw [en, Nat.mod_self] at e
    omega

theorem no_reverse_edge (φ : Formula n m) {x y : Vertex n m}
    (hxy : edge φ x y) : ¬ edge φ y x := by
  intro hyx
  cases x with
  | inl p =>
    have h : y = .inl (nextVar p) := by simpa [edge,outNeighbors] using hxy
    subst y
    have he : p = nextVar (nextVar p) := by simpa [edge,outNeighbors] using hyx
    obtain ⟨v,j,b⟩ := p
    have hn : j = j+1 := by
      cases b <;> simp [nextVar] at he
    exact port_succ_ne j hn.symm
  | inr p =>
    obtain ⟨c,i⟩ := p
    cases y with
    | inl q => simp [edge,outNeighbors] at hyx
    | inr q =>
      have h : q = (c,i+1) := by simpa [edge,outNeighbors,exitPort] using hxy
      subst q
      have hi : i = i+1+1 := by simpa [edge,outNeighbors,exitPort] using hyx
      fin_cases i <;> contradiction

def Variable {n m : ℕ} : Vertex n m → Prop
  | .inl _ => True
  | .inr _ => False

noncomputable def inNeighbors (φ : Formula n m) (y : Vertex n m) : Finset (Vertex n m) := by
  classical
  exact Finset.univ.filter (fun x => edge φ x y)

theorem incidence_degree_bound (φ : Formula n m) (y : Vertex n m) :
    (outNeighbors φ y).length + (inNeighbors φ y).card ≤ 3 := by
  classical
  let s := inNeighbors φ y
  have hvar : (s.filter Variable).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx z hz
    have ex : edge φ x y := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have ez : edge φ z y := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    cases x with
    | inr p => exact False.elim (Finset.mem_filter.mp hx).2
    | inl p =>
      cases z with
      | inr q => exact False.elim (Finset.mem_filter.mp hz).2
      | inl q => exact congrArg Sum.inl (variable_pred_unique φ ex ez)
  have hclause : (s.filter (fun x => ¬ Variable x)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx z hz
    have ex : edge φ x y := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have ez : edge φ z y := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    cases x with
    | inl p => exact False.elim ((Finset.mem_filter.mp hx).2 trivial)
    | inr p =>
      cases z with
      | inl q => exact False.elim ((Finset.mem_filter.mp hz).2 trivial)
      | inr q =>
        obtain ⟨c,i⟩ := p
        obtain ⟨d,j⟩ := q
        obtain ⟨rfl,rfl⟩ := clause_pred_unique φ ex ez
        rfl
  have hsum := Finset.card_filter_add_card_filter_not (s := s) Variable
  cases y with
  | inl p =>
    change 1 + s.card ≤ 3
    omega
  | inr p =>
    obtain ⟨c,i⟩ := p
    have hEmpty : s.filter Variable = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have ex : edge φ x (.inr (c,i)) := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      cases x with
      | inl p => simp [edge,outNeighbors] at ex
      | inr p => exact (Finset.mem_filter.mp hx).2
    have hv : (s.filter Variable).card = 0 := by simp [hEmpty]
    change 2+s.card ≤ 3
    omega

theorem inDegreeBound (φ : Formula n m) (x : Vertex n m) :
    (inNeighbors φ x).card ≤ 2 := by
  have h := incidence_degree_bound φ x
  cases x with
  | inl p => simp only [outNeighbors, List.length_cons, List.length_nil] at h; omega
  | inr p =>
    obtain ⟨c,i⟩ := p
    simp only [outNeighbors, List.length_cons, List.length_nil] at h
    omega

theorem vertexCount (n m : ℕ) : Fintype.card (Vertex n m) = 2*n*(3*m+2)+3*m := by
  simp [Vertex, Port, Nat.mul_comm, Nat.mul_assoc]

end PrivateExitKernel
