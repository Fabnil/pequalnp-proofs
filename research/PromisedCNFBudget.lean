import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Basic

namespace PromisedCNFBudget

def BudgetCNF (Ω : (Fin d → Prop) → Prop) (R : (Fin r → Bool) → Fin d → Prop) (n : Nat) : Prop :=
  ∃ (k : Nat) (_ : k ≤ n) (p : Fin k → Fin r → Option Bool) (P N : Fin k → Set (Fin d)),
    ∀ a (x : Fin d → Prop), Ω x → ((∀ i, R a i → x i) ↔
      ∀ c, ¬ (∀ u b, p c u = some b → a u = b) ∨
        (∃ i ∈ P c, x i) ∨ (∃ i ∈ N c, ¬ x i))

def BudgetCover (R : (Fin r → Bool) → Fin d → Prop) (n : Nat) : Prop :=
  ∃ (m : Fin d → Nat) (_ : Finset.univ.sum m ≤ n)
    (s : (i : Fin d) → Fin (m i) → Fin r → Option Bool),
    ∀ a i, R a i ↔ ∃ c, ∀ u b, s i c u = some b → a u = b

theorem budget_iff_of_tests (Ω : (Fin d → Prop) → Prop)
    (hTop : Ω (fun _ => True)) (hSingle : ∀ i, Ω (fun j => j ≠ i))
    (R : (Fin r → Bool) → Fin d → Prop) (n : Nat) :
    BudgetCNF Ω R n ↔ BudgetCover R n := by
  classical
  constructor
  · rintro ⟨k, hk, p, P, N, semantics⟩
    let C (i : Fin d) := {c : Fin k // P c = {i} ∧ i ∉ N c}
    let instances : ∀ i, Fintype (C i) := fun _ => Fintype.ofFinite _
    let m (i : Fin d) := Fintype.card (C i)
    let e (i : Fin d) : C i ≃ Fin (m i) := Fintype.equivFin (C i)
    let project (x : (i : Fin d) × C i) : Fin k := x.2.val
    have injective : Function.Injective project := by
      rintro ⟨i, c, hc⟩ ⟨j, c', hc'⟩ eq
      change c = c' at eq
      subst c'
      have hs : ({i} : Set (Fin d)) = {j} := hc.1.symm.trans hc'.1
      have hij : i = j := by
        have hi : i ∈ ({i} : Set (Fin d)) := rfl
        rw [hs] at hi
        exact hi
      subst j
      rfl
    have count : Finset.univ.sum m ≤ n := calc
      Finset.univ.sum m = Fintype.card ((i : Fin d) × C i) := Fintype.card_sigma.symm
      _ ≤ Fintype.card (Fin k) := Fintype.card_le_of_injective project injective
      _ = k := Fintype.card_fin k
      _ ≤ n := hk
    refine ⟨m, count, fun i j => p ((e i).symm j).val, ?_⟩
    intro a i
    constructor
    · intro hRi
      let x : Fin d → Prop := fun j => j ≠ i
      have hf : ¬ (∀ j, R a j → x j) := fun h => h i hRi rfl
      obtain ⟨c, hbad⟩ := not_forall.mp (fun h => hf ((semantics a x (hSingle i)).mpr h))
      have matchA : ∀ u b, p c u = some b → a u = b := by
        by_contra h
        exact hbad (Or.inl h)
      have subP (j : Fin d) (hj : j ∈ P c) : j = i := by
        by_contra h
        exact hbad (Or.inr (Or.inl ⟨j,hj,h⟩))
      have notNeg : i ∉ N c := by
        intro hi
        exact hbad (Or.inr (Or.inr ⟨i,hi,fun h => h rfl⟩))
      have existsPos : ∃ j, j ∈ P c := by
        rcases (semantics a (fun _ => True) hTop).mp (fun _ _ => trivial) c with h | ⟨j,hj,_⟩ | ⟨j,_,hj⟩
        · exact False.elim (h matchA)
        · exact ⟨j,hj⟩
        · exact False.elim (hj trivial)
      obtain ⟨j,hj⟩ := existsPos
      have hi : i ∈ P c := subP j hj ▸ hj
      have sing : P c = {i} := Set.ext (fun j => ⟨subP j, fun h => h.symm ▸ hi⟩)
      let w : C i := ⟨c,sing,notNeg⟩
      refine ⟨e i w, ?_⟩
      simpa only [Equiv.symm_apply_apply] using matchA
    · rintro ⟨j,hA⟩
      let c := (e i).symm j
      by_contra hRi
      have hx (l : Fin d) (hl : R a l) : l ≠ i := by
        rintro rfl
        exact hRi hl
      rcases (semantics a (fun l => l ≠ i) (hSingle i)).mp hx c.val with h | ⟨l,hP,hne⟩ | ⟨l,hN,hn⟩
      · exact h hA
      · rw [c.property.1] at hP
        exact hne hP
      · have he : l = i := not_not.mp hn
        subst l
        exact c.property.2 hN
  · rintro ⟨m, hm, s, cover⟩
    let A := (i : Fin d) × Fin (m i)
    let k := Fintype.card A
    let e : A ≃ Fin k := Fintype.equivFin A
    have hk : k ≤ n := by
      have he : Fintype.card A = Finset.univ.sum m := by simp [A]
      change Fintype.card A ≤ n
      rwa [he]
    refine ⟨k, hk, fun j => s (e.symm j).1 (e.symm j).2,
      fun j => {(e.symm j).1}, fun _ => ∅, ?_⟩
    intro a x _
    constructor
    · intro hx j
      by_cases h : ∀ u b, s (e.symm j).1 (e.symm j).2 u = some b → a u = b
      · exact Or.inr (Or.inl ⟨(e.symm j).1,rfl,hx _ ((cover a _).mpr ⟨_,h⟩)⟩)
      · exact Or.inl h
    · intro hc i hi
      obtain ⟨j,hj⟩ := (cover a i).mp hi
      let ClauseHere (v : A) : Prop :=
        (¬ ∀ u b, s v.1 v.2 u = some b → a u = b) ∨
          (∃ l ∈ ({v.1} : Set (Fin d)), x l) ∨ (∃ l ∈ (∅ : Set (Fin d)), ¬ x l)
      have h : ClauseHere (e.symm (e ⟨i,j⟩)) := hc (e ⟨i,j⟩)
      rw [Equiv.symm_apply_apply] at h
      rcases h with hn | ⟨l,hl,hx⟩ | ⟨l,hl,_⟩
      · exact False.elim (hn hj)
      · exact (show l = i from hl) ▸ hx
      · exact False.elim hl

theorem required_cover_cost {n r d : Nat}
    (h : BudgetCover (fun (_ : Fin r → Bool) (_ : Fin d) => True) n) : d ≤ n := by
  obtain ⟨m, hm, _, cover⟩ := h
  have each (i : Fin d) : 1 ≤ m i := by
    obtain ⟨x,_⟩ := (cover (fun _ => false) i).mp trivial
    exact Nat.one_le_iff_ne_zero.mpr (fun h => by rw [h] at x; exact Fin.elim0 x)
  calc
    d = ∑ _i : Fin d, (1 : Nat) := by simp
    _ ≤ Finset.univ.sum m := Finset.sum_le_sum (fun i _ => each i)
    _ ≤ n := hm

theorem missing_top_budget {Ω : (Fin d → Prop) → Prop}
    (missing : ¬ Ω (fun _ => True)) :
    BudgetCNF Ω (fun (_ : Fin r → Bool) (_ : Fin d) => True) 1 := by
  refine ⟨1, Nat.le_refl _, fun _ _ => none, fun _ => ∅, fun _ => ∅, ?_⟩
  intro a x hx
  constructor
  · intro all
    have eq : x = (fun _ => True) :=
      funext (fun i => propext ⟨fun _ => trivial, fun _ => all i trivial⟩)
    exact False.elim (missing (eq ▸ hx))
  · intro h i _
    have bad := h 0
    simp at bad

theorem missing_single_budget {Ω : (Fin d → Prop) → Prop} (i : Fin d)
    (missing : ¬ Ω (fun j => j ≠ i)) :
    ∃ n < d, BudgetCNF Ω (fun (_ : Fin r → Bool) (_ : Fin d) => True) n := by
  classical
  let U := {j : Fin d // j ≠ i}
  let k := Fintype.card U
  let e : U ≃ Fin k := Fintype.equivFin U
  have less : k < d := by
    have h := Fintype.card_lt_of_injective_not_surjective (fun j : U => j.1)
      Subtype.val_injective (by
        intro surj
        obtain ⟨j,hj⟩ := surj i
        exact j.2 hj)
    simpa [k] using h
  refine ⟨k, less, k, Nat.le_refl _, fun _ _ => none, fun j => {(e.symm j).val}, fun _ => ∅, ?_⟩
  intro a x hx
  constructor
  · intro all j
    exact Or.inr (Or.inl ⟨(e.symm j).val,rfl,all _ trivial⟩)
  · intro clauses l _
    have other (j : Fin d) (hne : j ≠ i) : x j := by
      let q : U := ⟨j,hne⟩
      let ClauseHere (v : U) : Prop :=
        (¬ ∀ u b, (none : Option Bool) = some b → a u = b) ∨
          (∃ l ∈ ({v.val} : Set (Fin d)), x l) ∨ (∃ l ∈ (∅ : Set (Fin d)), ¬ x l)
      have h : ClauseHere (e.symm (e q)) := clauses (e q)
      rw [Equiv.symm_apply_apply] at h
      rcases h with hn | ⟨l,hl,hx⟩ | ⟨l,hl,_⟩
      · exact False.elim (hn (by simp))
      · exact (show l = j from hl) ▸ hx
      · exact False.elim hl
    by_cases hi : l = i
    · subst l
      by_contra hxi
      have eq : x = (fun j => j ≠ i) := by
        funext j
        apply propext
        exact ⟨fun h eq => hxi (eq ▸ h), other j⟩
      exact missing (eq ▸ hx)
    · exact other l hi

theorem universal_budget_iff_tests {d : Nat} (hd : 2 ≤ d)
    (Ω : (Fin d → Prop) → Prop) :
    (∀ (r n : Nat) (R : (Fin r → Bool) → Fin d → Prop),
      BudgetCNF Ω R n → BudgetCover R n) ↔
      Ω (fun _ => True) ∧ ∀ i, Ω (fun j => j ≠ i) := by
  classical
  constructor
  · intro universal
    constructor
    · by_contra h
      have nb : d ≤ 1 := required_cover_cost (universal 0 1 _ (missing_top_budget h))
      omega
    · intro i
      by_contra h
      obtain ⟨n, hn, cert⟩ := missing_single_budget (r := 0) i h
      exact (Nat.not_le_of_gt hn) (required_cover_cost (universal 0 n _ cert))
  · rintro ⟨hTop,hSingle⟩ r n R h
    exact (budget_iff_of_tests Ω hTop hSingle R n).mp h

theorem universal_budget_zero (Ω : (Fin 0 → Prop) → Prop) :
    ∀ (r n : Nat) (R : (Fin r → Bool) → Fin 0 → Prop),
      BudgetCNF Ω R n → BudgetCover R n := by
  intro r n R _
  refine ⟨fun _ => 0, by simp, fun i => Fin.elim0 i, ?_⟩
  intro _ i
  exact Fin.elim0 i

theorem universal_budget_one (Ω : (Fin 1 → Prop) → Prop) :
    (∀ (r n : Nat) (R : (Fin r → Bool) → Fin 1 → Prop),
      BudgetCNF Ω R n → BudgetCover R n) ↔
      Ω (fun i => i ≠ 0) := by
  classical
  constructor
  · intro universal
    by_contra h
    obtain ⟨n,hn,cnf⟩ := missing_single_budget (r := 0) 0 h
    exact (Nat.not_le_of_gt hn) (required_cover_cost (universal 0 n _ cnf))
  · intro hZero r n R h
    obtain ⟨k,hk,p,P,N,sem⟩ := h
    let C := {c : Fin k // (0 : Fin 1) ∉ N c}
    let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
    have hcount : Finset.univ.sum (fun _ : Fin 1 => Fintype.card C) ≤ n := by
      have hc := Fintype.card_le_of_injective (fun c : C => c.val) Subtype.val_injective
      exact (by simpa using hc : Fintype.card C ≤ k).trans hk
    refine ⟨fun _ => Fintype.card C, hcount, fun _ c => p (e.symm c).val, ?_⟩
    intro a i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    let x : Fin 1 → Prop := fun i => i ≠ 0
    have allFalse (i : Fin 1) : ¬ x i := fun h => h (Subsingleton.elim _ _)
    constructor
    · intro hR
      have fail : ¬ ∀ i, R a i → x i := fun h => allFalse 0 (h 0 hR)
      obtain ⟨c,bad⟩ := not_forall.mp fun h => fail ((sem a x hZero).mpr h)
      have notNeg : (0 : Fin 1) ∉ N c :=
        fun hN => bad (Or.inr (Or.inr ⟨0,hN,allFalse 0⟩))
      have matchA : ∀ u b, p c u = some b → a u = b := by
        by_contra hOff
        exact bad (Or.inl hOff)
      let w : C := ⟨c,notNeg⟩
      exact ⟨e w, by simpa only [Equiv.symm_apply_apply] using matchA⟩
    · rintro ⟨j,matchA⟩
      let c := e.symm j
      by_contra notR
      have all (i : Fin 1) (hR : R a i) : x i := by
        have hi : i = 0 := Subsingleton.elim _ _
        exact False.elim (notR (hi ▸ hR))
      rcases (sem a x hZero).mp all c.val with off | ⟨i,_,hx⟩ | ⟨i,hi,_⟩
      · exact off matchA
      · exact allFalse i hx
      · exact c.property ((Subsingleton.elim i 0) ▸ hi)

end PromisedCNFBudget
