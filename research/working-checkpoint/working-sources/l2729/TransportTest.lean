import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2729.Base

abbrev V (l r u : Nat) := Fin l ⊕ (Fin u ⊕ Fin r)
abbrev Edge (l r u : Nat) := V l r u × V l r u
abbrev Hid {l r u : Nat} (G : Finset (Edge l r u)) := Bool × (Fin u ⊕ ↥G)
abbrev World {l r u : Nat} (G : Finset (Edge l r u)) := (Fin l ⊕ Fin r) ⊕ Hid G

def src {l r u : Nat} (i : Fin l) : V l r u := Sum.inl i
def mid {l r u : Nat} (i : Fin u) : V l r u := Sum.inr (Sum.inl i)
def snk {l r u : Nat} (j : Fin r) : V l r u := Sum.inr (Sum.inr j)

def Boundary {l r u : Nat} (G : Finset (Edge l r u)) : Prop :=
  ∀ e ∈ G, (∀ i, e.2 ≠ src i) ∧ (∀ j, e.1 ≠ snk j)

def out {l r u : Nat} (F : Finset (Edge l r u)) (v : V l r u) : Nat :=
  (F.filter (fun e => e.1 = v)).card

def inc {l r u : Nat} (F : Finset (Edge l r u)) (v : V l r u) : Nat :=
  (F.filter (fun e => e.2 = v)).card

def Route {l r u : Nat} (F : Finset (Edge l r u)) (S : Finset (Fin l))
    (T : Finset (Fin r)) : Prop :=
  ∀ v : V l r u, inc F v ≤ 1 ∧ out F v ≤ 1 ∧
    out F v + (if v ∈ T.image snk then 1 else 0) =
      inc F v + (if v ∈ S.image src then 1 else 0)

def lift {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) : V l r u → World G
  | Sum.inl i => Sum.inl (Sum.inl i)
  | Sum.inr (Sum.inl i) => Sum.inr (b, Sum.inl i)
  | Sum.inr (Sum.inr j) => Sum.inl (Sum.inr j)

def arc {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) (e : ↥G) : World G :=
  Sum.inr (b, Sum.inr e)

def start {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) (e : ↥G) : World G :=
  if b then lift b e.val.2 else lift b e.val.1

def finish {l r u : Nat} {G : Finset (Edge l r u)} (b : Bool) (e : ↥G) : World G :=
  if b then lift b e.val.1 else lift b e.val.2

def Adj {l r u : Nat} {G : Finset (Edge l r u)} (v w : World G) : Prop :=
  (∃ b e, v = start b e ∧ w = arc b e) ∨ (∃ b e, v = arc b e ∧ w = finish b e)

def Use {l r u : Nat} {G : Finset (Edge l r u)} (S : Finset (Fin l)) (T : Finset (Fin r))
    (H : Finset (Hid G)) : World G → Prop :=
  Sum.elim (Sum.elim (fun i => i ∈ S) (fun j => j ∈ T)) (fun h => h ∈ H)

theorem lift_ne_arc {l r u : Nat} {G : Finset (Edge l r u)} (a b : Bool)
    (v : V l r u) (e : ↥G) : (lift (G:=G) a v) ≠ arc b e := by
  rcases v with i | i | j <;> simp [lift,arc]

theorem lift_injective {l r u : Nat} {G : Finset (Edge l r u)} (a : Bool) :
    Function.Injective (lift (G:=G) a) := by
  rintro (i | i | i) (j | j | j) he <;> simp [lift] at he ⊢ <;> assumption

theorem arc_eq {l r u : Nat} {G : Finset (Edge l r u)} {a b : Bool} {e f : ↥G}
    (he : arc a e = arc b f) : a = b ∧ e = f := by
  simpa only [arc, Sum.inr.injEq, Prod.mk.injEq] using he

end PEqualNP.Outside.L_lib_2729.Base
namespace PEqualNP.Outside.L_lib_2729.Det

def Good {α : Type*} (use : α → Prop) (adj : α → α → Prop) (π : Equiv.Perm α) : Prop :=
  ∀ i, (use i → adj i (π i)) ∧ (¬use i → π i = i)

theorem preserves {α : Type*} {use : α → Prop} {adj : α → α → Prop} {π : Equiv.Perm α}
    (h : Good use adj π) (i : α) : use (π i) ↔ use i := by
  classical
  constructor
  · intro hi
    by_contra hn
    exact hn (by simpa only [(h i).2 hn] using hi)
  · intro hi
    by_contra hn
    have eq : π i = i := π.injective ((h (π i)).2 hn)
    exact hn (by simpa only [eq] using hi)

theorem good_unique_of_successor {α : Type*} {use : α → Prop} {adj : α → α → Prop}
    (hOut : ∀ i, use i → ∃! j, use j ∧ adj i j)
    {π σ : Equiv.Perm α} (hp : Good use adj π) (hs : Good use adj σ) : π = σ := by
  classical
  apply Equiv.ext
  intro i
  by_cases hi : use i
  · obtain ⟨j, _, unique⟩ := hOut i hi
    exact (unique _ ⟨(preserves hp i).mpr hi, (hp i).1 hi⟩).trans
      (unique _ ⟨(preserves hs i).mpr hi, (hs i).1 hi⟩).symm
  · exact ((hp i).2 hi).trans ((hs i).2 hi).symm

theorem exists_good_of_unique {α : Type*} {use : α → Prop} {adj : α → α → Prop}
    (hOut : ∀ i, use i → ∃! j, use j ∧ adj i j)
    (hIn : ∀ j, use j → ∃! i, use i ∧ adj i j) : ∃ π : Equiv.Perm α, Good use adj π := by
  classical
  let next (i : α) := if hi : use i then Classical.choose ((hOut i hi).exists) else i
  have nextOf (i : α) (hi : use i) : use (next i) ∧ adj i (next i) := by
    simpa only [next, dite_eq_left hi] using Classical.choose_spec ((hOut i hi).exists)
  have nextOfNot (i : α) (hi : ¬use i) : next i = i := by
    simp only [next, dite_eq_right hi]
  have nextUses (i : α) : use (next i) ↔ use i := by
    constructor
    · intro h
      by_contra hi
      exact hi (by simpa only [nextOfNot i hi] using h)
    · exact fun hi => (nextOf i hi).1
  have next_injective : Function.Injective next := by
    intro i j eq
    by_cases hi : use i
    · have hj : use j := (nextUses j).mp (eq ▸ (nextOf i hi).1)
      obtain ⟨k, _, unique⟩ := hIn (next j) (nextOf j hj).1
      exact (unique i ⟨hi, eq ▸ (nextOf i hi).2⟩).trans
        (unique j ⟨hj, (nextOf j hj).2⟩).symm
    · have hj : ¬use j := fun h => hi ((nextUses i).mp (eq.symm ▸ (nextOf j h).1))
      simpa only [nextOfNot i hi, nextOfNot j hj] using eq
  have next_surjective : Function.Surjective next := by
    intro j
    by_cases hj : use j
    · obtain ⟨i, ⟨hi, edge⟩, _⟩ := hIn j hj
      obtain ⟨k, _, unique⟩ := hOut i hi
      exact ⟨i, (unique _ (nextOf i hi)).trans (unique _ ⟨hj, edge⟩).symm⟩
    · exact ⟨j, nextOfNot j hj⟩
  exact ⟨Equiv.ofBijective next ⟨next_injective, next_surjective⟩,
    fun i => ⟨fun hi => (nextOf i hi).2, nextOfNot i⟩⟩

theorem nonzero_iff {α : Type*} [Fintype α] {K : Type*} [Field K]
    (use : α → Prop) (adj : α → α → Prop)
    (unique : ∀ π σ, Good use adj π → Good use adj σ → π = σ) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     (Matrix.det fun i j : α => if use i then (if adj i j then (1 : K) else 0)
      else (if i = j then 1 else 0)) ≠ 0) ↔ ∃ π, Good use adj π := by
  classical
  let A : Matrix α α K := fun i j => if use i then (if adj i j then 1 else 0)
    else (if i = j then 1 else 0)
  let term (π : Equiv.Perm α) : K :=
    ((Equiv.Perm.sign π : ℤ) : K) * ∏ i, A i (π i)
  have expand : A.det = ∑ π : Equiv.Perm α, term π := calc
    A.det = A.transpose.det := (Matrix.det_transpose A).symm
    _ = _ := by simp only [Matrix.det_apply', Matrix.transpose_apply, term]
  have good_product (π : Equiv.Perm α) (hπ : Good use adj π) : ∏ i, A i (π i) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : use i
    · simp [A, hi, (hπ i).1 hi]
    · simp [A, hi, (hπ i).2 hi]
  have bad_term (π : Equiv.Perm α) (hπ : ¬Good use adj π) : term π = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hπ
    have zero : A i (π i) = 0 := by
      by_cases h : use i
      · have edge : ¬adj i (π i) := fun a => hi ⟨fun _ => a, fun hn => (hn h).elim⟩
        simp [A, h, edge]
      · have fix : ¬i = π i := fun eq => hi ⟨fun hu => (h hu).elim, fun _ => eq.symm⟩
        simp [A, h, fix]
    have zero_prod : ∏ j, A j (π j) = 0 :=
      Finset.prod_eq_zero (f := fun j => A j (π j)) (Finset.mem_univ i) zero
    simp only [term, zero_prod, mul_zero]
  change A.det ≠ 0 ↔ ∃ π, Good use adj π
  constructor
  · intro h
    by_contra none
    apply h
    rw [expand]
    exact Finset.sum_eq_zero fun π _ => bad_term π (fun hπ => none ⟨π, hπ⟩)
  · rintro ⟨π, hπ⟩
    rw [expand, Finset.sum_eq_single_of_mem π (Finset.mem_univ π)]
    · change ((Equiv.Perm.sign π : ℤ) : K) * (∏ i, A i (π i)) ≠ 0
      rw [good_product _ hπ, mul_one]
      exact (Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign π)).ne_zero
    · intro σ _ hσ
      exact bad_term σ (fun hg => hσ (unique σ π hg hπ))

end PEqualNP.Outside.L_lib_2729.Det
namespace PEqualNP.Outside.L_lib_2729.Transport

open Base Det

variable {l r u : Nat}

abbrev Index (G : Finset (Edge l r u)) :=
  (Fin l ⊕ Fin r) ⊕ Fin (2*(u+G.card))

noncomputable def hidIndex (G : Finset (Edge l r u)) : Hid G ≃ Fin (2*(u+G.card)) :=
  (Fintype.equivFin (Hid G)).trans (finCongr (by
    simp [Hid,Fintype.card_prod,Fintype.card_sum]))

noncomputable def worldIndex (G : Finset (Edge l r u)) : World G ≃ Index G :=
  Equiv.sumCongr (Equiv.refl _) (hidIndex G)

noncomputable def matrix (G : Finset (Edge l r u)) : Matrix (Index G) (Index G) Bool :=
  fun i j => @decide (Adj ((worldIndex G).symm i) ((worldIndex G).symm j))
    (Classical.propDecidable _)

def Used {k : Nat} (S : Finset (Fin l)) (T : Finset (Fin r)) (H : Finset (Fin k)) :
    (Fin l ⊕ Fin r) ⊕ Fin k → Prop :=
  Sum.elim (Sum.elim (fun i => i ∈ S) (fun j => j ∈ T)) (fun h => h ∈ H)

theorem matrix_true (G : Finset (Edge l r u)) (i j : Index G) :
    matrix G i j = true ↔ Adj ((worldIndex G).symm i) ((worldIndex G).symm j) := by
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem used_index (G : Finset (Edge l r u)) (S : Finset (Fin l)) (T : Finset (Fin r))
    (H : Finset (Fin (2*(u+G.card)))) (w : World G) :
    Used S T H (worldIndex G w) ↔ Use S T (H.map (hidIndex G).symm.toEmbedding) w := by
  cases w with
  | inl w => cases w <;> rfl
  | inr h =>
      change hidIndex G h ∈ H ↔ h ∈ H.map (hidIndex G).symm.toEmbedding
      constructor
      · intro hh
        exact Finset.mem_map.mpr ⟨hidIndex G h,hh,(hidIndex G).symm_apply_apply h⟩
      · intro hh
        obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hh
        change (hidIndex G).symm i = h at he
        rw [← he,(hidIndex G).apply_symm_apply]
        exact hi

theorem good_index (G : Finset (Edge l r u)) (S : Finset (Fin l)) (T : Finset (Fin r))
    (H : Finset (Fin (2*(u+G.card)))) (π : Equiv.Perm (Index G)) :
    Good (Used S T H) (fun i j => matrix G i j = true) π ↔
      Good (Use S T (H.map (hidIndex G).symm.toEmbedding)) Adj
        ((worldIndex G).symm.permCongr π) := by
  let e := worldIndex G
  constructor
  · intro h w
    constructor
    · intro uw
      have mid := (h (e w)).1 ((used_index G S T H w).mpr uw)
      have hh := (matrix_true G (e w) (π (e w))).mp mid
      simpa only [e,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.symm_apply_apply] using hh
    · intro uw
      have eq := (h (e w)).2 (fun hp => uw ((used_index G S T H w).mp hp))
      simpa only [e,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.symm_apply_apply] using
        congrArg e.symm eq
  · intro h i
    obtain ⟨w,rfl⟩ := e.surjective i
    constructor
    · intro uw
      apply (matrix_true G _ _).mpr
      have hh := (h w).1 ((used_index G S T H w).mp uw)
      simpa only [e,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.symm_apply_apply] using hh
    · intro uw
      have eq := (h w).2 (fun hp => uw ((used_index G S T H w).mpr hp))
      simpa only [e,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply] using
        congrArg e eq

def accepts {K : Type*} [Field K] (G : Finset (Edge l r u)) (S : Finset (Fin l))
    (T : Finset (Fin r)) (H : Finset (Fin (2*(u+G.card)))) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Matrix.det (fun i j : Index G =>
    if Used S T H i then (if matrix G i j then (1 : K) else 0)
    else (if i = j then 1 else 0))) ≠ 0

theorem accepts_iff {K : Type*} [Field K] (G : Finset (Edge l r u))
    (S : Finset (Fin l)) (T : Finset (Fin r)) (H : Finset (Fin (2*(u+G.card))))
    (uniq : ∀ π σ,
      Good (Use S T (H.map (hidIndex G).symm.toEmbedding)) Adj π →
      Good (Use S T (H.map (hidIndex G).symm.toEmbedding)) Adj σ → π = σ) :
    accepts (K:=K) G S T H ↔ ∃ π : Equiv.Perm (World G),
      Good (Use S T (H.map (hidIndex G).symm.toEmbedding)) Adj π := by
  have eqcov : ∀ π σ, Good (Used S T H) (fun i j => matrix G i j = true) π →
      Good (Used S T H) (fun i j => matrix G i j = true) σ → π = σ := by
    intro π σ hp hs
    apply (worldIndex G).symm.permCongr.injective
    exact uniq _ _ ((good_index G S T H π).mp hp) ((good_index G S T H σ).mp hs)
  calc
    _ ↔ ∃ π : Equiv.Perm (Index G), Good (Used S T H) (fun i j => matrix G i j = true) π :=
      Det.nonzero_iff (K:=K) _ _ eqcov
    _ ↔ _ := by
      constructor
      · rintro ⟨π,hp⟩
        exact ⟨_,(good_index G S T H π).mp hp⟩
      · rintro ⟨π,hp⟩
        obtain ⟨σ,rfl⟩ := (worldIndex G).symm.permCongr.surjective π
        exact ⟨σ,(good_index G S T H σ).mpr hp⟩

theorem map_back (G : Finset (Edge l r u)) (H : Finset (Hid G)) :
    (H.map (hidIndex G).toEmbedding).map (hidIndex G).symm.toEmbedding = H := by
  ext x
  simp [Finset.mem_map]

end PEqualNP.Outside.L_lib_2729.Transport
