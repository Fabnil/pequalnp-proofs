namespace PEqualNP.Outside.L_lib_2696.Quot

open Relation

variable {α : Type*} {edge : α → α → Prop} {f : α → Bool}

theorem reach_closed (hclosed : ∀ a b, edge a b → f b = true → f a = true)
    {a b : α} (path : ReflTransGen edge a b) (hb : f b = true) : f a = true := by
  induction path with
  | refl => exact hb
  | tail _ step ih => exact ih (hclosed _ _ step hb)

variable [Fintype α]

private noncomputable def representative (q : Model edge) (i : Fin q.t) : α :=
  Classical.choose (q.onto i)

private theorem index_representative (q : Model edge) (i : Fin q.t) :
    q.index (representative q i) = i := Classical.choose_spec (q.onto i)

noncomputable def asIdeal (q : Model edge) (f : α → Bool) : Finset (Fin q.t) :=
  Finset.univ.filter (fun i => f (representative q i) = true)

def asBits (q : Model edge) (T : Finset (Fin q.t)) (a : α) : Bool :=
  decide (q.index a ∈ T)

theorem asBits_eq_true (q : Model edge) (T : Finset (Fin q.t)) (a : α) :
    asBits q T a = true ↔ q.index a ∈ T := by simp [asBits]

private theorem mem_asIdeal_rep (q : Model edge) (f : α → Bool) (i : Fin q.t) :
    i ∈ asIdeal q f ↔ f (representative q i) = true := by simp [asIdeal]

theorem mem_asIdeal (q : Model edge) (hclosed : ∀ a b, edge a b → f b = true → f a = true)
    (a : α) : q.index a ∈ asIdeal q f ↔ f a = true := by
  rw [mem_asIdeal_rep]
  have both := (q.same (representative q (q.index a)) a).mp (index_representative q _)
  exact ⟨reach_closed hclosed both.2, reach_closed hclosed both.1⟩

theorem asIdeal_isIdeal (q : Model edge)
    (hclosed : ∀ a b, edge a b → f b = true → f a = true) : Base.ideal q.R (asIdeal q f) := by
  intro i j ij hj
  rw [mem_asIdeal_rep] at hj ⊢
  have path : ReflTransGen edge (representative q i) (representative q j) :=
    (q.reach _ _).mp (by simpa only [index_representative] using ij)
  exact reach_closed hclosed path hj

theorem closed_asBits (q : Model edge) {T : Finset (Fin q.t)} (hI : Base.ideal q.R T) :
    ∀ a b, edge a b → asBits q T b = true → asBits q T a = true := by
  intro a b edgeAB hb
  rw [asBits_eq_true] at hb ⊢
  exact hI _ _ ((q.reach _ _).mpr (.single edgeAB)) hb

theorem asBits_asIdeal (q : Model edge)
    (hclosed : ∀ a b, edge a b → f b = true → f a = true) : asBits q (asIdeal q f) = f := by
  funext a
  have h := (asBits_eq_true q (asIdeal q f) a).trans (mem_asIdeal q hclosed a)
  cases left : asBits q (asIdeal q f) a <;> cases right : f a <;> simp_all

theorem asIdeal_asBits (q : Model edge) (T : Finset (Fin q.t)) : asIdeal q (asBits q T) = T := by
  apply Finset.ext
  intro i
  rw [mem_asIdeal_rep, asBits_eq_true, index_representative]

end PEqualNP.Outside.L_lib_2696.Quot
