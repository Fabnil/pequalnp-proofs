import ResolutionWidthTripleCover

namespace PEqualNP.ResolutionCover.Expansion

open PEqualNP.Search.Helpers
open scoped BigOperators

variable {m n : Nat}

/-- Each numbered edge is counted once, including when two edges have the same endpoints. -/
def boundary (G : EdgeGraph m n) (U : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter (fun e => ¬ ((G.ends e).1 ∈ U ↔ (G.ends e).2 ∈ U))

theorem mem_boundary {G : EdgeGraph m n} {U : Finset (Fin m)} {e : Fin n} :
    e ∈ boundary G U ↔ ¬ ((G.ends e).1 ∈ U ↔ (G.ends e).2 ∈ U) := by
  simp [boundary]

def Expands (G : EdgeGraph m n) (D : Nat) : Prop :=
  ∀ U : Finset (Fin m), 2*U.card ≤ m → U.card ≤ D*(boundary G U).card

private noncomputable def component (G : EdgeGraph m n) (S : Finset (Fin n)) (v : Fin m) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun w => G.Reach S v w)

private theorem mem_component {G : EdgeGraph m n} {S : Finset (Fin n)} {u v : Fin m} :
    v ∈ component G S u ↔ G.Reach S u v := by simp [component]

private noncomputable def components (G : EdgeGraph m n) (S : Finset (Fin n)) :
    Finset (Finset (Fin m)) :=
  Finset.univ.image (component G S)

private theorem mem_components {G : EdgeGraph m n} {S : Finset (Fin n)}
    {U : Finset (Fin m)} : U ∈ components G S ↔ ∃ v, component G S v = U := by
  simp [components]

private theorem component_eq_of_mem {G : EdgeGraph m n} {S : Finset (Fin n)} {v w : Fin m}
    (reaches : w ∈ component G S v) : component G S v = component G S w := by
  have path := mem_component.mp reaches
  ext u
  simp only [mem_component]
  exact ⟨fun a => (reach_symm path).trans a, fun b => path.trans b⟩

private theorem component_of_member {G : EdgeGraph m n} {S : Finset (Fin n)}
    {U : Finset (Fin m)} {v : Fin m} (part : U ∈ components G S) (hv : v ∈ U) :
    U = component G S v := by
  obtain ⟨w, rfl⟩ := mem_components.mp part
  exact component_eq_of_mem hv

private theorem component_card_sum (G : EdgeGraph m n) (S : Finset (Fin n)) :
    (∑ U ∈ components G S, U.card) = m := by
  have pairwise : (↑(components G S) : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro U hU V hV different
    apply Finset.disjoint_left.mpr
    intro v inU inV
    exact different ((component_of_member hU inU).trans (component_of_member hV inV).symm)
  have union : (components G S).biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    exact Finset.mem_biUnion.mpr ⟨component G S v, mem_components.mpr ⟨v,rfl⟩,
      mem_component.mpr Relation.ReflTransGen.refl⟩
  simpa only [id_eq, union, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_biUnion pairwise).symm

private theorem component_boundary_subset {G : EdgeGraph m n} {S : Finset (Fin n)}
    {U : Finset (Fin m)} (part : U ∈ components G S) : boundary G U ⊆ S := by
  intro e crosses
  by_contra outside
  have edge : G.Adj S (G.ends e).1 (G.ends e).2 :=
    ⟨e,outside,Or.inl (Prod.eta _)⟩
  have path : G.Reach S (G.ends e).1 (G.ends e).2 := Relation.ReflTransGen.single edge
  obtain ⟨v,rfl⟩ := mem_components.mp part
  apply mem_boundary.mp crosses
  simp only [mem_component]
  exact ⟨fun h => h.trans path, fun h => h.trans (reach_symm path)⟩

private theorem crossing_components_le (G : EdgeGraph m n) (S : Finset (Fin n)) (e : Fin n) :
    ((components G S).filter (fun U => e ∈ boundary G U)).card ≤ 2 := by
  have sub : (components G S).filter (fun U => e ∈ boundary G U) ⊆
      {component G S (G.ends e).1, component G S (G.ends e).2} := by
    intro U inside
    obtain ⟨part,crosses⟩ := Finset.mem_filter.mp inside
    by_cases left : (G.ends e).1 ∈ U
    · exact Finset.mem_insert.mpr (Or.inl (component_of_member part left))
    · have right : (G.ends e).2 ∈ U := by
        by_contra missing
        exact (mem_boundary.mp crosses) (by simp [left,missing])
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (component_of_member part right)))
  exact (Finset.card_le_card sub).trans Finset.card_le_two

private theorem component_cut_sum (G : EdgeGraph m n) (S : Finset (Fin n)) :
    (∑ U ∈ components G S, (boundary G U).card) ≤ 2*S.card := by
  calc
    _ = ∑ U ∈ components G S, (S.filter (fun e => e ∈ boundary G U)).card := by
      apply Finset.sum_congr rfl
      intro U part
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun hit => ⟨component_boundary_subset part hit, hit⟩, And.right⟩
    _ = ∑ U ∈ components G S, ∑ e ∈ S, if e ∈ boundary G U then 1 else 0 := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ e ∈ S, ∑ U ∈ components G S, if e ∈ boundary G U then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ S, ((components G S).filter (fun U => e ∈ boundary G U)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ ≤ ∑ _e ∈ S, 2 := Finset.sum_le_sum (fun e _ => crossing_components_le G S e)
    _ = 2*S.card := by simp [Nat.mul_comm]

/-- After deleting fewer than m/(2D) edges, some component still contains a majority. -/
theorem majority_of_expansion {G : EdgeGraph m n} {D : Nat} (expand : Expands G D)
    (S : Finset (Fin n)) (bound : 2*D*S.card < m) : ∃ v, G.BigComp S v := by
  by_contra! none
  have small (U : Finset (Fin m)) (part : U ∈ components G S) : 2*U.card ≤ m := by
    obtain ⟨v,rfl⟩ := mem_components.mp part
    exact Nat.le_of_not_gt (none v)
  have total : m ≤ 2*D*S.card := by
    calc
      m = ∑ U ∈ components G S, U.card := (component_card_sum G S).symm
      _ ≤ ∑ U ∈ components G S, D*(boundary G U).card :=
        Finset.sum_le_sum (fun U part => expand U (small U part))
      _ = D*(∑ U ∈ components G S, (boundary G U).card) := by rw [Finset.mul_sum]
      _ ≤ D*(2*S.card) := Nat.mul_le_mul_left _ (component_cut_sum G S)
      _ = 2*D*S.card := by ring
  exact (Nat.not_lt_of_ge total) bound

/-- The number of numbered edges, counted with multiplicity, is at most 3m/2. -/
theorem edge_count_le_of_degree {G : EdgeGraph m n}
    (degree : ∀ v, (G.incident v).card ≤ 3) : 2*n ≤ 3*m := by
  have twice : (∑ v, (G.incident v).card) = 2*n := by
    simpa [tcount] using sum_tcount G (fun _ => true)
  rw [← twice]
  calc
    _ ≤ ∑ _v : Fin m, 3 := Finset.sum_le_sum (fun v _ => degree v)
    _ = 3*m := by simp [Nat.mul_comm]

end PEqualNP.ResolutionCover.Expansion
