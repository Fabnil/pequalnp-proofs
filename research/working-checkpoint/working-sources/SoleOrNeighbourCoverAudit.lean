import Mathlib.Combinatorics.SimpleGraph.Finite

namespace SoleOrNeighbourCover

variable {V : Type*} [DecidableEq V]

def hasEdge (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, G.Adj a b

-- The postprocessor sees the vertex z only through its OR with the peer signal.
def FactorsThroughOr (G : SimpleGraph V) (z : V) (peer : Finset V → Bool)
    (post : Finset V → Bool → Bool) : Prop :=
  ∀ S, hasEdge G S ↔ post (S.erase z) (decide (z ∈ S) || peer (S.erase z)) = true

private theorem saturation {G : SimpleGraph V} {z : V} {peer : Finset V → Bool}
    {post : Finset V → Bool → Bool} (factors : FactorsThroughOr G z peer post)
    {T : Finset V} (hz : z ∉ T) (on : peer T = true) :
    hasEdge G T ↔ hasEdge G (insert z T) := by
  have left := factors T
  have right := factors (insert z T)
  rw [Finset.erase_eq_of_notMem hz] at left
  rw [Finset.erase_insert_eq_erase, Finset.erase_eq_of_notMem hz] at right
  simp only [on, Bool.or_true, Finset.mem_insert, true_or, decide_true] at left right
  exact left.trans right.symm

theorem peer_covers_neighbours (G : SimpleGraph V) {z : V} {peer : Finset V → Bool}
    {post : Finset V → Bool → Bool} (factors : FactorsThroughOr G z peer post)
    (mono : ∀ {S T}, S ⊆ T → peer S = true → peer T = true)
    {S : Finset V} (off : z ∉ S) (independent : ¬ hasEdge G S) (on : peer S = true) :
    ∀ v, G.Adj z v → ∃ u ∈ S, G.Adj v u := by
  intro v neighbour
  have zv : z ≠ v := fun e => G.loopless.irrefl v (e ▸ neighbour)
  let T := insert v S
  have zoff : z ∉ T := by simp [T, zv, off]
  have sat : peer T = true := mono (fun _ h => Finset.mem_insert_of_mem h) on
  have extended : hasEdge G (insert z T) :=
    ⟨z, Finset.mem_insert_self .., v, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), neighbour⟩
  obtain ⟨a, ha, b, hb, ab⟩ := (saturation factors zoff sat).mpr extended
  change a ∈ insert v S at ha
  change b ∈ insert v S at hb
  rcases Finset.mem_insert.mp ha with ha | ha <;>
    rcases Finset.mem_insert.mp hb with hb | hb
  · exact (G.loopless.irrefl v (by simpa only [ha, hb] using ab)).elim
  · exact ⟨b, hb, by simpa only [ha] using ab⟩
  · exact ⟨a, ha, by simpa only [hb] using ab.symm⟩
  · exact (independent ⟨a, ha, b, hb, ab⟩).elim

theorem peer_false_on_singletons (G : SimpleGraph V) {z : V} {peer : Finset V → Bool}
    {post : Finset V → Bool → Bool} (factors : FactorsThroughOr G z peer post)
    (mono : ∀ {S T}, S ⊆ T → peer S = true → peer T = true)
    (noTwoCommon : ∀ {x y a b}, x ≠ y → a ≠ b → G.Adj x a → G.Adj x b →
      G.Adj y a → G.Adj y b → False)
    {a b : V} (ab : a ≠ b) (za : G.Adj z a) (zb : G.Adj z b)
    (y : V) (zy : z ≠ y) : peer {y} = false := by
  cases h : peer {y}
  · rfl
  · exfalso
    have independent : ¬ hasEdge G {y} := by
      rintro ⟨p, hp, q, hq, pq⟩
      rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq] at pq
      exact G.loopless.irrefl y pq
    have reach := peer_covers_neighbours G factors mono (by simpa using zy) independent h
    obtain ⟨p, hp, ap⟩ := reach a za
    obtain ⟨q, hq, bq⟩ := reach b zb
    rw [Finset.mem_singleton.mp hp] at ap
    rw [Finset.mem_singleton.mp hq] at bq
    exact noTwoCommon zy ab za zb ap.symm bq.symm

theorem peer_on_independent_set_ge_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : V} {peer : Finset V → Bool} {post : Finset V → Bool → Bool}
    (factors : FactorsThroughOr G z peer post)
    (mono : ∀ {S T}, S ⊆ T → peer S = true → peer T = true)
    (noTwoCommon : ∀ {x y a b}, x ≠ y → a ≠ b → G.Adj x a → G.Adj x b →
      G.Adj y a → G.Adj y b → False)
    {S : Finset V} (off : z ∉ S) (independent : ¬ hasEdge G S) (on : peer S = true) :
    G.degree z ≤ S.card := by
  classical
  have covers := peer_covers_neighbours G factors mono off independent on
  have near (a : G.neighborFinset z) : G.Adj z a.val :=
    (G.mem_neighborFinset z a.val).mp a.property
  have each (a : G.neighborFinset z) : ∃ b : S, G.Adj a.val b.val := by
    obtain ⟨b, hb, adj⟩ := covers a.val (near a)
    exact ⟨⟨b, hb⟩, adj⟩
  let f (a : G.neighborFinset z) : S := Classical.choose (each a)
  have adj (a : G.neighborFinset z) : G.Adj a.val (f a).val := Classical.choose_spec (each a)
  have inj : Function.Injective f := by
    intro a b same
    apply Subtype.ext
    by_contra distinct
    have different : z ≠ (f a).val := by
      intro e
      apply off
      simpa only [e] using (f a).property
    have adjb := adj b
    rw [← same] at adjb
    exact noTwoCommon different distinct (near a) (near b) (adj a).symm adjb.symm
  change (G.neighborFinset z).card ≤ S.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

end SoleOrNeighbourCover

#print axioms SoleOrNeighbourCover.peer_covers_neighbours
#print axioms SoleOrNeighbourCover.peer_false_on_singletons
#print axioms SoleOrNeighbourCover.peer_on_independent_set_ge_degree
