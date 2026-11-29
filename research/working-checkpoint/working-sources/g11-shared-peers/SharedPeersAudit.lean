import PEqualNP.Defs
import SoleOrNeighbourCover

namespace PnpResearch.G11SharedPeers

open SoleOrNeighbourCover

def G : SimpleGraph (Fin 11) := PEqualNP.EdgeOwnership.edgeGraph 11
  [(0, 9), (0, 10), (1, 4), (1, 8), (2, 5), (2, 10), (3, 6), (3, 7),
    (4, 8), (4, 10), (5, 8), (5, 9), (6, 7), (6, 10), (7, 9), (8, 9)]

private instance : DecidableRel G.Adj := by
  unfold G
  infer_instance

def vertex (u : Fin 4) : Fin 11 := u.castLE (by decide)

def available (u v : Fin 4) : Finset (Fin 11) :=
  Finset.univ.filter fun x => x ≠ vertex u ∧ x ≠ vertex v ∧
    ¬G.Adj (vertex u) x ∧ ¬G.Adj (vertex v) x

private def candidates (u v : Fin 4) : List (Fin 11) :=
  (List.finRange 11).filter fun x => decide (x ∈ available u v)

private def independentTest (xs : List (Fin 11)) : Bool :=
  xs.all fun a => xs.all fun b => decide (¬G.Adj a b)

private def coverTest (u v : Fin 4) (xs : List (Fin 11)) : Bool :=
  (List.finRange 11).all fun x =>
    if G.Adj (vertex u) x ∨ G.Adj (vertex v) x then
      xs.any fun y => decide (G.Adj x y)
    else true

private def expected (u v : Fin 4) (S : Finset (Fin 11)) : Prop :=
  (((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) ∧ S = {6, 8}) ∨
    (((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)) ∧ S = {9, 10})

private instance (u v : Fin 4) (S : Finset (Fin 11)) : Decidable (expected u v S) := by
  unfold expected
  infer_instance

private theorem support_check : ∀ (u v : Fin 4), u ≠ v →
    (candidates u v).sublists.all (fun xs =>
      !(independentTest xs && coverTest u v xs) || decide (expected u v xs.toFinset)) = true := by
  decide +kernel

private theorem support_table {u v : Fin 4} (distinct : u ≠ v) {S : Finset (Fin 11)}
    (subset : S ⊆ available u v)
    (independent : ∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b)
    (covers : ∀ x : Fin 11, G.Adj (vertex u) x ∨ G.Adj (vertex v) x → ∃ y ∈ S, G.Adj x y) :
    expected u v S := by
  let xs := (candidates u v).filter fun x => decide (x ∈ S)
  have mem {x : Fin 11} : x ∈ xs ↔ x ∈ S := by
    simp only [xs, candidates, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨subset h, h⟩⟩
  have inTable : xs ∈ (candidates u v).sublists :=
    List.mem_sublists.mpr (List.filter_sublist ..)
  have tab := List.all_eq_true.mp (support_check u v distinct) xs inTable
  have iTrue : independentTest xs = true := by
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    exact decide_eq_true (independent a (mem.mp ha) b (mem.mp hb))
  have cTrue : coverTest u v xs = true := by
    apply List.all_eq_true.mpr
    intro x _
    split_ifs with near
    · obtain ⟨y, hy, inside⟩ := covers x near
      exact List.any_eq_true.mpr ⟨y, mem.mpr hy, decide_eq_true inside⟩
    · rfl
  simp only [iTrue, cTrue, Bool.and_self, Bool.not_true, Bool.false_or] at tab
  have same : xs.toFinset = S := by ext x; simpa using (mem (x := x))
  exact same ▸ of_decide_eq_true tab

/-- The common support of two sole-OR peer signals on an independent input. -/
theorem active_peer_pair {u v : Fin 4} (distinct : u ≠ v) {S : Finset (Fin 11)}
    {first second : Finset (Fin 11) → Bool}
    {postA postB : Finset (Fin 11) → Bool → Bool}
    (factorsA : FactorsThroughOr G (vertex u) first postA)
    (factorsB : FactorsThroughOr G (vertex v) second postB)
    (monoA : ∀ {X Y}, X ⊆ Y → first X = true → first Y = true)
    (monoB : ∀ {X Y}, X ⊆ Y → second X = true → second Y = true)
    (offA : vertex u ∉ S) (offB : vertex v ∉ S)
    (independent : ¬hasEdge G S) (onA : first S = true) (onB : second S = true) :
    (((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) ∧ S = {6, 8}) ∨
      (((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)) ∧ S = {9, 10}) := by
  have covers (x : Fin 11) (near : G.Adj (vertex u) x ∨ G.Adj (vertex v) x) :
      ∃ y ∈ S, G.Adj x y := by
    rcases near with a | b
    · exact peer_covers_neighbours G factorsA monoA offA independent onA x a
    · exact peer_covers_neighbours G factorsB monoB offB independent onB x b
  have subset : S ⊆ available u v := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ x, (fun h => offA (h ▸ hx)), (fun h => offB (h ▸ hx)), ?_, ?_⟩
    · intro near
      obtain ⟨y, hy, edge⟩ := covers x (Or.inl near)
      exact independent ⟨x, hx, y, hy, edge⟩
    · intro near
      obtain ⟨y, hy, edge⟩ := covers x (Or.inr near)
      exact independent ⟨x, hx, y, hy, edge⟩
  exact support_table distinct subset
    (fun a ha b hb edge => independent ⟨a, ha, b, hb, edge⟩) covers

end PnpResearch.G11SharedPeers

#print axioms PnpResearch.G11SharedPeers.active_peer_pair
