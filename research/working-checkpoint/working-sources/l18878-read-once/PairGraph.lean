import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Lattice.Basic

-- Formula, evaluation, and support lemmas from research/ReadOnce.lean.
namespace PnpResearch

inductive Formula (α : Type) where
  | var (x : α)
  | conj (f g : Formula α)
  | disj (f g : Formula α)

namespace Formula

variable {α : Type} [DecidableEq α]

def vars : Formula α → Finset α
  | var x => {x}
  | conj f g | disj f g => f.vars ∪ g.vars

def eval : Formula α → Finset α → Bool
  | var x, s => decide (x ∈ s)
  | conj f g, s => f.eval s && g.eval s
  | disj f g, s => f.eval s || g.eval s

def ReadOnce : Formula α → Prop
  | var _ => True
  | conj f g | disj f g => Disjoint f.vars g.vars ∧ f.ReadOnce ∧ g.ReadOnce

private theorem empty (f : Formula α) : f.eval ∅ = false := by
  induction f <;> simp_all [eval]

private theorem eval_congr (f : Formula α) {s t : Finset α}
    (h : ∀ x ∈ f.vars, x ∈ s ↔ x ∈ t) : f.eval s = f.eval t := by
  induction f with
  | var x =>
    have hx := h x (by simp [vars])
    change decide (x ∈ s) = decide (x ∈ t)
    by_cases hs : x ∈ s
    · have ht := hx.mp hs
      simp [hs, ht]
    · have ht : x ∉ t := fun h => hs (hx.mpr h)
      simp [hs, ht]
  | conj f g ihf ihg | disj f g ihf ihg =>
    have hf := ihf (fun x hx => h x (Finset.mem_union_left _ hx))
    have hg := ihg (fun x hx => h x (Finset.mem_union_right _ hx))
    simp only [eval, hf, hg]

private theorem drop_right (f : Formula α) {a b : α} (hb : b ∉ f.vars) :
    f.eval {a, b} = f.eval {a} := by
  apply eval_congr
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · rfl
    · exact (hb hx).elim
  · exact Or.inl

private theorem drop_left (f : Formula α) {a b : α} (ha : a ∉ f.vars) :
    f.eval {a, b} = f.eval {b} := by
  have swap : ({a, b} : Finset α) = {b, a} := by
    ext x
    simp [or_comm]
  rw [swap]
  exact drop_right f ha

private theorem mem_of_singleton (f : Formula α) {a : α} (h : f.eval {a} = true) :
    a ∈ f.vars := by
  by_contra ha
  have e : f.eval {a} = f.eval ∅ := eval_congr f (by
    intro x hx
    simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro rfl
    exact ha hx)
  rw [e, empty] at h
  contradiction

private theorem cross (f g : Formula α) {a b : α} (hd : Disjoint f.vars g.vars)
    (h : (conj f g).eval {a, b} = true) :
    (a ∈ f.vars ∧ b ∈ g.vars ∧ f.eval {a} = true ∧ g.eval {b} = true)
      ∨ (b ∈ f.vars ∧ a ∈ g.vars ∧ f.eval {b} = true ∧ g.eval {a} = true) := by
  rw [eval, Bool.and_eq_true] at h
  have D := Finset.disjoint_left.mp hd
  by_cases haf : a ∈ f.vars
  · have hvg : g.eval {b} = true := (drop_left g (D haf)).symm.trans h.2
    have hbg := mem_of_singleton g hvg
    have hvf : f.eval {a} = true := (drop_right f (fun hbf => D hbf hbg)).symm.trans h.1
    exact Or.inl ⟨haf, hbg, hvf, hvg⟩
  · have hvf : f.eval {b} = true := (drop_left f haf).symm.trans h.1
    have hbf := mem_of_singleton f hvf
    have hvg : g.eval {a} = true := (drop_right g (D hbf)).symm.trans h.2
    exact Or.inr ⟨hbf, mem_of_singleton g hvg, hvf, hvg⟩

private theorem vars_nonempty (f : Formula α) : f.vars.Nonempty := by
  induction f with
  | var x => exact ⟨x, Finset.mem_singleton_self x⟩
  | conj f g ih _ | disj f g ih _ =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨x, Finset.mem_union_left _ hx⟩

/-- Every nontrivial partition of the variables has a true pair crossing it. -/
def PairConnected (f : Formula α) : Prop :=
  ∀ s t : Finset α, Disjoint s t → s ∪ t = f.vars → s.Nonempty → t.Nonempty →
    ∃ u ∈ s, ∃ v ∈ t, f.eval {u, v} = true

/-- A connected true-pair graph of a read-once formula with false singletons has an AND
at the root and is complete bipartite across the two child supports. -/
theorem connected_true_pairs (f : Formula α) (once : f.ReadOnce)
    (single : ∀ u ∈ f.vars, f.eval {u} = false)
    (incident : ∀ u ∈ f.vars, ∃ v ∈ f.vars, f.eval {u, v} = true)
    (connected : f.PairConnected) :
    ∃ l r : Formula α, f = conj l r ∧ Disjoint l.vars r.vars ∧
      l.vars.Nonempty ∧ r.vars.Nonempty ∧
      ∀ u v : α, f.eval {u, v} = true ↔
        (u ∈ l.vars ∧ v ∈ r.vars) ∨ (v ∈ l.vars ∧ u ∈ r.vars) := by
  cases f with
  | var a =>
    have rejected := single a (by simp [vars])
    simp [eval] at rejected
  | disj l r =>
    have hd := once.1
    obtain ⟨u, hu, v, hv, hot⟩ :=
      connected l.vars r.vars hd rfl (vars_nonempty l) (vars_nonempty r)
    have disjoint := Finset.disjoint_left.mp hd
    have left := single u (Finset.mem_union_left _ hu)
    have right := single v (Finset.mem_union_right _ hv)
    simp only [eval, Bool.or_eq_false_iff] at left right
    simp [eval, drop_right l (fun h => disjoint h hv), drop_left r (disjoint hu),
      left.1, right.2] at hot
  | conj l r =>
    have hd := once.1
    have disjoint := Finset.disjoint_left.mp hd
    have leftSingle {u} (hu : u ∈ l.vars) : l.eval {u} = true := by
      obtain ⟨v, _, hot⟩ := incident u (Finset.mem_union_left _ hu)
      rcases cross l r hd hot with h | h
      · exact h.2.2.1
      · exact (disjoint hu h.2.1).elim
    have rightSingle {v} (hv : v ∈ r.vars) : r.eval {v} = true := by
      obtain ⟨u, _, hot⟩ := incident v (Finset.mem_union_right _ hv)
      rcases cross l r hd hot with h | h
      · exact (disjoint h.1 hv).elim
      · exact h.2.2.2
    have across {u v} (hu : u ∈ l.vars) (hv : v ∈ r.vars) :
        (conj l r).eval {u, v} = true := by
      simp [eval, drop_right l (fun h => disjoint h hv), drop_left r (disjoint hu),
        leftSingle hu, rightSingle hv]
    refine ⟨l, r, rfl, hd, vars_nonempty l, vars_nonempty r, fun u v => ⟨?_, ?_⟩⟩
    · intro hot
      rcases cross l r hd hot with h | h
      · exact Or.inl ⟨h.1, h.2.1⟩
      · exact Or.inr ⟨h.1, h.2.1⟩
    · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
      · exact across hu hv
      · have swap : ({u, v} : Finset α) = {v, u} := by
          ext x
          simp [or_comm]
        rw [swap]
        exact across hv hu

end Formula

end PnpResearch

#print axioms PnpResearch.Formula.connected_true_pairs
