import PEqualNP.Defs

namespace AffineLeafRoute

variable {E : Type}

def next (tree : List Bool → Option E) (answer : E → Bool) (path : List Bool) : List Bool :=
  (tree path).elim path (fun edge => path ++ [answer edge])

def route (tree : List Bool → Option E) (answer : E → Bool) (fuel : ℕ) : List Bool :=
  (List.range fuel).foldl (fun path _ => next tree answer path) []

def Agrees (tree : List Bool → Option E) (answer : E → Bool) (path : List Bool) : Prop :=
  ∀ before edge bit, tree before = some edge → before ++ [bit] <+: path → answer edge = bit

private theorem route_succ (tree : List Bool → Option E) (answer : E → Bool) (fuel : ℕ) :
    route tree answer (fuel + 1) = next tree answer (route tree answer fuel) := by
  simp [route, List.range_succ, List.foldl_append]

private theorem agrees_of_prefix {tree : List Bool → Option E} {answer : E → Bool}
    {path extended : List Bool} (h : Agrees tree answer extended) (hsub : path <+: extended) :
    Agrees tree answer path :=
  fun p e b hnode hp => h p e b hnode (hp.trans hsub)

private theorem agrees_next {tree : List Bool → Option E} {answer : E → Bool}
    {path : List Bool} (h : Agrees tree answer path) : Agrees tree answer (next tree answer path) := by
  cases hn : tree path with
  | none => simpa [next, hn] using h
  | some newEdge =>
    intro before edge bit hnode hp
    simp only [next, hn, Option.elim] at hp
    by_cases short : (before ++ [bit]).length ≤ path.length
    · exact h before edge bit hnode
        (List.prefix_of_prefix_length_le hp (List.prefix_append _ _) short)
    · have hlen : (path ++ [answer newEdge]).length ≤ (before ++ [bit]).length := by
        simpa using Nat.succ_le_of_lt (Nat.lt_of_not_ge short)
      obtain ⟨rfl, hb⟩ := List.append_inj' (hp.eq_of_length_le hlen) rfl
      have he : edge = newEdge := Option.some.inj (hnode.symm.trans hn)
      simpa [he] using (List.cons.inj hb).1.symm

private theorem agrees_own_route (tree : List Bool → Option E) (answer : E → Bool) (fuel : ℕ) :
    Agrees tree answer (route tree answer fuel) := by
  induction fuel with
  | zero => simp [Agrees, route]
  | succ fuel ih => rw [route_succ]; exact agrees_next ih

theorem eq_of_agrees {tree : List Bool → Option E} {ref replacement : E → Bool} (fuel : ℕ)
    (h : Agrees tree replacement (route tree ref fuel)) :
    route tree replacement fuel = route tree ref fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    have hsub : route tree ref fuel <+: route tree ref (fuel + 1) := by
      rw [route_succ]
      cases hn : tree (route tree ref fuel) <;> simp [next, hn]
    rw [route_succ, route_succ, ih (agrees_of_prefix h hsub)]
    cases hn : tree (route tree ref fuel) with
    | none => simp [next, hn]
    | some edge =>
      have hb := h (route tree ref fuel) edge (ref edge) hn (by simp [route_succ, next, hn])
      simp [next, hn, hb]

theorem route_eq_iff_agrees {tree : List Bool → Option E} {ref replacement : E → Bool} (fuel : ℕ) :
    route tree replacement fuel = route tree ref fuel ↔
      Agrees tree replacement (route tree ref fuel) := by
  constructor
  · intro same
    rw [← same]
    exact agrees_own_route tree replacement fuel
  · exact eq_of_agrees fuel

def lookup (nodes : List (List Bool × E)) (path : List Bool) : Option E :=
  (nodes.find? (fun row => decide (row.1 = path))).map Prod.snd

private theorem lookup_eq_some {nodes : List (List Bool × E)} (keys : (nodes.map Prod.fst).Nodup)
    (path : List Bool) (edge : E) : lookup nodes path = some edge ↔ (path, edge) ∈ nodes := by
  induction nodes with
  | nil => simp [lookup]
  | cons node rest ih =>
    obtain ⟨here, question⟩ := node
    simp only [List.map_cons, List.nodup_cons] at keys
    by_cases same : here = path
    · subst here
      have absent : (path, edge) ∉ rest := fun h => keys.1 (List.mem_map_of_mem h)
      simp [lookup, absent, eq_comm]
    · have absent : (path, edge) ≠ (here, question) := fun h => same (congrArg Prod.fst h).symm
      simpa [lookup, List.find?_cons, same, absent] using ih keys.2

def queries [DecidableEq E] (nodes : List (List Bool × E)) (path : List Bool) (bit : Bool) :
    Finset E :=
  ((nodes.filter (fun row => (row.1 ++ [bit]).isPrefixOf path)).map Prod.snd).toFinset

private theorem mem_queries [DecidableEq E] {nodes : List (List Bool × E)} {path : List Bool}
    {bit : Bool} {edge : E} :
    edge ∈ queries nodes path bit ↔
      ∃ before, (before, edge) ∈ nodes ∧ before ++ [bit] <+: path := by
  simp only [queries, List.mem_toFinset, List.mem_map, List.mem_filter, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨⟨before, question⟩, ⟨hnode, hpre⟩, rfl⟩
    exact ⟨before, hnode, hpre⟩
  · rintro ⟨before, hnode, hpre⟩
    exact ⟨(before, edge), ⟨hnode, hpre⟩, rfl⟩

private theorem agrees_queries [DecidableEq E] {nodes : List (List Bool × E)}
    (keys : (nodes.map Prod.fst).Nodup) (path : List Bool) (matching : Finset E) :
    Agrees (lookup nodes) (fun e => decide (e ∈ matching)) path ↔
      queries nodes path true ⊆ matching ∧ Disjoint (queries nodes path false) matching := by
  simp only [Agrees, lookup_eq_some keys]
  constructor
  · intro h
    refine ⟨?_, Finset.disjoint_left.2 ?_⟩
    · intro e he
      obtain ⟨before, hnode, hpre⟩ := mem_queries.1 he
      exact of_decide_eq_true (h before e true hnode hpre)
    · intro e he included
      obtain ⟨before, hnode, hpre⟩ := mem_queries.1 he
      simpa [included] using h before e false hnode hpre
  · rintro ⟨positive, negative⟩ before edge bit hnode hpre
    cases bit with
    | false =>
      have absent := (Finset.disjoint_left.1 negative) (mem_queries.2 ⟨before, hnode, hpre⟩)
      simp [absent]
    | true =>
      have included := positive (mem_queries.2 ⟨before, hnode, hpre⟩)
      simp [included]

theorem same_leaf_iff [DecidableEq E] {nodes : List (List Bool × E)}
    (keys : (nodes.map Prod.fst).Nodup) (reference matching : Finset E) {path : List Bool}
    (reached : route (lookup nodes) (fun e => decide (e ∈ reference)) nodes.length = path) :
    route (lookup nodes) (fun e => decide (e ∈ matching)) nodes.length = path ↔
      queries nodes path true ⊆ matching ∧ Disjoint (queries nodes path false) matching := by
  rw [← reached, route_eq_iff_agrees]
  exact agrees_queries keys _ matching

end AffineLeafRoute
