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

namespace AffineLeafCube

def difference {α : Type*} [DecidableEq α] (score : Finset α → Int) (T : Finset α) : Int :=
  T.powerset.sum (fun U => (-1 : Int) ^ (T.card - U.card) * score U)

private theorem difference_insert {α : Type*} [DecidableEq α] (score : Finset α → Int)
    {a : α} {T : Finset α} (ha : a ∉ T) :
    difference score (insert a T) = difference (fun U => score (insert a U) - score U) T := by
  unfold difference
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro U hU
  have sub := Finset.mem_powerset.mp hU
  have absent : a ∉ U := fun h => ha (sub h)
  have size := Finset.card_le_card sub
  have exp : T.card + 1 - U.card = (T.card - U.card) + 1 := by omega
  simp only [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem absent,
    Nat.add_sub_add_right, exp, pow_succ]
  ring

private theorem difference_constant {α : Type*} [DecidableEq α] {T : Finset α}
    (nonempty : T.Nonempty) (b : Int) : difference (fun _ => b) T = 0 := by
  obtain ⟨a, ha⟩ := nonempty
  rw [← Finset.insert_erase ha, difference_insert _ (Finset.notMem_erase _ _)]
  simp [difference]

theorem difference_affine {α : Type*} [DecidableEq α] {T : Finset α} (large : 2 ≤ T.card)
    (b : Int) (w : α → Int) : difference (fun U => b + U.sum w) T = 0 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have nonempty : (T.erase a).Nonempty := Finset.card_pos.mp (by
    have count := Finset.card_erase_add_one ha
    omega)
  rw [← Finset.insert_erase ha, difference_insert _ (Finset.notMem_erase _ _)]
  calc
    _ = difference (fun _ => w a) (T.erase a) := by
      unfold difference
      apply Finset.sum_congr rfl
      intro U hU
      have absent : a ∉ U := fun h => Finset.notMem_erase a T (Finset.mem_powerset.mp hU h)
      dsimp only
      rw [Finset.sum_insert absent]
      ring
    _ = 0 := difference_constant nonempty (w a)

theorem nonaffine_downset_cube {α : Type*} [DecidableEq α]
    {D : Set (Finset α)} (down : ∀ {U T : Finset α}, U ⊆ T → T ∈ D → U ∈ D)
    (score : Finset α → Int)
    (bad : ¬ ∃ (b : Int) (w : α → Int), ∀ T ∈ D, score T = b + T.sum w) :
    ∃ T ∈ D, 2 ≤ T.card ∧ difference score T ≠ 0 := by
  classical
  let w : α → Int := fun e => score {e} - score ∅
  let affine : Finset α → Int := fun T => score ∅ + T.sum w
  have fail : ∃ T ∈ D, score T ≠ affine T := by
    by_contra! same
    exact bad ⟨score ∅, w, same⟩
  let atSize (k : Nat) : Prop := ∃ T ∈ D, T.card = k ∧ score T ≠ affine T
  have ex : ∃ k, atSize k := by
    obtain ⟨T, hT, hne⟩ := fail
    exact ⟨T.card, T, hT, rfl, hne⟩
  obtain ⟨T, hT, hmin, different⟩ := Nat.find_spec ex
  have large : 2 ≤ T.card := by
    by_contra! hsmall
    have small : T.card = 0 ∨ T.card = 1 := by omega
    rcases small with empty | one
    · have he := Finset.card_eq_zero.mp empty
      rw [he] at different
      exact different (by simp [affine])
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp one
      apply different
      simp only [affine, w, Finset.sum_singleton]
      omega
  have smaller (U : Finset α) (sub : U ⊆ T) (ne : U ≠ T) : score U = affine U := by
    by_contra wrong
    have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
    have least := Nat.find_min' ex (show atSize U.card from ⟨U, down sub hT, rfl, wrong⟩)
    omega
  have point : difference (fun U => score U - affine U) T = score T - affine T := by
    unfold difference
    calc
      _ = (-1 : Int) ^ (T.card - T.card) * (score T - affine T) :=
        Finset.sum_eq_single_of_mem T (Finset.mem_powerset.mpr Finset.Subset.rfl) (by
          intro U hm ne
          dsimp only
          rw [smaller U (Finset.mem_powerset.mp hm) ne, sub_self, mul_zero])
      _ = _ := by simp
  have split : difference (fun U => score U - affine U) T = difference score T - difference affine T := by
    simp only [difference, mul_sub, Finset.sum_sub_distrib]
  have vanish : difference affine T = 0 := difference_affine large (score ∅) w
  rw [split, vanish, sub_zero] at point
  exact ⟨T, hT, large, fun h => different (sub_eq_zero.mp (point.symm.trans h))⟩

end AffineLeafCube

namespace AdaptiveLeafCertificate

open AffineLeafRoute

theorem nonaffine_on_reached_leaf {E : Type} [DecidableEq E]
    {nodes : List (List Bool × E)} (keys : (nodes.map Prod.fst).Nodup)
    (reference : Finset E) {path : List Bool}
    (reached : route (lookup nodes) (fun e => decide (e ∈ reference)) nodes.length = path)
    {allowed : Set (Finset E)}
    (down : ∀ {A B : Finset E}, A ⊆ B → B ∈ allowed → A ∈ allowed)
    (score : Finset E → Int)
    (nonaffine : ¬ ∃ (b : Int) (w : E → Int), ∀ M ∈ allowed,
      route (lookup nodes) (fun e => decide (e ∈ M)) nodes.length = path →
      score M = b + M.sum w) :
    let P := queries nodes path true
    ∃ T : Finset E, Disjoint P T ∧ 2 ≤ T.card ∧
      (∀ U ⊆ T, P ∪ U ∈ allowed ∧
        route (lookup nodes) (fun e => decide (e ∈ P ∪ U)) nodes.length = path) ∧
      AffineLeafCube.difference (fun U => score (P ∪ U)) T ≠ 0 := by
  let P := queries nodes path true
  let N := queries nodes path false
  let residual : Set (Finset E) :=
    {T | Disjoint P T ∧ P ∪ T ∈ allowed ∧ Disjoint N (P ∪ T)}
  have residualDown {U T : Finset E} (sub : U ⊆ T) (hT : T ∈ residual) : U ∈ residual := by
    have unionSub : P ∪ U ⊆ P ∪ T := Finset.union_subset_union_right sub
    exact ⟨hT.1.mono_right sub, down unionSub hT.2.1, hT.2.2.mono_right unionSub⟩
  have residualNonaffine : ¬ ∃ (b : Int) (w : E → Int), ∀ T ∈ residual,
      score (P ∪ T) = b + T.sum w := by
    rintro ⟨b, w, affine⟩
    apply nonaffine
    refine ⟨b - P.sum w, w, ?_⟩
    intro M hM atPath
    obtain ⟨forced, excluded⟩ := (same_leaf_iff keys reference M reached).1 atPath
    have separate : Disjoint P (M \ P) :=
      Finset.disjoint_left.2 fun _ eP eR => (Finset.mem_sdiff.1 eR).2 eP
    have rebuild : P ∪ (M \ P) = M := Finset.union_sdiff_of_subset forced
    have hResidual : M \ P ∈ residual := by
      refine ⟨separate, ?_, ?_⟩
      · rwa [rebuild]
      · rwa [rebuild]
    have hScore := affine (M \ P) hResidual
    have hSum : M.sum w = P.sum w + (M \ P).sum w := by
      simpa only [rebuild] using Finset.sum_union (f := w) separate
    rw [rebuild] at hScore
    rw [hScore, hSum]
    ring
  obtain ⟨T, hT, large, nonzero⟩ := AffineLeafCube.nonaffine_downset_cube
    residualDown (fun U => score (P ∪ U)) residualNonaffine
  refine ⟨T, hT.1, large, ?_, nonzero⟩
  intro U subset
  have hU := residualDown subset hT
  exact ⟨hU.2.1, (same_leaf_iff keys reference (P ∪ U) reached).2
    ⟨Finset.subset_union_left, hU.2.2⟩⟩

theorem obstruction_among_fits {E Candidate : Type} [DecidableEq E]
    {nodes : List (List Bool × E)} (keys : (nodes.map Prod.fst).Nodup)
    (fits : Candidate → Prop) (probe : Candidate → Finset E) (score : Candidate → Int)
    (down : ∀ {A B : Finset E}, A ⊆ B →
      (∃ f, fits f ∧ probe f = B) → ∃ f, fits f ∧ probe f = A)
    (constantOnProbe : ∀ {f g}, fits f → fits g → probe f = probe g → score f = score g) :
    let run := fun f => route (lookup nodes) (fun e => decide (e ∈ probe f)) nodes.length
    (¬ ∀ path : List Bool, ∃ (b : Int) (w : E → Int), ∀ f, fits f → run f = path →
      score f = b + (probe f).sum w) →
    ∃ (path : List Bool) (P T : Finset E) (cube : Finset E → Candidate),
      P = queries nodes path true ∧ Disjoint P T ∧ 2 ≤ T.card ∧
      (∀ U ⊆ T, fits (cube U) ∧ run (cube U) = path ∧ probe (cube U) = P ∪ U) ∧
      AffineLeafCube.difference (fun U => score (cube U)) T ≠ 0 := by
  classical
  intro run bad
  obtain ⟨path, badPath⟩ := not_forall.mp bad
  have pathReached : ∃ f, fits f ∧ run f = path := by
    by_contra! noFit
    apply badPath
    exact ⟨0, fun _ => 0, fun f hf atPath => (noFit f hf atPath).elim⟩
  obtain ⟨reference, _, atPath⟩ := pathReached
  let allowed : Set (Finset E) := {M | ∃ f, fits f ∧ probe f = M}
  let scoreProbe (M : Finset E) : Int := if h : M ∈ allowed then score h.choose else 0
  have scoreOfProbe {f : Candidate} (hf : fits f) : scoreProbe (probe f) = score f := by
    have h : probe f ∈ allowed := ⟨f, hf, rfl⟩
    simpa only [scoreProbe, dite_eq_left h] using
      (constantOnProbe h.choose_spec.1 hf h.choose_spec.2)
  have badProbe : ¬ ∃ (b : Int) (w : E → Int), ∀ M ∈ allowed,
      route (lookup nodes) (fun e => decide (e ∈ M)) nodes.length = path →
      scoreProbe M = b + M.sum w := by
    rintro ⟨b, w, affine⟩
    apply badPath
    refine ⟨b, w, ?_⟩
    intro f hf hrun
    rw [← scoreOfProbe hf]
    exact affine (probe f) ⟨f, hf, rfl⟩ hrun
  obtain ⟨T, disjoint, large, every, nonzero⟩ :=
    nonaffine_on_reached_leaf keys (probe reference) atPath (allowed := allowed) down scoreProbe badProbe
  let P := queries nodes path true
  have realizable {U : Finset E} (sub : U ⊆ T) : ∃ f, fits f ∧ probe f = P ∪ U := (every U sub).1
  let cube (U : Finset E) := if h : U ⊆ T then (realizable h).choose else reference
  have valid (U : Finset E) (sub : U ⊆ T) :
      fits (cube U) ∧ run (cube U) = path ∧ probe (cube U) = P ∪ U := by
    have witness := (realizable sub).choose_spec
    simp only [cube, dite_eq_left sub]
    refine ⟨witness.1, ?_, witness.2⟩
    change route (lookup nodes) (fun e => decide (e ∈ probe (realizable sub).choose)) nodes.length = path
    rw [witness.2]
    exact (every U sub).2
  refine ⟨path, P, T, cube, rfl, disjoint, large, valid, ?_⟩
  suffices same :
      AffineLeafCube.difference (fun U => score (cube U)) T =
        AffineLeafCube.difference (fun U => scoreProbe (P ∪ U)) T by
    rwa [same]
  unfold AffineLeafCube.difference
  apply Finset.sum_congr rfl
  intro U hU
  have member := valid U (Finset.mem_powerset.mp hU)
  dsimp only
  rw [← scoreOfProbe member.1, member.2.2]

end AdaptiveLeafCertificate
