import SeparatorTranscript

namespace SeparatorTranscript

variable {α : Type*}

inductive QueryTree (α : Type*) where
  | leaf (output : Bool)
  | ask (word : α) (no yes : QueryTree α)

inductive PrunedTree where
  | leaf (output : Bool)
  | unary (next : PrunedTree)
  | binary (no yes : PrunedTree)

namespace PrunedTree

def leaves : PrunedTree → List Bool
  | .leaf b => [b]
  | .unary next => next.leaves
  | .binary no yes => no.leaves ++ yes.leaves

def branchDepth : PrunedTree → ℕ
  | .leaf _ => 0
  | .unary next => next.branchDepth
  | .binary no yes => max no.branchDepth yes.branchDepth + 1

def height : PrunedTree → ℕ
  | .leaf _ => 1
  | .unary next => next.height + 1
  | .binary no yes => max no.height yes.height + 1

def nodes : PrunedTree → ℕ
  | .leaf _ => 1
  | .unary next => next.nodes + 1
  | .binary no yes => no.nodes + yes.nodes + 1

theorem leaves_positive (t : PrunedTree) : 0 < t.leaves.length := by
  induction t with
  | leaf => simp [leaves]
  | unary _ ih => exact ih
  | binary _ _ ihNo ihYes =>
    simp only [leaves, List.length_append]
    omega

theorem nodes_bound (t : PrunedTree) : t.nodes ≤ t.height * t.leaves.length := by
  induction t with
  | leaf => simp [nodes, height, leaves]
  | unary next ih =>
    simp only [nodes, height, leaves, Nat.add_mul, one_mul]
    have := next.leaves_positive
    omega
  | binary no yes ihNo ihYes =>
    simp only [nodes, height, leaves, List.length_append]
    calc
      no.nodes + yes.nodes + 1 ≤
          no.height * no.leaves.length + yes.height * yes.leaves.length + 1 := by omega
      _ ≤ max no.height yes.height * no.leaves.length +
          max no.height yes.height * yes.leaves.length + (no.leaves.length + yes.leaves.length) := by
        have noLe := Nat.mul_le_mul_right no.leaves.length (le_max_left no.height yes.height)
        have yesLe := Nat.mul_le_mul_right yes.leaves.length (le_max_right no.height yes.height)
        have := no.leaves_positive
        omega
      _ = (max no.height yes.height + 1) * (no.leaves.length + yes.leaves.length) := by ring

theorem leaves_bound (t : PrunedTree) : t.leaves.length ≤ 2 ^ t.branchDepth := by
  induction t with
  | leaf => simp [leaves, branchDepth]
  | unary next ih => exact ih
  | binary no yes ihNo ihYes =>
    simp only [leaves, branchDepth, List.length_append, pow_succ]
    have hNo : 2 ^ no.branchDepth ≤ 2 ^ max no.branchDepth yes.branchDepth :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hYes : 2 ^ yes.branchDepth ≤ 2 ^ max no.branchDepth yes.branchDepth :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega

end PrunedTree

noncomputable def forcedAnswer (U V : α → Prop) (past : List (α × Bool))
    (q : α) : Option Bool := by
  classical
  exact if (q, false) ∈ past ∨ V q then some false
    else if (q, true) ∈ past ∨ U q then some true
    else none

theorem forcedAnswer_none (U V : α → Prop) (past : List (α × Bool)) (q : α) :
    forcedAnswer U V past q = none ↔
      (q, false) ∉ past ∧ (q, true) ∉ past ∧ ¬ V q ∧ ¬ U q := by
  classical
  by_cases h0 : (q, false) ∈ past ∨ V q <;>
    by_cases h1 : (q, true) ∈ past ∨ U q <;> simp [forcedAnswer, h0, h1] <;> tauto

theorem forcedAnswer_sound {U V : α → Prop} {past : List (α × Bool)}
    {q : α} {b : Bool} {S : α → Bool}
    (sep : Separates U V S) (agree : Agrees S past)
    (forced : forcedAnswer U V past q = some b) : S q = b := by
  classical
  unfold forcedAnswer at forced
  split at forced
  · next h =>
    simp only [Option.some.injEq] at forced
    rcases h with present | neg
    · exact (agree _ present).trans forced
    · exact (sep.2 q neg).trans forced
  · split at forced
    · next h =>
      simp only [Option.some.injEq] at forced
      rcases h with present | pos
      · exact (agree _ present).trans forced
      · exact (sep.1 q pos).trans forced
    · contradiction

private theorem free_extension {U V : α → Prop} {past : List (α × Bool)}
    {q : α} {S : α → Bool} (sep : Separates U V S) (agree : Agrees S past)
    (free : forcedAnswer U V past q = none) (b : Bool) :
    ∃ T, Separates U V T ∧ Agrees T ((q, b) :: past) := by
  classical
  obtain ⟨no, yes, neg, pos⟩ := (forcedAnswer_none U V past q).mp free
  let T (a : α) : Bool := if a = q then b else S a
  refine ⟨T, ⟨fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
  · have h : a ≠ q := fun e => pos (e ▸ ha)
    simp [T, h, sep.1 a ha]
  · have h : a ≠ q := fun e => neg (e ▸ ha)
    simp [T, h, sep.2 a ha]
  · rintro ⟨a, r⟩ h
    rcases List.mem_cons.mp h with edge | old
    · cases edge
      simp [T]
    · have hn : a ≠ q := by
        rintro rfl
        cases r
        · exact no old
        · exact yes old
      simpa [T, hn] using agree (a, r) old

namespace QueryTree

def eval (S : α → Bool) : QueryTree α → Bool
  | .leaf b => b
  | .ask q no yes => if S q then yes.eval S else no.eval S

def height : QueryTree α → ℕ
  | .leaf _ => 1
  | .ask _ no yes => max no.height yes.height + 1

noncomputable def prune (U V : α → Prop) (past : List (α × Bool)) :
    QueryTree α → PrunedTree
  | .leaf b => .leaf b
  | .ask q no yes =>
    match forcedAnswer U V past q with
    | some false => .unary (no.prune U V ((q, false) :: past))
    | some true => .unary (yes.prune U V ((q, true) :: past))
    | none => .binary (no.prune U V ((q, false) :: past))
        (yes.prune U V ((q, true) :: past))

noncomputable def freeCount (U V : α → Prop) (S : α → Bool)
    (past : List (α × Bool)) : QueryTree α → ℕ
  | .leaf _ => 0
  | .ask q no yes =>
    (if (forcedAnswer U V past q).isNone then 1 else 0) +
      (if S q then yes.freeCount U V S ((q, true) :: past)
       else no.freeCount U V S ((q, false) :: past))

private theorem agrees_cons {S : α → Bool} {q : α} {b : Bool} {past : List (α × Bool)}
    (reply : S q = b) (agree : Agrees S past) :
    Agrees S ((q, b) :: past) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | older
  · exact reply
  · exact agree _ older

theorem eval_mem_pruned_leaves (U V : α → Prop) (t : QueryTree α)
    (past : List (α × Bool)) (S : α → Bool) (sep : Separates U V S)
    (agree : Agrees S past) : t.eval S ∈ (t.prune U V past).leaves := by
  induction t generalizing past with
  | leaf b => simp [eval, prune, PrunedTree.leaves]
  | ask q no yes ihNo ihYes =>
    cases selected : forcedAnswer U V past q with
    | none =>
      cases reply : S q
      · simp [eval, prune, selected, reply, PrunedTree.leaves,
          ihNo _ (agrees_cons reply agree)]
      · simp [eval, prune, selected, reply, PrunedTree.leaves,
          ihYes _ (agrees_cons reply agree)]
    | some chosen =>
      have reply := forcedAnswer_sound sep agree selected
      cases chosen
      · simpa [eval, prune, selected, reply, PrunedTree.leaves] using
          ihNo _ (agrees_cons reply agree)
      · simpa [eval, prune, selected, reply, PrunedTree.leaves] using
          ihYes _ (agrees_cons reply agree)

theorem pruned_leaf_is_realized (U V : α → Prop) (t : QueryTree α)
    (past : List (α × Bool)) (feasible : ∃ S, Separates U V S ∧ Agrees S past)
    (b : Bool) (leaf : b ∈ (t.prune U V past).leaves) :
    ∃ S, Separates U V S ∧ Agrees S past ∧ t.eval S = b := by
  induction t generalizing past with
  | leaf output =>
    obtain ⟨S, sep, agree⟩ := feasible
    have eq : b = output := by simpa [prune, PrunedTree.leaves] using leaf
    exact ⟨S, sep, agree, eq.symm⟩
  | ask q no yes ihNo ihYes =>
    obtain ⟨S, sep, agree⟩ := feasible
    have lift (a : Bool) (T : α → Bool) (h : Agrees T ((q, a) :: past)) : Agrees T past :=
      fun edge present => h edge (List.mem_cons_of_mem _ present)
    cases selected : forcedAnswer U V past q with
    | none =>
      simp only [prune, selected, PrunedTree.leaves, List.mem_append] at leaf
      rcases leaf with leafNo | leafYes
      · obtain ⟨T, sepT, agreeT, out⟩ := ihNo _ (free_extension sep agree selected false) leafNo
        have reply : T q = false := agreeT (q, false) (by simp)
        exact ⟨T, sepT, lift false T agreeT, by simpa [eval, reply] using out⟩
      · obtain ⟨T, sepT, agreeT, out⟩ := ihYes _ (free_extension sep agree selected true) leafYes
        have reply : T q = true := agreeT (q, true) (by simp)
        exact ⟨T, sepT, lift true T agreeT, by simpa [eval, reply] using out⟩
    | some chosen =>
      have reply := forcedAnswer_sound sep agree selected
      cases chosen
      · simp only [prune, selected, PrunedTree.leaves] at leaf
        obtain ⟨T, sepT, agreeT, out⟩ := ihNo _ ⟨S, sep, agrees_cons reply agree⟩ leaf
        have replyT : T q = false := agreeT (q, false) (by simp)
        exact ⟨T, sepT, lift false T agreeT, by simpa [eval, replyT] using out⟩
      · simp only [prune, selected, PrunedTree.leaves] at leaf
        obtain ⟨T, sepT, agreeT, out⟩ := ihYes _ ⟨S, sep, agrees_cons reply agree⟩ leaf
        have replyT : T q = true := agreeT (q, true) (by simp)
        exact ⟨T, sepT, lift true T agreeT, by simpa [eval, replyT] using out⟩

theorem prune_depth_attained (U V : α → Prop) (t : QueryTree α)
    (past : List (α × Bool)) (feasible : ∃ S, Separates U V S ∧ Agrees S past) :
    ∃ S, Separates U V S ∧ Agrees S past ∧
      (t.prune U V past).branchDepth = t.freeCount U V S past := by
  induction t generalizing past with
  | leaf b => simpa [prune, freeCount, PrunedTree.branchDepth] using feasible
  | ask q no yes ihNo ihYes =>
    obtain ⟨S, sep, agree⟩ := feasible
    cases selected : forcedAnswer U V past q with
    | none =>
      obtain ⟨S0, sep0, agree0, depth0⟩ := ihNo _ (free_extension sep agree selected false)
      obtain ⟨S1, sep1, agree1, depth1⟩ := ihYes _ (free_extension sep agree selected true)
      have reply0 : S0 q = false := agree0 (q, false) (by simp)
      have reply1 : S1 q = true := agree1 (q, true) (by simp)
      by_cases h : (no.prune U V ((q, false) :: past)).branchDepth ≤
          (yes.prune U V ((q, true) :: past)).branchDepth
      · refine ⟨S1, sep1, fun a ha => agree1 a (List.mem_cons_of_mem _ ha), ?_⟩
        simp [prune, freeCount, PrunedTree.branchDepth, selected, reply1, depth1]
        omega
      · refine ⟨S0, sep0, fun a ha => agree0 a (List.mem_cons_of_mem _ ha), ?_⟩
        simp [prune, freeCount, PrunedTree.branchDepth, selected, reply0, depth0]
        omega
    | some chosen =>
      have reply := forcedAnswer_sound sep agree selected
      cases chosen
      · obtain ⟨T, sepT, agreeT, depth⟩ := ihNo _ ⟨S, sep, agrees_cons reply agree⟩
        have replyT : T q = false := agreeT (q, false) (by simp)
        refine ⟨T, sepT, fun a ha => agreeT a (List.mem_cons_of_mem _ ha), ?_⟩
        simpa [prune, freeCount, PrunedTree.branchDepth, selected, replyT] using depth
      · obtain ⟨T, sepT, agreeT, depth⟩ := ihYes _ ⟨S, sep, agrees_cons reply agree⟩
        have replyT : T q = true := agreeT (q, true) (by simp)
        refine ⟨T, sepT, fun a ha => agreeT a (List.mem_cons_of_mem _ ha), ?_⟩
        simpa [prune, freeCount, PrunedTree.branchDepth, selected, replyT] using depth

theorem prune_leaves_bound (U V : α → Prop) (t : QueryTree α) (past : List (α × Bool))
    (feasible : ∃ S, Separates U V S ∧ Agrees S past) (k : ℕ)
    (h : ∀ S, Separates U V S → Agrees S past → t.freeCount U V S past ≤ k) :
    (t.prune U V past).leaves.length ≤ 2 ^ k := by
  obtain ⟨S, sep, agree, maxDepth⟩ := t.prune_depth_attained U V past feasible
  exact (t.prune U V past).leaves_bound.trans
    (Nat.pow_le_pow_right (by decide) (maxDepth.trans_le (h S sep agree)))

theorem prune_height_bound (U V : α → Prop) (t : QueryTree α) (past : List (α × Bool)) :
    (t.prune U V past).height ≤ t.height := by
  induction t generalizing past with
  | leaf => simp [prune, height, PrunedTree.height]
  | ask q no yes ihNo ihYes =>
    cases selected : forcedAnswer U V past q with
    | none =>
      simpa [prune, height, PrunedTree.height, selected] using max_le_max (ihNo _) (ihYes _)
    | some chosen =>
      cases chosen
      · simpa [prune, height, PrunedTree.height, selected] using
          (ihNo ((q, false) :: past)).trans (le_max_left no.height yes.height)
      · simpa [prune, height, PrunedTree.height, selected] using
          (ihYes ((q, true) :: past)).trans (le_max_right no.height yes.height)

theorem prune_nodes_bound (U V : α → Prop) (t : QueryTree α) (past : List (α × Bool))
    (feasible : ∃ S, Separates U V S ∧ Agrees S past) (k : ℕ)
    (h : ∀ S, Separates U V S → Agrees S past → t.freeCount U V S past ≤ k) :
    (t.prune U V past).nodes ≤ t.height * 2 ^ k :=
  (t.prune U V past).nodes_bound.trans
    (Nat.mul_le_mul (t.prune_height_bound U V past) (t.prune_leaves_bound U V past feasible k h))

end QueryTree
end SeparatorTranscript
