import SparseWordAddresses

namespace RankTwoAlphabets

open SparseWordAddresses

abbrev Q := Fin 3

inductive Letter where
  | f011 | f022 | f002 | f112 | f001 | f122
  deriving DecidableEq

open Letter

instance : Fintype Letter where
  elems := {f011, f022, f002, f112, f001, f122}
  complete := by intro a; cases a <;> decide

def table : Letter → Q → Q
  | f011 => ![0, 1, 1]
  | f022 => ![0, 2, 2]
  | f002 => ![0, 0, 2]
  | f112 => ![1, 1, 2]
  | f001 => ![0, 0, 1]
  | f122 => ![1, 2, 2]

def reflect : Letter → Letter
  | f011 => f112
  | f022 => f002
  | f002 => f022
  | f112 => f011
  | f001 => f122
  | f122 => f001

theorem table_properties : ∀ f : Letter,
    (∀ q r, q ≤ r → table f q ≤ table f r) ∧ rank (table f) = 2 := by decide

theorem table_complete : ∀ f : Q → Q,
    (∀ q r, q ≤ r → f q ≤ f r) → rank f = 2 →
      ∃ a : Letter, f = table a := by decide

structure ReturnBlocks where
  safe : Q
  bad : Q
  idle : Letter
  block : Bool → List Letter

def ReturnBlocks.reflecting (b : ReturnBlocks) : ReturnBlocks where
  safe := (2 : Q) - b.safe
  bad := (2 : Q) - b.bad
  idle := reflect b.idle
  block bit := (b.block bit).map reflect

def returnBlocks : Fin 6 → ReturnBlocks
  | 0 =>
    ⟨2, 0, f022, fun bit =>
      if bit then [f001, f022, f022, f022] else [f022, f001, f022, f022]⟩
  | 1 =>
    (⟨2, 0, f022, fun bit =>
      if bit then [f001, f022, f022, f022] else [f022, f001, f022, f022]⟩ : ReturnBlocks).reflecting
  | 2 =>
    ⟨2, 0, f022, fun bit =>
      if bit then [f011, f022, f022, f022] else [f022, f002, f022, f022]⟩
  | 3 =>
    (⟨2, 0, f022, fun bit =>
      if bit then [f011, f022, f022, f022] else [f022, f002, f022, f022]⟩ : ReturnBlocks).reflecting
  | 4 =>
    ⟨1, 0, f011, fun bit =>
      if bit then [f011, f011, f011, f011] else [f122, f001, f011, f011]⟩
  | 5 =>
    (⟨1, 0, f011, fun bit =>
      if bit then [f011, f011, f011, f011] else [f122, f001, f011, f011]⟩ : ReturnBlocks).reflecting

def minimalHard : Fin 6 → List Letter
  | 0 => [f022, f001]
  | 1 => [f002, f122]
  | 2 => [f011, f022, f002]
  | 3 => [f112, f022, f002]
  | 4 => [f011, f001, f122]
  | 5 => [f112, f001, f122]

def maximalEasy : Fin 4 → List Letter
  | 0 => [f002, f022]
  | 1 => [f001, f122]
  | 2 => [f011, f022, f112, f122]
  | 3 => [f001, f002, f011, f112]

theorem alphabet_dichotomy : ∀ enabled : Letter → Bool,
    (¬ ∃ i, ∀ a ∈ minimalHard i, enabled a) ↔
      ∃ j, ∀ a, enabled a → a ∈ maximalEasy j := by decide

theorem returnBlocks_alphabet : ∀ i : Fin 6,
    (returnBlocks i).idle ∈ minimalHard i ∧
      ∀ bit a, a ∈ (returnBlocks i).block bit → a ∈ minimalHard i := by decide

theorem returnBlocks_length : ∀ (i : Fin 6) (bit : Bool),
    ((returnBlocks i).block bit).length = 4 := by decide

theorem returnBlocks_idle : ∀ i : Fin 6,
    let b := returnBlocks i
    b.safe ≠ b.bad ∧ table b.idle 1 = b.safe ∧ table b.idle b.safe = b.safe ∧
      table b.idle b.bad = b.bad := by decide

theorem returnBlocks_return : ∀ (i : Fin 6) (bit : Bool),
    let b := returnBlocks i
    run ((b.block bit).map table) b.safe = b.safe ∧
      run ((b.block bit).map table) b.bad = b.bad := by decide

/-- The first letter reaches the probe on a one. On a zero, the
rest of the block carries that probe to the bad track. -/
theorem returnBlocks_probe : ∀ i : Fin 6,
    let b := returnBlocks i
    run (((b.block true).take 1).map table) b.safe = 1 ∧
      run (((b.block false).drop 1).map table) 1 = b.bad := by decide

def imageRight (a : Letter) : Prop := table a 0 = 1 ∧ table a 2 = 2

instance (a : Letter) : Decidable (imageRight a) := by
  unfold imageRight
  infer_instance

theorem easy_right_absorbing : ∀ f g : Letter,
    imageRight f → g ∈ maximalEasy 2 → rank (table g ∘ table f) = 2 → g = f112 := by
  decide

theorem easy_before_right : ∀ f : Letter, f ∈ maximalEasy 2 → ¬ imageRight f →
    f = f011 ∨ f = f022 := by decide

theorem easy_shifts_alternate :
    rank (table f001 ∘ table f001) = 1 ∧ rank (table f122 ∘ table f122) = 1 := by decide

theorem easy_same_image : ∀ (f g : Letter), f ∈ maximalEasy 0 → g ∈ maximalEasy 0 →
    ∀ q : Q, table g (table f q) = table f q := by decide

end RankTwoAlphabets

namespace RankTwoAlphabets

open SparseWordAddresses

def blockMaps (i : Fin 6) (bit : Bool) : List (Q → Q) :=
  ((returnBlocks i).block bit).map table

def body (i : Fin 6) : List Bool → List (Q → Q)
  | [] => []
  | b :: bs => blockMaps i b ++ body i bs

def padding (i : Fin 6) (p : ℕ) : List (Q → Q) :=
  List.replicate p (table (returnBlocks i).idle)

def fullWord (i : Fin 6) (bs : List Bool) (p : ℕ) : List (Q → Q) :=
  table (returnBlocks i).idle :: (body i bs ++ padding i p)

theorem blockMaps_length (i : Fin 6) (bit : Bool) :
    (blockMaps i bit).length = 4 := by
  simpa [blockMaps] using returnBlocks_length i bit

theorem body_length (i : Fin 6) (bs : List Bool) :
    (body i bs).length = 4 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [body, ih, blockMaps_length]; omega

theorem fullWord_length (i : Fin 6) (bs : List Bool) (p : ℕ) :
    (fullWord i bs p).length + 1 = 4 * bs.length + p + 2 := by
  simp [fullWord, body_length, padding]

theorem run_append (xs ys : List (Q → Q)) (q : Q) : run (xs ++ ys) q = run ys (run xs q) := by
  simp [run, List.foldl_append]

theorem body_tracks (i : Fin 6) (bs : List Bool) :
    let b := returnBlocks i
    run (body i bs) b.safe = b.safe ∧ run (body i bs) b.bad = b.bad := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons bit bs ih =>
    have h := returnBlocks_return i bit
    dsimp only at h ih ⊢
    refine ⟨?_, ?_⟩
    · rw [body, run_append, show run (blockMaps i bit) (returnBlocks i).safe = _ from h.1]
      exact ih.1
    · rw [body, run_append, show run (blockMaps i bit) (returnBlocks i).bad = _ from h.2]
      exact ih.2

theorem padding_tracks (i : Fin 6) (p : ℕ) :
    let b := returnBlocks i
    run (padding i p) b.safe = b.safe ∧ run (padding i p) b.bad = b.bad := by
  induction p with
  | zero => exact ⟨rfl, rfl⟩
  | succ p ih =>
    have h := returnBlocks_idle i
    dsimp only at h ih ⊢
    exact ⟨by simpa [padding, List.replicate_succ, h.2.2.1] using ih.1,
      by simpa [padding, List.replicate_succ, h.2.2.2] using ih.2⟩

theorem fullWord_tracks (i : Fin 6) (bs : List Bool) (p : ℕ) :
    let b := returnBlocks i
    run (fullWord i bs p) 1 = b.safe ∧ run (fullWord i bs p) b.bad = b.bad := by
  have hi := returnBlocks_idle i
  have hb := body_tracks i bs
  have hp := padding_tracks i p
  dsimp only at hi hb hp ⊢
  exact ⟨by simp [fullWord, hi.2.1, run_append, hb.1, hp.1],
    by simp [fullWord, hi.2.2.2, run_append, hb.2, hp.2]⟩

theorem body_alphabet (i : Fin 6) (bs : List Bool) :
    ∀ f ∈ body i bs, ∃ a ∈ minimalHard i, f = table a := by
  induction bs with
  | nil => simp [body]
  | cons bit bs ih =>
    intro f hf
    simp only [body, List.mem_append] at hf
    rcases hf with hf | hf
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
      exact ⟨a, (returnBlocks_alphabet i).2 bit a ha, rfl⟩
    · exact ih f hf

theorem fullWord_alphabet (i : Fin 6) (bs : List Bool) (p : ℕ) :
    ∀ f ∈ fullWord i bs p, ∃ a ∈ minimalHard i, f = table a := by
  intro f hf
  simp only [fullWord, List.mem_cons, List.mem_append] at hf
  rcases hf with rfl | hf | hf
  · exact ⟨_, (returnBlocks_alphabet i).1, rfl⟩
  · exact body_alphabet i bs f hf
  · exact ⟨_, (returnBlocks_alphabet i).1, (List.mem_replicate.mp hf).2⟩

theorem coherent_append_left (C : ℕ → Q → Prop) (t : ℕ) (xs ys : List (Q → Q))
    (h : Coherent C t (xs ++ ys)) :
    Coherent C t xs ∧ Coherent C (t + xs.length) ys := by
  induction xs generalizing t with
  | nil => simpa [Coherent] using h
  | cons f fs ih =>
    have ⟨hl, hr⟩ := ih (t + 1) h.2
    refine ⟨⟨h.1, hl⟩, ?_⟩
    have eq : t + (f :: fs).length = t + 1 + fs.length := by
      simp only [List.length_cons]
      omega
    exact eq.symm ▸ hr

theorem coherent_run (C : ℕ → Q → Prop) (t : ℕ) (xs : List (Q → Q)) (q : Q)
    (h : Coherent C t xs) (hs : C t q) : C (t + xs.length) (run xs q) := by
  induction xs generalizing t q with
  | nil => simpa [run] using hs
  | cons f fs ih =>
    have eq : t + (f :: fs).length = t + 1 + fs.length := by
      simp only [List.length_cons]
      omega
    rw [eq, run_cons]
    exact ih (t + 1) (f q) h.2 (h.1 q hs)

end RankTwoAlphabets

namespace RankTwoAlphabets
open SparseWordAddresses

def tailWord (i : Fin 6) (bs : List Bool) (p : ℕ) : List (Q → Q) :=
  body i bs ++ padding i p

theorem tailWord_cons (i : Fin 6) (b : Bool) (bs : List Bool) (p : ℕ) :
    tailWord i (b :: bs) p = blockMaps i b ++ tailWord i bs p := by
  simp [tailWord, body, List.append_assoc]

theorem tailWord_bad (i : Fin 6) (bs : List Bool) (p : ℕ) :
    run (tailWord i bs p) (returnBlocks i).bad = (returnBlocks i).bad := by
  have hb := (body_tracks i bs).2
  have hp := (padding_tracks i p).2
  simpa [tailWord, run_append, hb] using hp

theorem tail_forced (i : Fin 6) (W : List Bool) (p t j : ℕ) (hj : j < W.length)
    (C : ℕ → Q → Prop) (hc : Coherent C t (tailWord i W p))
    (start : C t (returnBlocks i).safe)
    (finish : ¬ C (t + (tailWord i W p).length) (returnBlocks i).bad) :
    C (t + 4 * j + 1) 1 ↔ W[j]? = some true := by
  induction W generalizing t j with
  | nil => simp at hj
  | cons bit bs ih =>
    cases j with
    | zero =>
      let first := (blockMaps i bit).take 1
      let rest := (blockMaps i bit).drop 1 ++ tailWord i bs p
      have hconcat : first ++ rest = tailWord i (bit :: bs) p := by
        dsimp only [first, rest]
        rw [← List.append_assoc, List.take_append_drop, tailWord_cons]
      have hl : first.length = 1 := by
        simp [first, blockMaps_length]
      obtain ⟨hfirst, hrest⟩ := coherent_append_left C t first rest (by rwa [hconcat])
      cases bit with
      | false =>
        have hr : run rest 1 = (returnBlocks i).bad := by
          have hdrop : run ((blockMaps i false).drop 1) 1 = (returnBlocks i).bad := by
            simpa [blockMaps, List.map_drop] using (returnBlocks_probe i).2
          rw [show rest = (blockMaps i false).drop 1 ++ tailWord i bs p from rfl, run_append, hdrop]
          exact tailWord_bad i bs p
        have hnot : ¬ C (t + 1) 1 := by
          intro h
          have reached := coherent_run C (t + first.length) rest 1 hrest (by rwa [hl])
          rw [hr] at reached
          apply finish
          have hLen : first.length + rest.length = (tailWord i (false :: bs) p).length := by
            simpa using congrArg List.length hconcat
          exact (by omega : t + first.length + rest.length = t + (tailWord i (false :: bs) p).length) ▸ reached
        simpa using hnot
      | true =>
        have hf : run first (returnBlocks i).safe = 1 := by
          simpa [first, blockMaps, List.map_take] using (returnBlocks_probe i).1
        have reached := coherent_run C t first (returnBlocks i).safe hfirst start
        simpa [hl, hf] using reached
    | succ j =>
      rw [tailWord_cons] at hc finish
      obtain ⟨hfirst, htail⟩ := coherent_append_left C t (blockMaps i bit) (tailWord i bs p) hc
      have reached := coherent_run C t (blockMaps i bit) (returnBlocks i).safe hfirst start
      have hret : run (blockMaps i bit) (returnBlocks i).safe = (returnBlocks i).safe :=
        (returnBlocks_return i bit).1
      rw [hret, blockMaps_length] at reached
      rw [blockMaps_length] at htail
      have hfin : ¬ C (t + 4 + (tailWord i bs p).length) (returnBlocks i).bad := by
        simpa [blockMaps_length, Nat.add_assoc] using finish
      have h := ih (t + 4) j (by simpa using hj) htail reached hfin
      have eq : t + 4 + 4 * j + 1 = t + 4 * (j + 1) + 1 := by omega
      rw [eq] at h
      exact h

theorem fullWord_forced (i : Fin 6) (W : List Bool) (p j : ℕ) (hj : j < W.length)
    (C : ℕ → Q → Prop) (hc : Coherent C 0 (fullWord i W p))
    (start : C 0 1) (finish : ¬ C (fullWord i W p).length (returnBlocks i).bad) :
    C (4 * j + 2) 1 ↔ W[j]? = some true := by
  have hstart := hc.1 1 start
  change C 1 (table (returnBlocks i).idle 1) at hstart
  rw [(returnBlocks_idle i).2.1] at hstart
  have hc' : Coherent C 1 (tailWord i W p) := hc.2
  have hfinish : ¬ C (1 + (tailWord i W p).length) (returnBlocks i).bad := by
    simpa [fullWord, tailWord, Nat.add_comm 1] using finish
  have h := tail_forced i W p 1 j hj C hc' hstart hfinish
  rw [show 1 + 4 * j + 1 = 4 * j + 2 by omega] at h
  exact h

theorem rank_slice_of_tracks (W : List (Q → Q)) (i k : ℕ) (hi : i < W.length) (hk : 0 < k)
    (hTables : ∀ f ∈ W, rank f = 2) (u v : Q) (hv : run W u ≠ run W v) :
    rank (run ((W.drop i).take k)) = 2 := by
  let lead := W.take i
  let middle := (W.drop i).take k
  let suffix := (W.drop i).drop k
  have hms : middle ++ suffix = W.drop i := List.take_append_drop k _
  have hw : lead ++ (middle ++ suffix) = W := by rw [hms]; exact List.take_append_drop i _
  have hdiff : run middle (run lead u) ≠ run middle (run lead v) := by
    intro merge
    apply hv
    rw [← hw]
    simp only [run_append, merge]
  have hsub : {run middle (run lead u), run middle (run lead v)} ⊆
      Finset.univ.image (run middle) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Finset.mem_image.mpr ⟨run lead u, by simp, rfl⟩
    · rw [Finset.mem_singleton.mp hq]
      exact Finset.mem_image.mpr ⟨run lead v, by simp, rfl⟩
  have hlo : 2 ≤ rank (run middle) := by
    simpa [rank, hdiff, Ne.symm hdiff] using Finset.card_le_card hsub
  have hm : middle ≠ [] := by
    have hlen : middle.length = min k (W.length - i) := by simp [middle]
    intro emp
    rw [emp, List.length_nil] at hlen
    omega
  have hhi : rank (run middle) ≤ 2 := by
    cases e : middle with
    | nil => exact False.elim (hm e)
    | cons f fs =>
      have h : f ∈ W := by rw [← hw, e]; simp
      have rankf := hTables f h
      have hr : run (f :: fs) = run fs ∘ f := rfl
      rw [hr, rank, ← Finset.image_image]
      exact Finset.card_image_le.trans_eq rankf
  exact le_antisymm hhi hlo

/-- Each minimal hard alphabet has a return-word compiler with
a forced label at the same address for all coherent cuts. -/
theorem hard_palette_word (i : Fin 6) (W : List Bool) (p : ℕ) :
    ∃ g : List (Q → Q),
      (∀ f ∈ g, ∃ a ∈ minimalHard i, f = table a) ∧
      g.length + 1 = 4 * W.length + p + 2 ∧
      run g 1 ≠ (returnBlocks i).bad ∧
      (∀ j < g.length, ∀ k > 0, rank (run ((g.drop j).take k)) = 2) ∧
      ∀ C : ℕ → Q → Prop, Coherent C 0 g → C 0 1 → ¬ C g.length (returnBlocks i).bad →
        ∀ j < W.length, (C (4 * j + 2) 1 ↔ W[j]? = some true) := by
  let g := fullWord i W p
  have htracks := fullWord_tracks i W p
  have hDistinct : run g 1 ≠ (returnBlocks i).bad := htracks.1 ▸ (returnBlocks_idle i).1
  have hal := fullWord_alphabet i W p
  have hAllRank : ∀ f ∈ g, rank f = 2 := by
    intro f hf
    obtain ⟨a, _, rfl⟩ := hal f hf
    exact (table_properties a).2
  refine ⟨g, hal, fullWord_length i W p, hDistinct, ?_, ?_⟩
  · intro j hj k hk
    have hv : run g 1 ≠ run g (returnBlocks i).bad := by
      rw [show run g (returnBlocks i).bad = (returnBlocks i).bad from htracks.2]
      exact hDistinct
    exact rank_slice_of_tracks g j k hj hk hAllRank 1 (returnBlocks i).bad hv
  · intro C hc hs hf j hj
    exact fullWord_forced i W p j hj C hc hs hf

end RankTwoAlphabets
