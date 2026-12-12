import Mathlib

namespace StickyRankThree

abbrev Table (m : ℕ) := Fin m → Fin m

def run {m} (xs : List (Table m)) (q : Fin m) : Fin m :=
  xs.foldl (fun p f => f p) q

@[simp] theorem run_nil {m} (q : Fin m) : run [] q = q := rfl
@[simp] theorem run_cons {m} (f : Table m) (xs) (q : Fin m) :
    run (f :: xs) q = run xs (f q) := rfl
theorem run_append {m} (xs ys : List (Table m)) (q : Fin m) :
    run (xs ++ ys) q = run ys (run xs q) := by simp [run, List.foldl_append]

def rank {m} (f : Table m) : ℕ := (Finset.univ.image f).card

def Coherent {m} (C : ℕ → Fin m → Prop) (t : ℕ) : List (Table m) → Prop
  | [] => True
  | f :: fs => (∀ q, C t q → C (t + 1) (f q)) ∧ Coherent C (t + 1) fs

theorem coherent_append {m} (C : ℕ → Fin m → Prop) (t : ℕ) (xs ys : List (Table m))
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

theorem coherent_run {m} (C : ℕ → Fin m → Prop) (t : ℕ) (xs : List (Table m)) (q : Fin m)
    (h : Coherent C t xs) (hs : C t q) : C (t + xs.length) (run xs q) := by
  induction xs generalizing t q with
  | nil => simpa using hs
  | cons f fs ih =>
    have eq : t + (f :: fs).length = t + 1 + fs.length := by
      simp only [List.length_cons]
      omega
    rw [eq, run_cons]
    exact ih (t + 1) (f q) h.2 (h.1 q hs)

def expand {m} (block : Bool → List (Table m)) : List Bool → List (Table m)
  | [] => []
  | b :: bs => block b ++ expand block bs

theorem expand_length {m} (block : Bool → List (Table m)) (W : List Bool)
    (hlen : ∀ b, (block b).length = 4) :
    (expand block W).length = 4 * W.length := by
  induction W with
  | nil => rfl
  | cons b bs ih => simp [expand, hlen, ih]; omega

theorem expand_returns {m} (block : Bool → List (Table m)) (W : List Bool) (q : Fin m)
    (hret : ∀ b, run (block b) q = q) : run (expand block W) q = q := by
  induction W with
  | nil => exact run_nil _
  | cons b bs ih => simpa [expand, run_append, hret] using ih

theorem expand_letters {m} (block : Bool → List (Table m)) (W : List Bool)
    (P : Table m → Prop) (ht : ∀ b f, f ∈ block b → P f) :
    ∀ f ∈ expand block W, P f := by
  induction W with
  | nil => simp [expand]
  | cons b bs ih =>
    intro f hf
    simp only [expand, List.mem_append] at hf
    exact hf.elim (ht b f) (ih f)

structure Segment (m : ℕ) where
  block : Bool → List (Table m)
  included : Fin m
  excluded : Fin m
  probe : Fin m

structure Segment.Valid {m} (s : Segment m) : Prop where
  length : ∀ b, (s.block b).length = 4
  returnIn : ∀ b, run (s.block b) s.included = s.included
  returnOut : ∀ b, run (s.block b) s.excluded = s.excluded
  positive : run ((s.block true).take 1) s.included = s.probe
  negative : run ((s.block false).drop 1) s.probe = s.excluded

theorem segment_readout {m} (s : Segment m) (v : s.Valid) (W : List Bool) (t j : ℕ)
    (hj : j < W.length) (C : ℕ → Fin m → Prop)
    (hc : Coherent C t (expand s.block W)) (start : C t s.included)
    (finish : ¬ C (t + (expand s.block W).length) s.excluded) :
    C (t + 4 * j + 1) s.probe ↔ W[j]? = some true := by
  induction W generalizing t j with
  | nil => simp at hj
  | cons bit bs ih =>
    cases j with
    | zero =>
      let first := (s.block bit).take 1
      let rest := (s.block bit).drop 1 ++ expand s.block bs
      have hconcat : first ++ rest = expand s.block (bit :: bs) := by
        dsimp only [first, rest]
        rw [← List.append_assoc, List.take_append_drop, expand]
      have hfirstlen : first.length = 1 := by simp [first, v.length]
      obtain ⟨hf, hr⟩ := coherent_append C t first rest (by rwa [hconcat])
      cases bit with
      | false =>
        have hout : run rest s.probe = s.excluded := by
          change run ((s.block false).drop 1 ++ expand s.block bs) s.probe = _
          rw [run_append, v.negative, expand_returns _ _ _ v.returnOut]
        have hnot : ¬ C (t + 1) s.probe := by
          intro hit
          have h := coherent_run C (t + first.length) rest s.probe hr (by rwa [hfirstlen])
          rw [hout] at h
          apply finish
          have hlen : first.length + rest.length = (expand s.block (false :: bs)).length := by
            simpa using congrArg List.length hconcat
          exact (by omega : t + first.length + rest.length = t + (expand s.block (false :: bs)).length) ▸ h
        simpa using hnot
      | true =>
        have hin : run first s.included = s.probe := v.positive
        have reached := coherent_run C t first s.included hf start
        simpa [hfirstlen, hin] using reached
    | succ j =>
      rw [expand] at hc finish
      obtain ⟨hf, ht⟩ := coherent_append C t (s.block bit) (expand s.block bs) hc
      have reached := coherent_run C t (s.block bit) s.included hf start
      rw [v.returnIn, v.length] at reached
      rw [v.length] at ht
      have htfin : ¬ C (t + 4 + (expand s.block bs).length) s.excluded := by
        simpa [v.length, Nat.add_assoc] using finish
      have h := ih (t + 4) j (by simpa using hj) ht reached htfin
      have eq : t + 4 + 4 * j + 1 = t + 4 * (j + 1) + 1 := by omega
      rw [eq] at h
      exact h

abbrev OrderedRankThree {m} (f : Table m) :=
  (∀ q r, q ≤ r → f q ≤ f r) ∧ rank f = 3

structure Corner (m : ℕ) where
  early : Segment m
  late : Segment m
  before : Fin 3 → Fin m
  after : Fin 3 → Fin m
  good : Fin 3
  bad : Fin 3
  load : Table m
  bridge : Table m
  idle : Table m

structure Corner.Valid {m} (E : Corner m) : Prop where
  earlyValid : E.early.Valid
  lateValid : E.late.Valid
  afterInjective : ∀ i j, E.after i = E.after j → i = j
  distinct : E.good ≠ E.bad
  earlyIn : E.early.included = E.before E.good
  earlyOut : E.early.excluded = E.before 1
  lateIn : E.late.included = E.after 1
  lateOut : E.late.excluded = E.after E.bad
  loadTrack : ∀ i, E.load (E.before i) = E.before i
  bridgeTrack : ∀ i, E.bridge (E.before i) = E.after i
  idleTrack : ∀ i, E.idle (E.after i) = E.after i
  earlyTrack : ∀ bit i, run (E.early.block bit) (E.before i) = E.before i
  lateTrack : ∀ bit i, run (E.late.block bit) (E.after i) = E.after i
  loadRank : OrderedRankThree E.load
  bridgeRank : OrderedRankThree E.bridge
  idleRank : OrderedRankThree E.idle
  earlyRank : ∀ b f, f ∈ E.early.block b → OrderedRankThree f
  lateRank : ∀ b f, f ∈ E.late.block b → OrderedRankThree f

def word {m} (E : Corner m) (W : List Bool) (p : ℕ) : List (Table m) :=
  [E.load] ++ (expand E.early.block W ++ ([E.bridge] ++
    (expand E.late.block W ++ List.replicate p E.idle)))

theorem replicate_returns {m} (f : Table m) (q : Fin m) (h : f q = q) (p : ℕ) :
    run (List.replicate p f) q = q := by
  induction p with
  | zero => rfl
  | succ p ih => simpa [List.replicate_succ, h] using ih

theorem word_returns {m} (E : Corner m) (V : E.Valid) (W : List Bool) (p : ℕ) (i : Fin 3) :
    run (word E W p) (E.before i) = E.after i := by
  simp [word, run_append, V.loadTrack, expand_returns _ _ _ (fun b => V.earlyTrack b i),
    V.bridgeTrack, expand_returns _ _ _ (fun b => V.lateTrack b i), replicate_returns _ _ (V.idleTrack i)]

theorem word_letters {m} (E : Corner m) (V : E.Valid) (W : List Bool) (p : ℕ) :
    ∀ f ∈ word E W p, OrderedRankThree f := by
  intro f hf
  simp only [word, List.mem_append, List.mem_singleton] at hf
  rcases hf with rfl | hE | rfl | hL | hpad
  · exact V.loadRank
  · exact expand_letters _ _ _ V.earlyRank f hE
  · exact V.bridgeRank
  · exact expand_letters _ _ _ V.lateRank f hL
  · rcases List.mem_replicate.mp hpad with ⟨_, rfl⟩
    exact V.idleRank


theorem interval_rank_three {m} (W : List (Table m)) (i k : ℕ) (hi : i < W.length) (hk : 0 < k)
    (hr : ∀ f ∈ W, rank f = 3) (tracks : Fin 3 → Fin m)
    (htracks : Function.Injective fun j => run W (tracks j)) :
    rank (run ((W.drop i).take k)) = 3 := by
  let lead := W.take i
  let mid := (W.drop i).take k
  let tail := (W.drop i).drop k
  have hmt : mid ++ tail = W.drop i := List.take_append_drop k _
  have hw : lead ++ (mid ++ tail) = W := by rw [hmt]; exact List.take_append_drop i _
  let t := fun j : Fin 3 => run mid (run lead (tracks j))
  have ht : Function.Injective t := by
    intro a b h
    apply htracks
    rw [← hw]
    simpa only [run_append] using congrArg (run tail) h
  have hsubset : Finset.univ.image t ⊆ Finset.univ.image (run mid) := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨run lead (tracks j), Finset.mem_univ _, rfl⟩
  have hlo : 3 ≤ rank (run mid) := by
    simpa [Finset.card_image_of_injective _ ht, rank] using Finset.card_le_card hsubset
  have hn : mid ≠ [] := by
    have hlen : mid.length = min k (W.length-i) := by simp [mid]
    intro emp
    rw [emp, List.length_nil] at hlen
    omega
  have hhi : rank (run mid) ≤ 3 := by
    cases em : mid with
    | nil => exact False.elim (hn em)
    | cons f fs =>
      have hmem : f ∈ W := by rw [← hw, em]; simp
      have hComp : run (f::fs) = run fs ∘ f := rfl
      rw [hComp, rank, ← Finset.image_image]
      exact Finset.card_image_le.trans_eq (hr f hmem)
  exact le_antisymm hhi hlo

theorem word_safe {m} (E : Corner m) (V : E.Valid) (W : List Bool) (p : ℕ) :
    run (word E W p) (E.before E.good) ≠ E.after E.bad := by
  rw [word_returns E V]
  exact fun heq => V.distinct (V.afterInjective _ _ heq)

theorem word_interval_rank {m} (E : Corner m) (V : E.Valid) (W : List Bool) (p j k : ℕ)
    (hj : j < (word E W p).length) (hk : 0 < k) :
    rank (run (((word E W p).drop j).take k)) = 3 := by
  apply interval_rank_three _ _ _ hj hk (fun f hf => (word_letters E V W p f hf).2) E.before
  intro a b h
  apply V.afterInjective
  simpa only [word_returns E V] using h

theorem word_length {m} (E : Corner m) (V : E.Valid) (W : List Bool) (p : ℕ) :
    (word E W p).length + 1 = 8 * W.length + p + 3 := by
  simp [word, expand_length _ _ V.earlyValid.length, expand_length _ _ V.lateValid.length]
  omega

/-- If the middle track is absent at the junction, the first
restriction is forced. Otherwise the second restriction is forced. -/
theorem sticky_readout {m} (E : Corner m) (V : E.Valid) (W : List Bool) (p : ℕ)
    (C : ℕ → Fin m → Prop) (hc : Coherent C 0 (word E W p))
    (start : C 0 (E.before E.good))
    (finish : ¬ C (word E W p).length (E.after E.bad)) :
    (∀ j < W.length, C (4*j+2) E.early.probe ↔ W[j]? = some true) ∨
      (∀ j < W.length, C (4*W.length+4*j+3) E.late.probe ↔ W[j]? = some true) := by
  classical
  let e := expand E.early.block W
  let l := expand E.late.block W
  let pad := List.replicate p E.idle
  have helen : e.length = 4 * W.length := expand_length _ _ V.earlyValid.length
  have hclosed : Coherent C 1 (e ++ ([E.bridge] ++ (l ++ pad))) := hc.2
  have hstart : C 1 E.early.included := by
    have h := hc.1 _ start
    change C 1 (E.load (E.before E.good)) at h
    simpa only [V.earlyIn, V.loadTrack] using h
  obtain ⟨hearly, htail⟩ := coherent_append C 1 e ([E.bridge] ++ (l ++ pad)) hclosed
  by_cases hmid : C (1 + e.length) (E.before 1)
  · right
    have hlt : Coherent C (1 + e.length + 1) (l ++ pad) := htail.2
    have hstartLate : C (1 + e.length + 1) E.late.included := by
      have h := htail.1 (E.before 1) hmid
      simpa only [V.lateIn, V.bridgeTrack] using h
    obtain ⟨hlate, hlast⟩ := coherent_append C (1 + e.length + 1) l pad hlt
    have hfinishLate : ¬ C ((1 + e.length + 1) + l.length) E.late.excluded := by
      intro h
      have endReached := coherent_run C ((1 + e.length + 1) + l.length) pad E.late.excluded hlast h
      rw [V.lateOut, show run pad (E.after E.bad) = E.after E.bad from
        replicate_returns _ _ (V.idleTrack E.bad) _] at endReached
      have hlen : (word E W p).length = (1 + e.length + 1) + l.length + pad.length := by
        simp [word, e, l, pad]
        omega
      exact finish (hlen.symm ▸ endReached)
    intro j hj
    have h := segment_readout E.late V.lateValid W (1 + e.length + 1) j hj C hlate hstartLate hfinishLate
    rw [helen, show 1 + 4 * W.length + 1 + 4*j + 1 = 4*W.length+4*j+3 by omega] at h
    exact h
  · left
    intro j hj
    have hfin : ¬ C (1 + e.length) E.early.excluded := by
      simpa only [V.earlyOut] using hmid
    have h := segment_readout E.early V.earlyValid W 1 j hj C hearly hstart hfin
    rw [show 1 + 4*j + 1 = 4*j+2 by omega] at h
    exact h

def F : Table 4 := ![0,1,2,2]
def G : Table 4 := ![0,0,1,2]
def H : Table 4 := ![0,2,3,3]

def blockFour (b : Bool) : List (Table 4) :=
  if b then [F,F,F,F] else [H,G,F,F]

def exampleFour : Corner 4 where
  early := ⟨blockFour, 2, 1, 2⟩
  late := ⟨blockFour, 1, 0, 1⟩
  before := ![0,1,2]
  after := ![0,1,2]
  good := 2
  bad := 0
  load := F
  bridge := F
  idle := F

def a0 : Table 5 := ![0,0,2,2,4]
def a1 : Table 5 := ![1,2,2,2,4]
def b0 : Table 5 := ![0,1,1,3,3]
def b1 : Table 5 := ![0,2,3,3,3]

def blockFive (zero one : Table 5) (b : Bool) : List (Table 5) :=
  if b then [one,zero,zero,zero] else [zero,one,zero,zero]

def exampleFive : Corner 5 where
  early := ⟨blockFive a0 a1, 0, 2, 1⟩
  late := ⟨blockFive b0 b1, 1, 3, 2⟩
  before := ![0,2,4]
  after := ![0,1,3]
  good := 0
  bad := 2
  load := a0
  bridge := b0
  idle := b0


theorem blockFour_rank (b : Bool) (f : Table 4) (hf : f ∈ blockFour b) :
    OrderedRankThree f := by
  cases b
  · simp [blockFour] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  · have eq : f = F := by simpa [blockFour] using hf
    subst f
    decide

theorem blockFive_rank (zero one : Table 5) (hz : OrderedRankThree zero)
    (ho : OrderedRankThree one) (b : Bool) (f : Table 5) (hf : f ∈ blockFive zero one b) :
    OrderedRankThree f := by
  have h : f = zero ∨ f = one := by
    cases b <;> simpa [blockFive, or_comm, or_left_comm] using hf
  rcases h with rfl | rfl
  · exact hz
  · exact ho

theorem exampleFour_valid : exampleFour.Valid := by
  constructor
  · constructor <;> decide
  · constructor <;> decide
  all_goals first | exact blockFour_rank | decide

theorem exampleFive_valid : exampleFive.Valid := by
  constructor
  · constructor <;> decide
  · constructor <;> decide
  all_goals first | exact blockFive_rank a0 a1 (by decide) (by decide) |
    exact blockFive_rank b0 b1 (by decide) (by decide) | decide

def letterFour : Fin 3 → Table 4 := ![F,G,H]
def letterFive : Fin 4 → Table 5 := ![a0,a1,b0,b1]

def imageFour : Fin 3 → Fin 3 → Fin 4 := ![![0,1,2], ![0,1,2], ![0,2,3]]
def kernelFour : Fin 3 → Fin 4 → Fin 3 := ![![0,1,2,2], ![0,0,1,2], ![0,1,2,2]]

def imageFive : Fin 4 → Fin 3 → Fin 5 := ![![0,2,4], ![1,2,4], ![0,1,3], ![0,2,3]]
def kernelFive : Fin 4 → Fin 5 → Fin 3 :=
  ![![0,0,1,1,2], ![0,1,1,1,2], ![0,1,1,2,2], ![0,1,2,2,2]]

theorem labels_four : ∀ i q, letterFour i q = imageFour i (kernelFour i q) := by decide

theorem labels_five : ∀ i q, letterFive i q = imageFive i (kernelFive i q) := by decide

theorem adjacency_four : ∀ i j : Fin 3,
    rank (letterFour j ∘ letterFour i) = 3 ↔
      (i ≠ 2 ∧ (j = 0 ∨ j = 2)) ∨ (i = 2 ∧ j = 1) := by decide

theorem adjacency_five : ∀ i j : Fin 4,
    rank (letterFive j ∘ letterFive i) = 3 ↔
      (i = 0 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨ (i = 1 ∧ j = 0) ∨
      (i = 2 ∧ (j = 2 ∨ j = 3)) ∨ (i = 3 ∧ j = 2) := by decide

theorem implications_four : ∀ i j : Fin 3,
    (∃ f g, kernelFour g (imageFour f i) = j) ↔
      i = j ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨ (i = 2 ∧ j = 1) := by decide

theorem implications_A : ∀ i j : Fin 3,
    (∃ f g : Fin 4, f ≤ 1 ∧ g ≤ 1 ∧ kernelFive g (imageFive f i) = j) ↔
      i = j ∨ (i = 0 ∧ j = 1) := by decide

theorem implications_B : ∀ i j : Fin 3,
    (∃ f g : Fin 4, 2 ≤ f ∧ 2 ≤ g ∧ kernelFive g (imageFive f i) = j) ↔
      i = j ∨ (i = 1 ∧ j = 2) := by decide

/-- No state can be both an actual good image and in a bad fiber in
either example, even allowing different letters in the two conditions. -/
theorem no_fixed_probe_four : ∀ f g, kernelFour g (imageFour f 2) ≠ 0 := by decide
theorem no_fixed_probe_five : ∀ f g, kernelFive g (imageFive f 0) ≠ 2 := by decide

theorem easy_absorption : ∀ q : Fin 4, q ≠ 0 →
    (![0,1,1,2] : Table 4) q ≠ 0 ∧ (![0,1,3,3] : Table 4) q ≠ 0 := by decide

end StickyRankThree
