import Mathlib

namespace PEqualNP.Research.IdempotentTriangularRank

open Finset

def retain {α : Type*} (row : α → Bool → Bool) (a : α) : Prop :=
  row a false = false ∧ row a true = true

local instance {α : Type*} (row : α → Bool → Bool) (a : α) :
    Decidable (retain row a) :=
  inferInstanceAs (Decidable (_ ∧ _))

local instance {α β : Type*} [DecidableEq α] [DecidableEq β] :
    DecidableEq (α ×ₗ β) :=
  inferInstanceAs (DecidableEq (α × β))

def extend {α β : Type*} (upper : α → α) (row : α → β → β)
    (x : α ×ₗ β) : α ×ₗ β :=
  toLex (upper (ofLex x).1, row (ofLex x).1 (ofLex x).2)

private theorem row_mono {α : Type*} [LinearOrder α]
    {upper : α → α} {row : α → Bool → Bool}
    (ord : Monotone (extend upper row)) (a : α) : row a false ≤ row a true := by
  have h := ord (show toLex (a, false) ≤ toLex (a, true) by
    simp [Prod.Lex.toLex_le_toLex])
  simpa [extend, Prod.Lex.toLex_le_toLex] using h

private theorem upper_idem {α β : Type*} [Nonempty β]
    {upper : α → α} {row : α → β → β}
    (idem : ∀ x, extend upper row (extend upper row x) = extend upper row x) :
    ∀ a, upper (upper a) = upper a := by
  intro a
  let b : β := Classical.choice inferInstance
  exact congrArg (fun x : α ×ₗ β => (ofLex x).1) (idem (toLex (a, b)))

theorem nonconstant_block_prefix_fixed {α β : Type*} [LinearOrder α] [LinearOrder β]
    {upper : α → α} {row : α → β → β}
    (ord : Monotone (extend upper row))
    (idem : ∀ x, extend upper row (extend upper row x) = extend upper row x)
    {a : α} {b c : β} (diff : row a b ≠ row a c) : upper a = a := by
  have hu : upper (upper a) = upper a :=
    congrArg (fun x : α ×ₗ β => (ofLex x).1) (idem (toLex (a, b)))
  have hf (d : β) : row (upper a) (row a d) = row a d :=
    congrArg (fun x : α ×ₗ β => (ofLex x).2) (idem (toLex (a, d)))
  rcases lt_trichotomy a (upper a) with lt | eq | gt
  · have le_pair (v w : β) : row a v ≤ row a w := by
      have h := ord (show toLex (a, v) ≤ toLex (upper a, row a w) by
        exact Prod.Lex.toLex_le_toLex.mpr (Or.inl lt))
      simpa [extend, hu, hf, Prod.Lex.toLex_le_toLex] using h
    exact False.elim (diff (le_antisymm (le_pair b c) (le_pair c b)))
  · exact eq.symm
  · have le_pair (v w : β) : row a v ≤ row a w := by
      have h := ord (show toLex (upper a, row a v) ≤ toLex (a, w) by
        exact Prod.Lex.toLex_le_toLex.mpr (Or.inl gt))
      simpa [extend, hu, hf, Prod.Lex.toLex_le_toLex] using h
    exact False.elim (diff (le_antisymm (le_pair b c) (le_pair c b)))

theorem retaining_prefix_fixed {α : Type*} [LinearOrder α]
    {upper : α → α} {row : α → Bool → Bool}
    (ord : Monotone (extend upper row))
    (idem : ∀ x, extend upper row (extend upper row x) = extend upper row x)
    {a : α} (retains : retain row a) : upper a = a :=
  nonconstant_block_prefix_fixed ord idem
    (show row a false ≠ row a true by rw [retains.1, retains.2]; decide)

private theorem image_eq_fixed {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (idem : ∀ a, f (f a) = f a) :
    univ.image f = univ.filter (fun a => f a = a) := by
  ext a
  simp only [mem_image, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨b, rfl⟩
    exact idem b
  · intro h
    exact ⟨a, h⟩

theorem card_image_extend_blocks {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    [DecidableEq α] [DecidableEq β] [LinearOrder α] [LinearOrder β]
    {upper : α → α} {row : α → β → β}
    (ord : Monotone (extend upper row))
    (idem : ∀ x, extend upper row (extend upper row x) = extend upper row x) :
    (univ.image (extend upper row)).card =
      (univ.image upper).card + ∑ a, ((univ.image (row a)).card - 1) := by
  let e : (Σ _ : α, β) ↪ (α ×ₗ β) :=
    ⟨fun p => toLex (p.1, p.2), by
      intro p q h
      exact Sigma.ext (congrArg (fun x => (ofLex x).1) h)
        (heq_of_eq (congrArg (fun x => (ofLex x).2) h))⟩
  let U := univ.filter (fun a => upper a = a)
  let B (a : α) := univ.filter (fun b => row a b = b)
  let r (a : α) := (univ.image (row a)).card
  have hfixed : univ.filter (fun x => extend upper row x = x) = (U.sigma B).map e := by
    ext x
    rcases x with ⟨a, b⟩
    change toLex (a, b) ∈ univ.filter (fun x => extend upper row x = x) ↔
      toLex (a, b) ∈ (U.sigma B).map e
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_sigma, U, B, e]
    change (upper a, row a b) = (a, b) ↔
      ∃ p : Σ _ : α, β, (upper p.1 = p.1 ∧ row p.1 p.2 = p.2) ∧
        (p.1, p.2) = (a, b)
    constructor
    · intro h
      exact ⟨⟨a, b⟩, Prod.mk.inj h, rfl⟩
    · rintro ⟨⟨c, d⟩, hc, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Prod.ext hc.1 hc.2
  let b₀ : β := Classical.choice inferInstance
  have hpos (a : α) : 0 < r a :=
    card_pos.mpr ⟨row a b₀, mem_image_of_mem _ (mem_univ _)⟩
  have hrow_fixed (a : α) (ha : a ∈ U) : (B a).card = r a := by
    have hu : upper a = a := (mem_filter.mp ha).2
    have row_idem (b : β) : row a (row a b) = row a b := by
      have h := congrArg (fun x : α ×ₗ β => (ofLex x).2) (idem (toLex (a, b)))
      change row (upper a) (row a b) = row a b at h
      simpa [hu] using h
    exact congrArg Finset.card (image_eq_fixed (row a) row_idem).symm
  have hsingle (a : α) (ha : a ∉ U) : r a = 1 := by
    have heq : row a = fun _ => row a b₀ := by
      funext b
      by_contra different
      exact ha (mem_filter.mpr ⟨mem_univ _, nonconstant_block_prefix_fixed ord idem different⟩)
    change (univ.image (row a)).card = 1
    rw [heq, image_const univ_nonempty, card_singleton]
  rw [image_eq_fixed _ idem, hfixed, card_map, card_sigma,
    image_eq_fixed _ (upper_idem idem)]
  change (∑ a ∈ U, (B a).card) = U.card + ∑ a, (r a - 1)
  calc
    (∑ a ∈ U, (B a).card) = ∑ a ∈ U, (1 + (r a - 1)) := by
      apply sum_congr rfl
      intro a ha
      rw [hrow_fixed a ha]
      have := hpos a
      omega
    _ = U.card + ∑ a ∈ U, (r a - 1) := by simp [sum_add_distrib]
    _ = U.card + ∑ a, (r a - 1) := by
      congr 1
      apply sum_subset (subset_univ U)
      intro a _ ha
      rw [hsingle a ha]
      rfl

theorem card_image_extend {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    {upper : α → α} {row : α → Bool → Bool}
    (ord : Monotone (extend upper row))
    (idem : ∀ x, extend upper row (extend upper row x) = extend upper row x) :
    (univ.image (extend upper row)).card =
      (univ.image upper).card + (univ.filter (retain row)).card := by
  rw [card_image_extend_blocks ord idem, card_filter]
  congr 1
  apply sum_congr rfl
  intro a _
  have all_bits : (univ : Finset Bool) = {false, true} := by decide
  have h := row_mono ord a
  rw [all_bits, image_insert, image_singleton]
  cases h0 : row a false <;> cases h1 : row a true <;> simp_all [retain]
  exact (by decide : ¬ true ≤ false) h

def run {α : Type*} (word : List (α → α)) (start : α) : α :=
  word.foldl (fun x g => g x) start

private theorem run_preserves_key {α : Type*} (key : α → Option α)
    {word : List (α → α)}
    (preserve : ∀ g ∈ word, ∀ {x a}, key x = some a → key (g x) = some a)
    {x a : α} (h : key x = some a) : key (run word x) = some a := by
  induction word generalizing x with
  | nil => exact h
  | cons g rest ih =>
    exact ih (fun g' hg' => preserve g' (List.mem_cons_of_mem g hg'))
      (preserve g (List.mem_cons_self) h)

theorem card_word_at_protected_letter {α : Type*} [Fintype α] [DecidableEq α]
    (before after : List (α → α)) (f : α → α) (key : α → Option α)
    (separate : ∀ x, key (f x) = some (f x))
    (preserve : ∀ g ∈ before ++ f :: after,
      ∀ {x a}, key x = some a → key (g x) = some a) :
    (univ.image (fun x => run after (f (run before x)))).card = (univ.image f).card := by
  have preserve_before : ∀ g ∈ before, ∀ {x a},
      key x = some a → key (g x) = some a :=
    fun g hg => preserve g (List.mem_append_left _ hg)
  have preserve_after : ∀ g ∈ after, ∀ {x a},
      key x = some a → key (g x) = some a :=
    fun g hg => preserve g (List.mem_append_right _ (List.mem_cons_of_mem f hg))
  have hit (x : α) : f (run before (f x)) = f x := by
    have h := run_preserves_key key preserve_before (separate x)
    have hf := preserve f (List.mem_append_right _ List.mem_cons_self) h
    exact Option.some.inj ((separate (run before (f x))).symm.trans hf)
  have inject : Set.InjOn (run after) ↑(univ.image f) := by
    intro a ha b hb equal
    obtain ⟨x, _, rfl⟩ := mem_image.mp (show a ∈ univ.image f from ha)
    obtain ⟨y, _, rfl⟩ := mem_image.mp (show b ∈ univ.image f from hb)
    have hx := run_preserves_key key preserve_after (separate x)
    have hy := run_preserves_key key preserve_after (separate y)
    exact Option.some.inj (hx.symm.trans ((congrArg key equal).trans hy))
  have image_eq : univ.image (fun x => run after (f (run before x))) =
      (univ.image f).image (run after) := by
    ext a
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨f (run before x), ⟨run before x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨f x, by rw [hit]⟩
  rw [image_eq, card_image_of_injOn inject]

private abbrev State (α β : Type*) := α ×ₗ (Bool ×ₗ β)

def state {α β : Type*} (a : α) (b : Bool) (z : β) : State α β :=
  toLex (a, toLex (b, z))

def writeTail {α β : Type*} (q : α → β) (x : State α β) : State α β :=
  state (ofLex x).1 (ofLex (ofLex x).2).1 (q (ofLex x).1)

def mergeUpper {α β : Type*} [Top β] (x : State α β) : State α β :=
  let rest := ofLex (ofLex x).2
  state (ofLex x).1 false (if rest.1 then ⊤ else rest.2)

theorem writeTail_mono {α β : Type*} [LinearOrder α] [LinearOrder β] (q : α → β) :
    Monotone (writeTail q) := by
  rintro ⟨a, b, z⟩ ⟨a', b', z'⟩ h
  change state a b z ≤ state a' b' z' at h
  change state a b (q a) ≤ state a' b' (q a')
  simp only [state, Prod.Lex.toLex_le_toLex] at h ⊢
  rcases h with h | ⟨rfl, h | ⟨rfl, _⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl, Or.inl h⟩
  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩

theorem mergeUpper_mono {α β : Type*} [LinearOrder α] [LinearOrder β] [OrderTop β] :
    Monotone (mergeUpper : State α β → State α β) := by
  rintro ⟨a, b, z⟩ ⟨a', b', z'⟩ h
  change state a b z ≤ state a' b' z' at h
  change state a false (if b then ⊤ else z) ≤ state a' false (if b' then ⊤ else z')
  simp only [state, Prod.Lex.toLex_le_toLex] at h ⊢
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · exact Or.inl h
  · refine Or.inr ⟨rfl, Or.inr ⟨trivial, ?_⟩⟩
    cases b <;> cases b'
    · exact (lt_irrefl false h).elim
    · exact le_top
    · exact ((by decide : ¬ true < false) h).elim
    · exact (lt_irrefl true h).elim
  · refine Or.inr ⟨rfl, Or.inr ⟨trivial, ?_⟩⟩
    cases b
    · exact h
    · exact le_rfl

theorem writeTail_idempotent {α β : Type*} (q : α → β) (x : State α β) :
    writeTail q (writeTail q x) = writeTail q x := rfl

theorem mergeUpper_idempotent {α β : Type*} [Top β] (x : State α β) :
    mergeUpper (mergeUpper x) = mergeUpper x := rfl

def laneImage {α β : Type*} [DecidableEq β] [Top β] (q : α → β) (a : α) : Finset β :=
  {q a, ⊤}

theorem card_two_retractions_add_top {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Top β] (q : α → β) :
    (univ.image (fun x : State α β => mergeUpper (writeTail q x))).card +
      (univ.filter (fun a => q a = ⊤)).card = 2 * Fintype.card α := by
  let e : (Σ _ : α, β) ↪ State α β :=
    ⟨fun p => state p.1 false p.2, by
      intro p q h
      exact Sigma.ext (congrArg (fun x => (ofLex x).1) h)
        (heq_of_eq (congrArg (fun x => (ofLex (ofLex x).2).2) h))⟩
  have himage : univ.image (fun x : State α β => mergeUpper (writeTail q x)) =
      (univ.sigma (laneImage q)).map e := by
    ext x
    simp only [mem_image, mem_map, mem_sigma, mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, b, z⟩, rfl⟩
      cases b
      · exact ⟨⟨a, q a⟩, by simp [laneImage], rfl⟩
      · exact ⟨⟨a, ⊤⟩, by simp [laneImage], rfl⟩
    · rintro ⟨⟨a, u⟩, hu, rfl⟩
      simp only [laneImage, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨state a false (q a), rfl⟩
      · exact ⟨state a true ⊤, rfl⟩
  rw [himage, card_map, card_sigma, card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _ : α, 2 := by
      apply sum_congr rfl
      intro a _
      by_cases h : q a = ⊤
      · simp [laneImage, h]
      · simp [laneImage, h]
    _ = 2 * Fintype.card α := by simp [Nat.mul_comm]

end PEqualNP.Research.IdempotentTriangularRank

#print axioms PEqualNP.Research.IdempotentTriangularRank.retaining_prefix_fixed
#print axioms PEqualNP.Research.IdempotentTriangularRank.nonconstant_block_prefix_fixed
#print axioms PEqualNP.Research.IdempotentTriangularRank.card_image_extend_blocks
#print axioms PEqualNP.Research.IdempotentTriangularRank.card_image_extend
#print axioms PEqualNP.Research.IdempotentTriangularRank.card_word_at_protected_letter
#print axioms PEqualNP.Research.IdempotentTriangularRank.writeTail_mono
#print axioms PEqualNP.Research.IdempotentTriangularRank.mergeUpper_mono
#print axioms PEqualNP.Research.IdempotentTriangularRank.writeTail_idempotent
#print axioms PEqualNP.Research.IdempotentTriangularRank.mergeUpper_idempotent
#print axioms PEqualNP.Research.IdempotentTriangularRank.card_two_retractions_add_top
