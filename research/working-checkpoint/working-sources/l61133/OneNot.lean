import PEqualNP.Library.LRAT.PromiseN

namespace PnPL61133.OneNot

open PEqualNP.Library.LRAT

def rows : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12]

def g (r : Nat) : Bool := (278 : Nat).testBit r

private def Subrow (r t : Nat) : Prop :=
  ∀ i : Fin 4, r.testBit i.val ≤ t.testBit i.val

private theorem and_mono : ∀ a b c d : Bool, a ≤ c → b ≤ d →
    (a && b) ≤ (c && d) := by decide +kernel

private theorem or_mono : ∀ a b c d : Bool, a ≤ c → b ≤ d →
    (a || b) ≤ (c || d) := by decide +kernel

private theorem nonnegating (op : Nat) (h : op ≠ 3) {a b c d : Bool}
    (left : a ≤ c) (right : b ≤ d) : LinkN.gfun op a b ≤ LinkN.gfun op c d := by
  by_cases h0 : op = 0
  · simpa [LinkN.gfun, h0] using and_mono a b c d left right
  by_cases h1 : op = 1
  · simpa [LinkN.gfun, h0, h1] using or_mono a b c d left right
  simp [LinkN.gfun, h0, h1, h]

private theorem source_le (M : LinkN.Model) {r t : Nat} (h : Subrow r t)
    (j k : Nat) (earlier : ∀ i < j, M.w i r ≤ M.w i t) :
    M.sv 4 j k r ≤ M.sv 4 j k t := by
  unfold LinkN.Model.sv
  split
  · next small => exact h ⟨k, small⟩
  split
  · exact earlier (k - 4) (by omega)
  · exact le_rfl

private theorem flipsAt (M : LinkN.Model) (hv : LinkN.Valid 4 7 g (· ∈ rows) M)
    {j : Nat} (hj : j < 7) (hop : M.op j = 3)
    (unique : ∀ k < 7, M.op k = 3 → k = j)
    {r t : Nat} (hr : r ∈ rows) (ht : t ∈ rows) (sub : Subrow r t)
    (positive : g r = true) (negative : g t = false) :
    M.sv 4 j (M.s1 j) r = false ∧ M.sv 4 j (M.s1 j) t = true := by
  have inverted : ¬ M.w j r ≤ M.w j t := by
    intro hjle
    have wires : ∀ k < 7, M.w k r ≤ M.w k t := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        by_cases same : k = j
        · simpa [same] using hjle
        have good : M.op k ≠ 3 := fun eq => same (unique k hk eq)
        have prev (i : Nat) (hi : i < k) := ih i hi (hi.trans hk)
        rw [hv.w_eq k hk r hr, hv.w_eq k hk t ht]
        exact nonnegating _ good (source_le M sub k _ prev) (source_le M sub k _ prev)
    have out := source_le M sub 7 M.so wires
    rw [hv.out_eq r hr, hv.out_eq t ht, positive, negative] at out
    exact (by decide : ¬ true ≤ false) out
  have atR := hv.w_eq j hj r hr
  have atT := hv.w_eq j hj t ht
  simp only [hop] at atR atT
  simp [LinkN.gfun] at atR atT
  rw [atR, atT] at inverted
  cases hrval : M.sv 4 j (M.s1 j) r <;>
    cases htval : M.sv 4 j (M.s1 j) t <;> simp_all

private def mate (r : Nat) : Nat :=
  ([0, 3, 3, 1, 5, 1, 2, 0, 9, 1, 2, 0, 4] : List Nat).getD r 0

private theorem rowMate : ∀ r : Fin 16, r.val ∈ rows → mate r.val ∈ rows ∧
    (if g r.val then g (mate r.val) = false ∧ Subrow r.val (mate r.val)
      else g (mate r.val) = true ∧ Subrow (mate r.val) r.val) := by
  unfold Subrow
  decide +kernel

theorem notInput_eq (M : LinkN.Model) (hv : LinkN.Valid 4 7 g (· ∈ rows) M)
    {j : Nat} (hj : j < 7) (hop : M.op j = 3)
    (unique : ∀ k < 7, M.op k = 3 → k = j) :
    ∀ r ∈ rows, M.sv 4 j (M.s1 j) r = !(g r) := by
  intro r hr
  have small : r < 16 := by
    simp [rows] at hr
    omega
  obtain ⟨hm, test⟩ := rowMate ⟨r, small⟩ hr
  cases hx : g r with
  | false =>
    have facts : g (mate r) = true ∧ Subrow (mate r) r := by simpa [hx] using test
    simpa [hx] using (flipsAt M hv hj hop unique hm hr facts.2 facts.1 hx).2
  | true =>
    have facts : g (mate r) = false ∧ Subrow r (mate r) := by simpa [hx] using test
    simpa [hx] using (flipsAt M hv hj hop unique hr hm facts.2 hx facts.1).1

private def monoPrefix (M : LinkN.Model) (j : Nat) : Link.Model where
  op := fun k => if k < j then M.op k else 2
  s1 := fun k => if k < j then M.s1 k else 4 + k
  s2 := fun k => if k < j then M.s2 k else 4 + k
  w := fun k r => if k < j then M.w k r else true
  so := M.s1 j

private theorem prefixSource (M : LinkN.Model) (j k src r : Nat) (hk : k ≤ j) :
    (monoPrefix M j).sv 4 k src r = M.sv 4 k src r := by
  unfold Link.Model.sv LinkN.Model.sv
  by_cases raw : src < 4
  · simp [raw]
  by_cases before : src < 4 + k
  · have inPrefix : src - 4 < j := by omega
    simp [raw, before, monoPrefix, inPrefix]
  · simp [raw, before]

private theorem gate_agrees (op : Nat) (hop : op ≠ 3) (a b : Bool) :
    Link.gfun op a b = LinkN.gfun op a b := by
  simp [Link.gfun, LinkN.gfun, hop]

theorem monoValid (M : LinkN.Model) (hv : LinkN.Valid 4 7 g (· ∈ rows) M)
    {j : Nat} (hj : j < 7) (hop : M.op j = 3)
    (unique : ∀ k < 7, M.op k = 3 → k = j) :
    ∃ P : Link.Model, Link.Valid 4 6 (fun r => !(g r)) (· ∈ rows) P := by
  have eq := notInput_eq M hv hj hop unique
  have readBound : M.s1 j < 4 + j := by
    by_contra! bound
    have e := eq 3 (by decide)
    have notRaw : ¬ M.s1 j < 4 := by omega
    simp [LinkN.Model.sv, notRaw, not_lt.mpr bound, g] at e
    exact (by decide +kernel : ¬ (278 : Nat).testBit 3 = true) e
  refine ⟨monoPrefix M j, ?_⟩
  constructor
  · intro k hk
    by_cases before : k < j
    · have op := hv.op_lt k (by omega)
      have hnot : M.op k ≠ 3 := fun h => (Nat.ne_of_lt before) (unique k (by omega) h)
      simpa [monoPrefix, before] using (show M.op k < 3 by omega)
    · simp [monoPrefix, before]
  · intro k hk
    by_cases before : k < j
    · simpa [monoPrefix, before] using hv.s1_le k (by omega)
    · simp [monoPrefix, before]
  · intro k hk
    by_cases before : k < j
    · simpa [monoPrefix, before] using hv.s2_le k (by omega)
    · simp [monoPrefix, before]
  · change M.s1 j ≤ 4 + 6
    omega
  · intro k hk r hr
    by_cases before : k < j
    · have hnot : M.op k ≠ 3 := fun h => (Nat.ne_of_lt before) (unique k (by omega) h)
      simp only [monoPrefix, ite_eq_left before]
      change M.w k r = Link.gfun (M.op k)
        ((monoPrefix M j).sv 4 k (M.s1 k) r) ((monoPrefix M j).sv 4 k (M.s2 k) r)
      rw [prefixSource M j k _ r (by omega), prefixSource M j k _ r (by omega), gate_agrees _ hnot]
      exact hv.w_eq k (by omega) r hr
    · simp [monoPrefix, before, Link.gfun]
  · intro r hr
    have shift : (monoPrefix M j).sv 4 6 (M.s1 j) r = M.sv 4 j (M.s1 j) r := by
      by_cases raw : M.s1 j < 4
      · simp [Link.Model.sv, LinkN.Model.sv, raw]
      · have reach : M.s1 j < 4 + 6 := by omega
        have widx : M.s1 j - 4 < j := by omega
        simp [Link.Model.sv, LinkN.Model.sv, monoPrefix, raw, reach, readBound, widx]
    change (monoPrefix M j).sv 4 6 (M.s1 j) r = !(g r)
    exact shift.trans (eq r hr)

end PnPL61133.OneNot
