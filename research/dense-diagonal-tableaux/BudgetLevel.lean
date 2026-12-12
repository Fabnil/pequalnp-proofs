import Mathlib
import BudgetPredicate
import PEqualNP.Defs.MetaComplexity

namespace EXPTableauAddress.Budget

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.CircuitLowerBounds (Circuit)
open PEqualNP.MetaComplexity (FanInTwo)

abbrev Reads := List Bool × List Bool → List (List Bool)
abbrev Tests := Set (List Bool × List Bool)

/-- The second existential level in the bounded-word form accepted by `og-6e47312b9158`. -/
def LevelTwo (H : Language Bool) : Prop :=
  ∃ (R : Tests) (q : Polynomial ℕ), DecidableInPolyTime encodePair R ∧
    ∀ y : List Bool, y ∈ H ↔ ∃ c : List Bool, c.length ≤ q.eval y.length ∧
      ∀ u : List Bool, u.length ≤ q.eval y.length → (y, encodeQueryList [c, u]) ∈ R

def budgetLanguage (p : Polynomial ℕ) (readAt : Reads) (test : Tests) : Language Bool :=
  {y | ∃ (x : List Bool) (s : ℕ) (C : Circuit), y = pack x (List.replicate s true) ∧
    FanInTwo C ∧ C.size ≤ s ∧ ∀ u : List Bool, u.length = p.eval x.length →
      (pack x u, (readAt (x, u)).map (C.eval ·)) ∈ test}

/-- The typed conclusion of the already checked local-query compiler `og-88efd6820618`. -/
def LocalQueryCompiler : Prop :=
  ∀ (e : List Bool × List Bool → Bool) (test : Tests) (readAt : Reads) (p : Polynomial ℕ),
    ComputableInPolyTime encodePair Computability.encodeBool e →
    ComputableInPolyTime encodePair encodeQueryList readAt →
    DecidableInPolyTime encodePair test →
    ∃ R : Tests, DecidableInPolyTime encodePair R ∧
      ∀ x c u : List Bool,
        ((x, encodeQueryList [c, u]) ∈ R ↔ (u.length = p.eval x.length →
          (pack x u, (readAt (x, u)).map (fun v => e (pack x v, c))) ∈ test))

/-- The properties of the project circuit codec needed for the budget language.
The length bound concerns normalized circuits, since raw wire references are unbounded. -/
structure CircuitCodec where
  encode : ℕ → Circuit → List Bool
  valid : List Bool → Bool
  count : List Bool → List Bool
  eval : List Bool × List Bool → Bool
  valid_cpt : ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool valid
  count_cpt : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) count
  eval_cpt : ComputableInPolyTime encodePair Computability.encodeBool eval
  valid_iff : ∀ c, valid c = true ↔ ∃ n C, c = encode n C ∧ FanInTwo C
  arity_encode : ∀ n C, (hd (encode n C)).length = n
  count_encode : ∀ n C, (count (encode n C)).length = C.size
  eval_encode : ∀ n C (u : List Bool), FanInTwo C → u.length = n → eval (encode n C, u) = C.eval u
  normalize : ∀ n C, FanInTwo C → ∃ D, FanInTwo D ∧ D.size = C.size ∧
    (encode n D).length ≤ 16 * (C.size + 1) * (n + C.size + 1) ∧
    ∀ u : List Bool, u.length = n → D.eval u = C.eval u

private theorem pack_length (x u : List Bool) : (pack x u).length = 2 * x.length + 1 + u.length := by
  induction x with
  | nil => simp [pack, PEqualNP.CircuitLowerBounds.encodeList, Nat.add_comm]
  | cons a x ih =>
    change (true :: a :: pack x u).length = 2 * (a :: x).length + 1 + u.length
    simp only [List.length_cons, ih]
    omega

noncomputable def witnessBound (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 16 * (Polynomial.X + 1) * (p + Polynomial.X + 1)

private theorem eval_witnessBound (p : Polynomial ℕ) (N : ℕ) :
    (witnessBound p).eval N = 16 * (N + 1) * (p.eval N + N + 1) := by
  simp [witnessBound, Polynomial.eval_mul, Polynomial.eval_add]

private theorem eval_witnessBound_ge (p : Polynomial ℕ) {n N : ℕ} (h : n ≤ N) :
    p.eval n ≤ (witnessBound p).eval N := by
  rw [eval_witnessBound]
  have hPN : p.eval n ≤ p.eval N := PEqualNP.Library.Machines.eval_mono p h
  have hpos : 1 ≤ 16 * (N + 1) := by omega
  calc
    p.eval n ≤ p.eval N + N + 1 := by omega
    _ = 1 * (p.eval N + N + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hpos

theorem budget_in_levelTwo (p : Polynomial ℕ) (readAt : Reads) (test : Tests)
    (codec : CircuitCodec) (compileLocal : LocalQueryCompiler)
    (readAt_cpt : ComputableInPolyTime encodePair encodeQueryList readAt)
    (test_cpt : DecidableInPolyTime encodePair test)
    (queryWidth : ∀ x u : List Bool, u.length = p.eval x.length →
      ∀ v ∈ readAt (x, u), v.length = p.eval x.length) :
    LevelTwo (budgetLanguage p readAt test) := by
  let e := fun a : List Bool × List Bool => codec.eval (a.2, (unpack a.1).2)
  have address := cpt_comp cpt_fst unpackRight_cpt
  have packed := cpt_pairG cpt_snd address
  have he : ComputableInPolyTime encodePair Computability.encodeBool e := cpt_comp packed codec.eval_cpt
  obtain ⟨R, hR, hlocal⟩ := compileLocal e test readAt p he readAt_cpt test_cpt
  have replies (x u : List Bool) (hu : u.length = p.eval x.length)
      (C : Circuit) (hC : FanInTwo C) :
      (readAt (x, u)).map (fun v => e (pack x v, codec.encode (p.eval x.length) C)) =
        (readAt (x, u)).map (C.eval ·) := by
    apply List.map_congr_left
    intro v hv
    change codec.eval (codec.encode (p.eval x.length) C, (unpack (pack x v)).2) = _
    rw [unpack_pack]
    exact codec.eval_encode _ _ _ hC (queryWidth x u hu v hv)
  refine ⟨guard p codec.valid codec.count R, witnessBound p,
    guard_cpt p codec.valid codec.count R codec.valid_cpt codec.count_cpt hR, ?_⟩
  intro y
  constructor
  · rintro ⟨x, s, C, hy, hC, hs, checks⟩
    subst y
    obtain ⟨D, hD, hsize, hlen, heval⟩ := codec.normalize (p.eval x.length) C hC
    let a := codec.encode (p.eval x.length) D
    let y := pack x (List.replicate s true)
    have hN : y.length = 2 * x.length + 1 + s := by simp [y, pack_length]
    have hnn : x.length ≤ y.length := by omega
    have hPN := PEqualNP.Library.Machines.eval_mono p hnn
    have hsizeN : C.size ≤ y.length := by omega
    have hbound : a.length ≤ (witnessBound p).eval y.length := by
      rw [eval_witnessBound]
      exact hlen.trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left 16 (by omega)) (by omega))
    refine ⟨a, hbound, fun u _ => ?_⟩
    have hvalid : codec.valid a = true := (codec.valid_iff a).mpr ⟨_, D, rfl, hD⟩
    have hcode : (y, encodeQueryList [a, u]) ∈ guard p codec.valid codec.count R := by
      simp only [guard, Set.mem_ofPred_eq, y, unpack_pack, code_blocks]
      refine ⟨trivial, by simp, hvalid, codec.arity_encode _ _, ?_, (hlocal x a u).mpr ?_⟩
      · simpa [a, codec.count_encode, hsize] using hs
      · intro hu
        rw [show (readAt (x, u)).map (fun v => e (pack x v, a)) = _ from replies x u hu D hD]
        have hmaps : (readAt (x, u)).map (D.eval ·) = (readAt (x, u)).map (C.eval ·) := by
          exact List.map_congr_left (fun v hv => heval v (queryWidth x u hu v hv))
        rw [hmaps]
        exact checks u hu
    exact hcode
  · rintro ⟨c, _, check⟩
    let x := (unpack y).1
    let b := (unpack y).2
    have emptyTest := check [] (Nat.zero_le _)
    obtain ⟨hpack, htrue, good, hwidth, hs, _⟩ :
        pack x b = y ∧ b.all id = true ∧ codec.valid c = true ∧
          (hd c).length = p.eval x.length ∧ (codec.count c).length ≤ b.length ∧
          (x, encodeQueryList [c, []]) ∈ R := by
      simpa only [guard, Set.mem_ofPred_eq, code_blocks, x, b] using emptyTest
    obtain ⟨n, C, hcode, hC⟩ := (codec.valid_iff c).mp good
    have hn : n = p.eval x.length := by rwa [hcode, codec.arity_encode] at hwidth
    have hsC : C.size ≤ b.length := by rwa [hcode, codec.count_encode] at hs
    have unary : b = List.replicate b.length true :=
      List.eq_replicate_of_mem (List.all_eq_true.mp htrue)
    have hy : y = pack x (List.replicate b.length true) := by rw [← unary]; exact hpack.symm
    have hnn : x.length ≤ y.length := by rw [← hpack, pack_length]; omega
    refine ⟨x, b.length, C, hy, hC, hsC, ?_⟩
    intro u hu
    have uFits : u.length ≤ (witnessBound p).eval y.length := hu ▸ eval_witnessBound_ge p hnn
    have hguard := check u uFits
    have hxu : (x, encodeQueryList [c, u]) ∈ R := by
      simp only [guard, Set.mem_ofPred_eq, code_blocks] at hguard
      exact hguard.2.2.2.2.2
    have hpass := (hlocal x c u).mp hxu hu
    rwa [hcode, hn, replies x u hu C hC] at hpass

end EXPTableauAddress.Budget
