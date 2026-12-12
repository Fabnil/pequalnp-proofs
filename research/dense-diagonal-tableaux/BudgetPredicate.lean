import Mathlib
import AddressCodec
import PEqualNP.Library.Machines.LenLE
import PEqualNP.MetaComplexity.Helpers.Machines.StrEq

namespace EXPTableauAddress.Budget

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal

local notation "StringPT" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
local notation "BooleanPT" => ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool

private theorem singleton_cpt {f : List Bool → Bool} (hf : BooleanPT f) :
    StringPT (fun s => [f s]) := by
  obtain ⟨c⟩ := hf
  exact ⟨⟨c.toTM2ComputableAux, c.time, c.outputsFun⟩⟩

private theorem all_cpt : BooleanPT (fun u => u.all id) := by
  let δ (q b : Bool) : Bool × Option Bool := (q && b, none)
  have h (q : Bool) (u : List Bool) : fstRun δ some q u = [q && u.all id] := by
    induction u generalizing q with
    | nil => cases q <;> rfl
    | cons b u ih => simp [fstRun, δ, ih, Bool.and_assoc]
  exact fst_polyTime _ _ _ δ some true (fun u => by simpa [Computability.encodeBool] using (h true u).symm)

private theorem and_cpt {f g : List Bool → Bool} (hf : BooleanPT f) (hg : BooleanPT g) :
    BooleanPT (fun z => f z && g z) := by
  simpa using cpt_comp (cpt_app2 (singleton_cpt hf) (singleton_cpt hg)) all_cpt

private theorem eq_cpt {f g : List Bool → List Bool} (hf : StringPT f) (hg : StringPT g) :
    BooleanPT (fun z => decide (f z = g z)) :=
  cpt_comp (cpt_pair hf hg)
    (PEqualNP.MetaComplexity.Helpers.Machines.strEq_polyTime (A := Bool))

def code (w : List Bool) : List Bool := (unpack w.tail).1

theorem code_blocks (c u : List Bool) : code (encodeQueryList [c, u]) = c := by
  have eq_tail : (encodeQueryList [c, u]).tail = pack c (true :: encodeWord u ++ [false]) := by
    simp [encodeQueryList, PEqualNP.CircuitLowerBounds.encodeList, pack, List.append_assoc]
  rw [code, eq_tail, unpack_pack]

/-- Wrap a local test on `(x,w)` with validation of the budget input and the circuit code.
The gate-count tape is unary and its exact contents are only used through their length. -/
def guard (p : Polynomial ℕ) (valid : List Bool → Bool) (count : List Bool → List Bool)
    (R : Set (List Bool × List Bool)) : Set (List Bool × List Bool) :=
  {y | let decoded := unpack y.1; let c := code y.2;
    pack decoded.1 decoded.2 = y.1 ∧ decoded.2.all id = true ∧ valid c = true ∧
      (hd c).length = p.eval decoded.1.length ∧ (count c).length ≤ decoded.2.length ∧
      (decoded.1, y.2) ∈ R}

theorem guard_cpt (p : Polynomial ℕ) (valid : List Bool → Bool) (count : List Bool → List Bool)
    (R : Set (List Bool × List Bool)) (hvalid : BooleanPT valid) (hcount : StringPT count)
    (hR : DecidableInPolyTime encodePair R) : DecidableInPolyTime encodePair (guard p valid count R) := by
  obtain ⟨r, hr, cr⟩ := hR
  let y := fun z : List Bool => (unpack z).1
  let w := fun z : List Bool => (unpack z).2
  let x := fun z => (unpack (y z)).1
  let b := fun z => (unpack (y z)).2
  let c := fun z => code (w z)
  have cy : StringPT y := unpackLeft_cpt
  have cw : StringPT w := unpackRight_cpt
  have cx : StringPT x :=
    cpt_comp (f := y) (g := fun z : List Bool => (unpack z).1) cy unpackLeft_cpt
  have cb : StringPT b :=
    cpt_comp (f := y) (g := fun z : List Bool => (unpack z).2) cy unpackRight_cpt
  have cc : StringPT c :=
    cpt_comp (f := fun z => (w z).tail) (g := fun z : List Bool => (unpack z).1)
      (cpt_comp cw cpt_tail) unpackLeft_cpt
  have encoding := eq_cpt (cpt_comp (cpt_pair cx cb) pack_cpt) cy
  have unary := cpt_comp cb all_cpt
  have validCode := cpt_comp cc hvalid
  have arity := eq_cpt (cpt_comp cc cpt_hd) (cpt_comp cx (L055 p))
  have lengthCheck : ComputableInPolyTime encodePair Computability.encodeBool
      (fun pair : List Bool × List Bool => decide (pair.2.length ≤ pair.1.length)) :=
    LenCmp.lenLE_polyTime
  have budget := cpt_comp (cpt_pair cb (cpt_comp cc hcount)) lengthCheck
  have inner := cpt_comp (cpt_pair cx cw) cr
  have combined := and_cpt encoding (and_cpt unary (and_cpt validCode (and_cpt arity (and_cpt budget inner))))
  refine ⟨fun pair : List Bool × List Bool =>
    (decide (pack (unpack (y (pack pair.1 pair.2))).1 (b (pack pair.1 pair.2)) = y (pack pair.1 pair.2)) &&
      (b (pack pair.1 pair.2)).all id && valid (c (pack pair.1 pair.2)) &&
      decide (hd (c (pack pair.1 pair.2)) =
        List.replicate (p.eval (x (pack pair.1 pair.2)).length) true) &&
      decide ((count (c (pack pair.1 pair.2))).length ≤ (b (pack pair.1 pair.2)).length) &&
      r (x (pack pair.1 pair.2), w (pack pair.1 pair.2))), ?_, ?_⟩
  · intro pair
    have hd_unary (u : List Bool) : hd u = List.replicate (hd u).length true := by
      induction u with
      | nil => rfl
      | cons bit u ih =>
        cases bit with
        | false => rfl
        | true =>
          change true :: hd u = List.replicate ((true :: hd u).length) true
          simpa only [List.length_cons, List.replicate_succ] using congrArg (true :: ·) ih
    have arity_eq (u : List Bool) (n : ℕ) : hd u = List.replicate n true ↔ (hd u).length = n := by
      constructor
      · intro h'; rw [h', List.length_replicate]
      · intro h'; simpa only [h'] using hd_unary u
    simp [guard, y, w, x, b, c, unpack_pack, arity_eq, hr, and_assoc]
  · simpa [Bool.and_assoc] using cpt_comp pack_cpt combined

end EXPTableauAddress.Budget
