import Mathlib
import PEqualNP.Library.L055
import PEqualNP.Library.SearchHelpers.TableauStepWLoop

namespace EXPTableauAddress

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.CircuitLowerBounds (encodeList)

local notation "StringPT" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

abbrev encodeWord : List Bool → List Bool := encodeList (fun b : Bool => [b])
abbrev encodeQueryList : List (List Bool) → List Bool := encodeList encodeWord

def pack (x u : List Bool) : List Bool := encodeWord x ++ u

/-- The exact card packet. A trailing incomplete marker is ignored on malformed inputs. -/
def unpack : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: tail => ([], tail)
  | [true] => ([], [])
  | true :: bit :: tail => let result := unpack tail; (bit :: result.1, result.2)

theorem unpack_pack (x u : List Bool) : unpack (pack x u) = (x, u) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change unpack (true :: b :: pack x u) = (b :: x, u)
    rw [unpack, ih]

private inductive DecodePhase | marker | payload | tail deriving DecidableEq

private instance : Fintype DecodePhase :=
  Fintype.ofList [.marker, .payload, .tail] (fun q => by cases q <;> simp)

private def readBit : DecodePhase → Bool → DecodePhase × Option (Bool ⊕ Bool)
  | .marker, true => (.payload, none)
  | .marker, false => (.tail, none)
  | .payload, b => (.marker, some (.inl b))
  | .tail, b => (.tail, some (.inr b))

private theorem decode_tail (w : List Bool) :
    fstRun readBit (fun _ => none) .tail w = w.map Sum.inr := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [fstRun, readBit, ih]

private theorem decode_run (w : List Bool) :
    fstRun readBit (fun _ => none) .marker w = encodePair (unpack w) := by
  match w with
  | [] => rfl
  | false :: tail => simp [fstRun, readBit, unpack, encodePair, decode_tail]
  | [true] => rfl
  | true :: b :: tail => simp [fstRun, readBit, unpack, encodePair, decode_run tail]

theorem unpack_cpt : ComputableInPolyTime (fun x : List Bool => x) encodePair unpack :=
  fst_polyTime _ _ _ readBit (fun _ => none) .marker (fun w => (decode_run w).symm)

theorem unpackLeft_cpt : StringPT (fun w => (unpack w).1) := cpt_comp unpack_cpt cpt_fst
theorem unpackRight_cpt : StringPT (fun w => (unpack w).2) := cpt_comp unpack_cpt cpt_snd

private def emitPair (firstPart : Bool) : Bool ⊕ Bool → Bool × Option Bool × Option Bool
  | .inl b => (firstPart, some true, some b)
  | .inr b => (false, if firstPart then some false else none, some b)

private def emitEnd : Bool → Option Bool
  | true => some false
  | false => none

private theorem emit_suffix (u : List Bool) :
    fstRun2 emitPair emitEnd false (u.map Sum.inr) = u := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [fstRun2, emitPair, ih]

private theorem emit_run (x u : List Bool) :
    fstRun2 emitPair emitEnd true (encodePair (x, u)) = pack x u := by
  induction x with
  | nil => cases u with
    | nil => rfl
    | cons b u => simp [fstRun2, emitPair, encodePair, pack, encodeList, emit_suffix]
  | cons b x ih =>
    change fstRun2 emitPair emitEnd true (Sum.inl b :: encodePair (x, u)) =
      true :: b :: pack x u
    simp [fstRun2, emitPair, ih]

theorem pack_cpt : ComputableInPolyTime encodePair (fun x : List Bool => x)
    (fun p : List Bool × List Bool => pack p.1 p.2) :=
  fst2_polyTime _ _ _ emitPair emitEnd true (fun p => (emit_run p.1 p.2).symm)

theorem encodeWord_cpt : StringPT encodeWord := by
  have h := cpt_comp (cpt_pair cpt_id (cpt_const [])) pack_cpt
  simpa [pack] using h

private theorem encodedBanks_cpt {banks : List (List Bool → List Bool)}
    (h : ∀ q ∈ banks, StringPT q) : StringPT (fun z => encodeQueryList (banks.map (fun q => q z))) := by
  induction banks with
  | nil => exact cpt_const [false]
  | cons f banks ih =>
    have head := cpt_comp (h f (by simp)) encodeWord_cpt
    have tail := ih (fun q hq => h q (by simp [hq]))
    have bytes := cpt_app2 (cpt_app2 (cpt_const [true]) head) tail
    simpa [encodeList] using bytes

/-- A fixed list of polynomial-time address functions on raw card packets emits a list of
addresses in the exact nested output encoding of the card. -/
theorem readAt_of_banks_cpt (banks : List (List Bool → List Bool)) (h : ∀ q ∈ banks, StringPT q) :
    ComputableInPolyTime encodePair encodeQueryList
      (fun p : List Bool × List Bool => banks.map (fun q => q (pack p.1 p.2))) := by
  obtain ⟨machine⟩ := encodedBanks_cpt h
  have typed : ComputableInPolyTime (fun x : List Bool => x) encodeQueryList
      (fun z : List Bool => banks.map (fun q => q z)) :=
    ⟨⟨machine.toTM2ComputableAux, machine.time, machine.outputsFun⟩⟩
  exact cpt_comp pack_cpt typed

theorem take_cpt {width bytes : List Bool → List Bool}
    (hwidth : StringPT width) (hbytes : StringPT bytes) :
    StringPT (fun z => (bytes z).take (width z).length) := by
  simpa only [SearchHelpers.Tab.StepW.tk_eq] using SearchHelpers.Tab.StepW.cpt_tk hwidth hbytes

theorem drop_cpt {width bytes : List Bool → List Bool}
    (hwidth : StringPT width) (hbytes : StringPT bytes) :
    StringPT (fun z => (bytes z).drop (width z).length) := by
  have ht := cpt_mulU2 hwidth (cpt_const [true])
  have hb := cpt_app2 (cpt_const [false]) hbytes
  have h := cpt_comp (cpt_app2 ht hb) cpt_unpairB2
  simpa [unpairB, mulU, un, Function.comp_def] using h

def width (k : ℕ) (x : List Bool) : ℕ := x.length ^ k + k + 2

theorem width_cpt (k : ℕ) : StringPT (fun z => un (width k (unpack z).1)) := by
  let p : Polynomial ℕ := Polynomial.X ^ k + Polynomial.C k + Polynomial.C 2
  have h := cpt_comp unpackLeft_cpt (L055 p)
  simpa [p, width, un] using h

theorem time_field_cpt (k : ℕ) :
    StringPT (fun z => (unpack z).2.take (width k (unpack z).1)) := by
  simpa using take_cpt (width_cpt k) unpackRight_cpt

theorem cell_field_cpt (k : ℕ) :
    StringPT (fun z => ((unpack z).2.drop (width k (unpack z).1)).take (width k (unpack z).1)) := by
  simpa using take_cpt (width_cpt k) (drop_cpt (width_cpt k) unpackRight_cpt)

theorem role_field_cpt (k : ℕ) :
    StringPT (fun z => ((unpack z).2.drop (width k (unpack z).1)).drop (width k (unpack z).1)) := by
  simpa using drop_cpt (width_cpt k) (drop_cpt (width_cpt k) unpackRight_cpt)

end EXPTableauAddress
