import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker
import PEqualNP.Library.LRAT.Promise
import PEqualNP.Library.LRAT.PromiseN

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.Link PEqualNP.Library.LRAT.Promise

example (unsat : ¬ FormulaSat (enc2 10 11 (gMask 4 6 276398) (repRows 4 6))) :
    ¬ PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin 4) (v : Fin 6) => (276398 : Nat).testBit (6 * u.val + v.val)) 11 :=
  rep_lower_mask 4 6 276398 11 unsat

#print axioms PEqualNP.Library.LRAT.checkW_sound
#print axioms PEqualNP.Library.LRAT.Promise.rep_lower_mask
