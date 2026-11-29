import Lean
import PEqualNP.Outside.L_meta_30016
import PEqualNP.Outside.L_meta_32139
import Donor10788Prefix

open Lean Elab Command

partial def closure (env : Environment) (want : Name → Bool) (work : List Name)
    (seen : NameSet := {}) : NameSet :=
  match work with
  | [] => seen
  | n :: ns =>
    if seen.contains n || !want n then closure env want ns seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => closure env want ns seen
      | some c => closure env want (c.getUsedConstantsAsSet.toList ++ ns) seen

run_cmd do
  let env ← getEnv
  for (tag, roots) in [
    ("L_meta_30016", [`PEqualNP.Outside.L_meta_30016.Base.baseLower]),
    ("L_meta_32139", [`PEqualNP.Outside.L_meta_32139.Base.baseLower]),
    ("L_meta_10788", [
      `PEqualNP.Outside.L_meta_10788.L11022RestrictSupport.CircuitHelpers.Readers.Least,
      `PEqualNP.Outside.L_meta_10788.L11022RestrictSupport.CircuitHelpers.Readers.exists_least,
      `PEqualNP.Outside.L_meta_10788.L11022RestrictSupport.CircuitHelpers.Readers.Least.dep_read,
      `PEqualNP.Outside.L_meta_10788.L11022RestrictSupport.CircuitHelpers.Readers.Least.next,
      `PEqualNP.Outside.L_meta_10788.L11022RestrictSupport.CircuitHelpers.Readers.Least.save2,
      `PEqualNP.Outside.L_meta_10788.L11022RestrictSupport.CircuitHelpers.Readers.Least.no_alias,
      `PEqualNP.Outside.L_meta_10788.L11022RestrictSupport.PetersenCutTrace.circuit_cut_agreement,
      `PEqualNP.Outside.L_meta_10788.L11022RestrictSupport.CircuitHelpers.PermInputs.relabel_size])
  ] do
    let want (n : Name) := (n.toString.splitOn ".").contains tag
    let dependencies := (closure env want roots).toList
    liftIO <| IO.println ("MODULE " ++ tag ++ " " ++ toString dependencies.length)
    for n in dependencies do
      liftIO <| IO.println ("DECL " ++ toString n)
