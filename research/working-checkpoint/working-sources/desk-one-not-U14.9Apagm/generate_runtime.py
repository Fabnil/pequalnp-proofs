from pathlib import Path
import json
import shutil
import sys

import short_six_input_targets as shared
from adapt_one_not_checker import hash_groups, replace_line
from make_six_input_one_not import projections, samples

root=Path(".pnp-local")
here=Path(sys.argv[1])
unit=sys.argv[2]
row=next(r for r in json.loads((root/"runs/six-input-binary.resume-new.json").read_text())
         if r["id"]==unit)
old_cache=shared.COSTS
shared.COSTS=here/"projection-costs.json"
if old_cache.is_file() and not shared.COSTS.is_file():
    shutil.copyfile(old_cache,shared.COSTS)
terms=tuple(row["terms"])
width,segments,words=samples(terms)
tables=projections(unit,row["table"],terms)
print("target",unit,"sample word width",width,"projections",tables,flush=True)

text=(root/"tmp/L-meta-46868.one-not-run.lean").read_text()
text=text.split("\nopen RuntimeProbe in\ndef main",1)[0]
text=text.replace("import PEqualNP.Defs","import Init").replace("ℕ","Nat")
for i,w in enumerate(words):
    text=replace_line(text,f"bigNat_{i}","Nat",hex(w))
text=replace_line(text,"NN","Nat",width)
for k,vals in tables.items():
    text=replace_line(text,f"rt{k}","List (Nat × Nat)",vals)
groups=hash_groups(width,words,0,1)
group_str=str(groups)
text+=f"""

open RuntimeProbe in
def main (args : List String) : IO UInt32 := do
  let stdout ← IO.getStdout
  let report := fun (line : String) => do
    stdout.putStrLn line
    stdout.flush
  let budget := 13
  let groups : List (Nat × Nat) := {group_str}
  match args with
  | ["projection"] =>
    let mut ok := true
    for (table, minors) in [(rt3, []), (rt2, rt3), (rt1, rt2 ++ rt3)] do
      let failures := table.filter (fun e => !(okE [] (pr minors e.1) e))
      report s!"Projection failures: {{failures.toArray}}"
      if !failures.isEmpty then ok := false
    return (if ok then 0 else 2)
  | ["root", p] =>
    if p != "0" && p != "1" then return 3
    let t := p.toNat?.getD 0
    let result := chk [] rt 0 budget t FF 1
    report s!"Root {{t}} at budget {{budget}}: {{result}}"
    return 0
  | ["hash", p, group] =>
    if p != "0" && p != "1" then return 3
    if let some g := group.toNat? then
      if let some choice := groups[g]? then
        let t := p.toNat?.getD 0
        let result := chk [] rt 0 budget t choice.1 choice.2
        report s!"Root {{t}}, hash group {{g}}: {{result}}"
        return 0
    return 3
  | _ =>
    report s!"Hash groups: {{groups.length}}"
    return 3
"""
(here/f"{unit.upper()}Runtime.lean").write_text(text)
(here/f"{unit.upper()}-params.json").write_text(json.dumps({"table":row["table"],"budget":13,
                                                           "width":width,"groups":len(groups),
                                                           "projections":tables}))
