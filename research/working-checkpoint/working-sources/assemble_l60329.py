import json
from pathlib import Path

local = Path('.pnp-local')
tmp = local / 'tmp'
target = json.loads((local / 'runs/L-meta-60329.json').read_bytes())['gap']
assert target['id'] == 'L-meta-60329'
assert target['module'] == 'PEqualNP.Outside.L_meta_60329'
helper = 'PEqualNP.Outside.L_meta_60329_aux'
modules = ('L60329Arithmetic', 'L60329Squares', 'L60329Margin', 'L60329Core')
pieces = []
for name in modules:
    text = (tmp / (name + '.lean')).read_text()
    begin = 'namespace ' + helper
    end = 'end ' + helper
    assert text.count(begin) == 1 and text.count(end) == 1
    pieces.append(text.split(begin, 1)[1].split(end, 1)[0].strip())
source = '\n'.join('import ' + name for name in target['imports'])
source += '\n\nnamespace ' + helper + '\n\n' + '\n\n'.join(pieces)
source += f'\n\nend {helper}\n\ntheorem {target["module"]} :\n'
source += target['statement'] + f''' := by
  intro n
  dsimp only
  intro b K w balance
  simp only [{helper}.decide_agrees, {helper}.filter_agrees, {helper}.image_agrees,
    {helper}.insert_agrees, {helper}.union_agrees] at balance ⊢
  simpa only [{helper}.robust, {helper}.circuitKeeps, {helper}.bank, {helper}.rawSignals,
    {helper}.requested, {helper}.bit_eta, {helper}.overlap, {helper}.lows] using
    {helper}.result w b K balance
'''
(tmp / 'L_meta_60329.lean').write_text(source)
(tmp / 'L_meta_60329.audit.lean').write_text(source + f'\n#print axioms {target["module"]}\n')
