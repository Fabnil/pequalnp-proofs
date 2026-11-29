"""Build an execution-only view of a generated Lean circuit certificate."""

import argparse
from pathlib import Path
import re


RUNTIME_NAMES = {
    'rawP', 'xw', 'rawL', 'six', 'rawG', 'FPM', 'FULL', 'TG', 'kz', 'lz', 'fz', 'mz', 'tz',
    'pL', 'bit01', 'mkW', 'addS', 'avl', 'frc', 'anySub', 'sumc', 'MM', 'hb', 'pairsC',
    'topC', 'hasP', 'startv', 'mFull', 'PZ', 'pOk', 'pwr', 'chk', 'FF', 'okT', 'okE',
    'rt3', 'rt2', 'rt1', 'pr', 'rt',
}


def atom(text, start):
    while text[start].isspace():
        start += 1
    end = start + 1
    closing = {'(': ')', '[': ']', '⟨': '⟩'}
    if text[start] in closing:
        stack = [closing[text[start]]]
        while stack:
            char = text[end]
            if char == stack[-1]:
                stack.pop()
            elif char in closing:
                stack.append(closing[char])
            end += 1
    else:
        match = re.match(r"[\w'.]+", text[start:])
        if match is None:
            raise ValueError(f'Unexpected term argument {text[start:start+50]}')
        end = start + len(match[0])
    return text[start:end], end


def lazy_booleans(text):
    """Turn explicit recursors into if expressions for the executable code generator."""
    start = text.find('Bool.rec (motive :=')
    if start < 0:
        return text
    motive, end = atom(text, start + len('Bool.rec'))
    assert '(motive :=' in motive
    before, end = atom(text, end)
    after, end = atom(text, end)
    condition, end = atom(text, end)
    return (text[:start] + '(bif ' + lazy_booleans(condition) + ' then ' + lazy_booleans(after)
            + ' else ' + lazy_booleans(before) + ')' + lazy_booleans(text[end:]))


def runtime(source):
    blocks = re.split(r'(?=^[^\s\n])', source, flags=re.M)
    core = source[source.index('structure W where'):source.index('end core')]
    core = core.replace('noncomputable section core\n', '')
    core = re.sub(r'^def st .*$', 'def st (n : Nat) (f : Nat → Bool) : Bool := f n', core, count=1, flags=re.M)
    core = re.sub(r'^def pair .*\n  X\.rec [^\n]+', '''def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  h a.w c.w (a.u &&& c.q) (c.u &&& a.q) (a.s ||| c.s) (a.w.a &&& c.w.a) (a.w.b ||| c.w.b) ||
  h a.w c.w ((a.u &&& c.s) ^^^ a.u) ((c.u &&& a.s) ^^^ c.u) (a.s &&& c.s) (a.w.a ||| c.w.a) (a.w.b &&& c.w.b)''',
                  core, count=1, flags=re.M)
    numbers = ''.join(block for block in blocks if re.match(r'def bigNat_\d+', block))
    definitions = ''.join(block.replace('noncomputable def ', 'def ', 1) for block in blocks
                          if (m := re.match(r'(?:noncomputable )?def (\w+)', block)) and m[1] in RUNTIME_NAMES)
    return 'import PEqualNP.Defs\nnamespace RuntimeProbe\n' + numbers + lazy_booleans(core + definitions)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = args.source.read_text()
    root = int(re.search(r'theorem root1 : chk \[\] rt 0 (\d+)', source)[1])
    args.output.write_text(runtime(source) + f'''\nend RuntimeProbe

open RuntimeProbe in
def main : IO Unit := do
  let stdout ← IO.getStdout
  let report := fun (line : String) => do
    stdout.putStrLn line
    stdout.flush
  for (table, minors) in [(rt3, []), (rt2, rt3), (rt1, rt2 ++ rt3)] do
    report s!"Projection failures: {{(table.filter (fun e => !(okE [] (pr minors e.1) e))).toArray}}"
  report s!"Root 1: {{chk [] rt 0 {root} 1 FF 1}}"
  report s!"Root 0: {{chk [] rt 0 {root} 0 FF 1}}"
''')
