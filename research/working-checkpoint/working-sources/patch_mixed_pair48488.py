"""Share the separation partition across transitions using the same operands."""

import argparse
from pathlib import Path
import re

from ref_checker import replace_once


ROOT = Path(__file__).resolve().parent
NAMESPACE = 'PEqualNP.Outside.L_meta_48488'
BEFORE = '''                        (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                          let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
                          let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
                          Bool.rec (ref tok ch) true (dagLocalF mask goal (bounds tok) ch)))'''
AFTER = '''                        (let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
                         dagChildByPartsF parts ws x y z fuel tok (Bool.rec true false keepA)
                           (Bool.rec true false keepB) hist bounds ref)'''


def patch(source):
    generic = (ROOT/'collision-checker-48488'/'CollisionCheckerGeneric48488.lean').read_text()
    start = generic.index('theorem dagPart_false_of_agreement')
    stop = generic.index('def wireDisagreements', start)
    helpers = generic[start:stop] + (ROOT/'MixedPairPartitions48488.inc').read_text()
    source = replace_once(source, '\ndef dagCheckChildrenF ', '\n' + helpers + '\ndef dagCheckChildrenF ')
    source = replace_once(source, '          let x := getDN ws a\n',
                          '          forceW (getDN ws a) (fun x =>\n')
    source = replace_once(source, '            let y := getDN ws b\n            treeBlockF 0 4 (fun op =>',
                          '            forceW (getDN ws b) (fun y =>\n'
                          '            forceMixed (mixedF (pairRest ws x y) goal (Nat.xor mask goal)) (fun parts =>\n'
                          '            treeBlockF 0 4 (fun op =>')
    source = replace_once(source, BEFORE, AFTER)
    source = replace_once(source, '                  true (Nat.beq z 0))))))',
                          '                  true (Nat.beq z 0)))))))))')
    source = replace_once(source, '  unfold dagCheckChildrenF dagCheckChildren; dsimp only\n',
                          '  unfold dagCheckChildrenF dagCheckChildren; dsimp only\n'
                          '  simp only [forceW_eq, forceMixed_eq, dagChildByParts_eq]\n')
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--generic', action='store_true')
    mode.add_argument('--sample', type=Path)
    args = parser.parse_args()
    source = patch(args.source.read_text())
    if args.generic:
        source = source.split('\ndef dagCheckNodeF ', 1)[0]
        source = replace_once(source, 'import PEqualNP.Defs\n',
                              'import Mathlib.Data.Nat.Bitwise\nimport Mathlib.Data.Fintype.Pi\n'
                              'import PEqualNP.Defs.MetaComplexityLgpMono\n') + f'\nend {NAMESPACE}\n'
    if args.sample:
        first = source.index('set_option maxHeartbeats 0 in\ntheorem row0 :')
        rows = re.findall(r'^theorem row\d+ :.*$', args.sample.read_text(), re.M)
        source = source[:first] + ''.join('set_option maxHeartbeats 0 in\n' + row + '\n' for row in rows)
        source += f'\nend {NAMESPACE}\n'
    args.output.write_text(source)
    print(len(source.encode()), 'bytes')


if __name__ == '__main__':
    main()
