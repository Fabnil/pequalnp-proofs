"""Compute the projected stock once and skip replay when its starting recipe is empty."""

import argparse
from pathlib import Path

from ref_checker import replace_once


def patch(source):
    helpers = Path(__file__).with_name('FusedProjection48488.inc').read_text()
    source = replace_once(source, '\ndef knownClosesF ', '\n' + helpers + '\ndef knownClosesF ')
    old = 'Bool.rec rest true (boundClosesF state b)'
    assert source.count(old) == 1
    source = source.replace(old, 'Bool.rec rest true (boundClosesProjectedF state b)')
    source = replace_once(source, 'Bool.rec (knownClosesF bs state) true (boundClosesF state b)',
                          'Bool.rec (knownClosesF bs state) true (boundClosesProjectedF state b)')
    return replace_once(source, 'rw [boundClosesF_eq h0.1 h0.2, ih',
                        'rw [boundClosesProjectedF_eq, boundClosesF_eq h0.1 h0.2, ih')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = patch(args.source.read_text())
    args.output.write_text(source)
    print(len(source.encode()), 'bytes')
