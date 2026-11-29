"""Render a Lean pair-incompatibility certificate for the residual stock cases."""
import json
from pathlib import Path


STAGE = Path(__file__).resolve().parent
NAMESPACE = 'PEqualNP.Outside.L_meta_19008.CoverEight'


def render_case(row):
    pure = '[' + ', '.join(map(str, row['pure'])) + ']'
    a, b, c, d = row['dirty']
    assert all(w['witness'] is not None for w in row['cases'])
    cuts = ', '.join(f"({w['extension']}, {w['witness']})" for w in row['cases'])
    return f'({pure}, ({a}, {b}), ({c}, {d}), [{cuts}])'


def render(rows):
    groups = []
    current = []
    cost = 0
    for row in rows:
        if current and cost + len(row['cases']) > 24:
            groups.append(current)
            current = []
            cost = 0
        current.append(row)
        cost += len(row['cases'])
    if current:
        groups.append(current)
    core = (STAGE / 'Cover8Core.lean').read_text()
    closing = f'end {NAMESPACE}\n'
    assert core.endswith(closing)
    source = core[:-len(closing)]
    for i, group in enumerate(groups):
        body = ',\n  '.join(render_case(row) for row in group)
        source += f'''private def block{i} : List StockCase := [
  {body}]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block{i}_ok : block{i}.all verifiesCase = true := by decide +kernel

'''
    pieces = ' ++ '.join(f'block{i}' for i in range(len(groups)))
    proofs = ', '.join(f'block{i}_ok' for i in range(len(groups)))
    source += f'''def residualCases : List StockCase := {pieces}

private theorem residualCases_ok : residualCases.all verifiesCase = true := by
  simp only [residualCases, List.all_append, {proofs}, Bool.and_self]

theorem residual_case_blocks {{c : StockCase}} (listed : c ∈ residualCases)
    {{extension : Nat}} (permitted : extension ∈ variants c) (terms : Finset Nat)
    (small : terms.card ≤ 8) (valid : ValidTerms (extendedStock c extension) terms)
    (covers : Cover terms) : False :=
  case_blocks c (List.all_eq_true.mp residualCases_ok c listed) permitted terms small valid covers

'''
    return source + closing, len(groups)


if __name__ == '__main__':
    rows = json.loads((STAGE / 'case-certificates.json').read_bytes())
    assert len(rows) == 418 and sum(len(row['cases']) for row in rows) == 650
    source, blocks = render(rows)
    (STAGE / 'CoverEight.lean').write_text(source)
    (STAGE / 'CoverEightAudit.lean').write_text(source +
        f'\n#print axioms {NAMESPACE}.residual_case_blocks\n')
    print('certificate bytes', len(source.encode()), 'kernel checks', blocks)
