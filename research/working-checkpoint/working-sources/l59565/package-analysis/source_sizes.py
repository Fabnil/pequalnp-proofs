from collections import defaultdict
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
DECL = re.compile(
    r"^(?:(?:noncomputable|private|protected|unsafe|local)\s+)*"
    r"(?:abbrev|def|lemma|theorem|opaque|structure|inductive|class|instance)"
    r"\s+([^\s:(\[{]+)",
)
BOUNDARY = re.compile(r"^(?:namespace |section |end |open |variable |set_option |@\[)")
WORD = re.compile(r"[\w₀-₉ₐ-ₓ-]+(?:'[\w₀-₉ₐ-ₓ-]*)*")


def records(lines):
    positions = []
    for i, line in enumerate(lines):
        found = DECL.match(line)
        if found or BOUNDARY.match(line):
            positions.append((i, found and found[1]))
    positions.append((len(lines), None))
    return [(i, j, key, ''.join(lines[i:j]))
            for (i, key), (j, _) in zip(positions, positions[1:])]


def analyze(lines, roots):
    rs = records(lines)
    ids = defaultdict(list)
    for i, (_, _, name, _) in enumerate(rs):
        if name:
            ids[name.split('.')[-1]].append(i)
    edges = [{src for w in WORD.findall(row[3]) for src in ids.get(w, ())} for row in rs]
    keep = {i for i, row in enumerate(rs) if row[2] is None}
    pending = list(keep | {i for name in roots for i in ids.get(name, ())})
    visited = set()
    while pending:
        top = pending.pop()
        if top not in visited:
            visited.add(top)
            pending.extend(edges[top] - visited)
    return rs, visited, edges, ids


def weight(records, ids):
    return sum(len(records[i][3].encode()) for i in ids)


def reach(edges, start):
    seen = set(start)
    more = list(seen)
    while more:
        current = more.pop()
        for i in edges[current] - seen:
            seen.add(i)
            more.append(i)
    return seen


def cofactor(which):
    source = ROOT / f'source/PEqualNP/Outside/L_meta_{which}.lean'
    lines = source.read_text().splitlines(keepends=True)
    return lines[lines.index('namespace Base\n'):lines.index('end Base\n')+1]


if __name__ == '__main__':
    corpora = [analyze(cofactor(k), ['baseLower']) for k in (30016, 32139)]
    one, two = [{r[2]: r[3] for r in rows if r[2]} for rows, _, _, _ in corpora]
    differing = {k for k in one.keys() | two.keys() if one.get(k) != two.get(k)}
    print('differing lexical declarations', len(differing))
    for which, (rs, kept, edges, ids) in zip((30016, 32139), corpora):
        dependencies = [{k for k in deps if rs[k][2]} for deps in edges]
        touched = reach([
            {src for src, ds in enumerate(dependencies) if dst in ds}
            for dst in range(len(rs))
        ], {i for name in differing for i in ids.get(name, ())})
        exact = {i for i in kept if rs[i][2] is not None and i not in touched}
        print(which, 'original', weight(rs,range(len(rs))), 'reachable estimate',weight(rs,kept),
              'independent/common source',weight(rs,exact),
              'unreachable size',weight(rs,set(range(len(rs)))-kept),
              'named declarations',sum(r[2] is not None for r in rs))

    roots = ['circuit_cut_agreement', 'exists_least', 'CleanL', 'Least', 'dep_read', 'next', 'save2',
             'no_alias', 'relabel_size', 'dep_nc', 'gate_cases', 'reads_len', 'vl_beyond', 'rc_input',
             'isC_reader', 'vl_gate', 'readEdge', 'inputWire', 'avoid']
    ps = (ROOT/'Donor10788Prefix.lean').read_text().splitlines(keepends=True)
    r,k,_,_ = analyze(ps, roots)
    print('L10788: rough retained export slice',weight(r,k),'vs original',weight(r,range(len(r))))
