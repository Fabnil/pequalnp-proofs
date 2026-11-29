"""Recompress the 48488 transition selector in favor of empty projection recipes."""

from functools import lru_cache
import json
from pathlib import Path
import runpy
import time


TMP = Path('.pnp-local/tmp')
SCRATCH = TMP / 'line-resolution-agent'
HINTS = TMP / 'desk-48488-all-hints.3ia6Pq'
DAG = Path('.pnp-local/runs/L-meta-48488.restricted-quotient13-sorted.json')
COMPRESS = runpy.run_path(str(HINTS / 'compress.py'))
PACK = runpy.run_path(str(TMP / 'pack_transition_hints.py'))
NUMERIC = runpy.run_path(str(TMP/'desk-48488-masked-sym.j0bc7N/verify.py'))
advance, canonical, stock, excludes = (NUMERIC[key] for key in ('advance','canonical','stock','excludes'))
greedy, aligned, encode, decode = (COMPRESS[key] for key in ('greedy','aligned','encode','decode'))
pack_tree, render_data = (PACK[key] for key in ('pack_tree','render_data'))


def bits(value):
    while value:
        low = value & -value
        yield low.bit_length()-1
        value ^= low


def live_rows(dag, eligible, cuts):
    banks = [set(stock(cut)) | {0} for cut,_ in cuts]
    mask = dag['mask']
    initial = stock(mask)
    states, rows = [], []

    @lru_cache(None)
    def free_labels(word):
        return sum(1 << i for i, ((cut,_),bank) in enumerate(zip(cuts,banks)) if canonical(word,cut) in bank)

    for entry, choices in zip(dag['nodes'], eligible):
        parent,token = entry['parent'],entry['token']
        state = advance(*states[parent-1],token,mask) if parent else (
            tuple(w for i,w in enumerate(initial) if token >> i & 1),dag['fuel'],())
        states.append(state)
        data = []
        for move,ok in choices:
            words,_,_ = advance(*state,move,mask)
            empty = ok
            for w in words:
                empty &= free_labels(w)
                if not empty:
                    break
            data.append((move,ok,empty))
        rows.append(data)
    return states,rows


def cheapest_full(rows):
    strict = [(move,empty or ok) for move,ok,empty in rows]
    orders = [tuple(range(11,-1,-1)),(7,6,5,4,11,10,9,8,3,2,1,0)]
    choices = [greedy(strict,2), *(aligned(strict,order) for order in orders)]
    return min(choices,key=lambda item:item[1])[0]


def best_leaf(rows):
    common = (1 << 57)-1
    for _,ok,_ in rows:
        common &= ok
        if not common:
            return None
    if not rows:
        return (0,63)

    strength = dict.fromkeys(bits(common),0)
    for _,_,empty in rows:
        for cut in bits(empty & common):
            strength[cut] += 1
    cut = max(strength,key=strength.get)
    return strength[cut],cut


def frontier(options):
    result = []
    best = -1
    for leaves,(reward,tree) in sorted(options.items()):
        if reward > best:
            result.append((leaves,reward,tree))
            best = reward
    return result


def optimise_shape(tree, rows):
    options = {}
    if label := best_leaf(rows):
        options[1] = label
    if isinstance(tree,int) or not rows:
        assert options
        return frontier(options)

    bit,left,right = tree
    groups = [],[]
    for row in rows:
        groups[(row[0] >> bit) & 1].append(row)
    if not groups[0]:
        return optimise_shape(right,groups[1])
    if not groups[1]:
        return optimise_shape(left,groups[0])
    a = optimise_shape(left,groups[0])
    b = optimise_shape(right,groups[1])
    for n1,v1,t1 in a:
        if n1 >= 64:
            continue
        for n2,v2,t2 in b:
            size,score = n1+n2,v1+v2
            if score > options.get(size,(-1,None))[0]:
                options[size] = score,(bit,t1,t2)
    return frontier(options)


def merge_shapes(shapes):
    opts = {}
    for shape in shapes:
        for leaves,reward,tree in shape:
            if reward > opts.get(leaves,(-1,None))[0]:
                opts[leaves] = reward,tree
    return [(leaves,score,tree,*pack_tree(tree)[:2]) for leaves,score,tree in frontier(opts)]


def packed_length(trees):
    """Exact UTF-8 length of pack_transition_hints.render_data for this declaration."""
    header = 'def cert_hint_pages : List (Nat × Nat × Nat) := [\n  '
    pages = []
    for start in range(0,len(trees),32):
        offsets = [0]
        body = 0
        for _,_,_,word,bit_length in trees[start:start+32]:
            body |= word << offsets[-1]
            offsets.append(offsets[-1]+bit_length)
        width = max(1,offsets[-1].bit_length())
        fields = sum(i << (width*j) for j,i in enumerate(offsets))
        pages.append(f'({hex(fields)}, {width}, {hex(body)})')
    return len((header+',\n  '.join(pages)+']\n').encode())


def budget_choice(options,cap):
    def choose(penalty):
        return [max(row,key=lambda r:(r[1]-penalty*r[0],-r[0])) for row in options]

    all_empty = choose(0)
    if packed_length(all_empty) <= cap:
        return all_empty
    lo,hi = 0.0,512.0
    result = choose(hi)
    assert packed_length(result)<=cap
    for _ in range(26):
        mid = (lo+hi)/2
        candidate = choose(mid)
        if packed_length(candidate)<=cap:
            hi = mid
            result = candidate
        else:
            lo = mid
    return result


def check_programs(programs,dag,states,eligible,cut_records):
    """Numerically replay only the chosen closure of each token after encoding."""
    banks = [set(stock(b['mask'])) | {0} for b in cut_records]
    count,empty,depth = 0,0,0
    for parent,row,codes in zip(states,eligible,programs):
        for move,ok in row:
            selected,steps = decode(codes,move)
            assert ok >> selected & 1
            words,fuel,history = advance(*parent,move,dag['mask'])
            bound = cut_records[selected]
            assert excludes(words,fuel,history,bound)
            empty += all(canonical(w,bound['mask']) in banks[selected] for w in words)
            count += 1
            depth += steps
    assert count==185483
    return dict(closures=count, empty=empty, empty_fraction=round(empty/count,7), mean_hint_depth=round(depth/count,4))


def write_variant(name,choices,dag,states,eligible,cut_records,original_bytes):
    programs = [encode(row[2]) for row in choices]
    jsonpath = SCRATCH/f'48488-empty-hints-{name}.json'
    jsonpath.write_text(json.dumps(programs,separators=(',',':'))+'\n')
    check = check_programs(programs,dag,states,eligible,cut_records)
    assert check['empty'] == sum(row[1] for row in choices)
    source = render_data(jsonpath,'cert_hint_pages',len(programs))
    size = len(source.encode())
    assert size==packed_length(choices)
    (SCRATCH/f'48488-empty-hints-{name}.inc').write_text(source)
    result = dict(check,decl_bytes=size,delta_bytes=size-original_bytes,
                  leaves=sum(row[0] for row in choices),bytecode_bytes=sum(map(len,programs)))
    print(name,result,flush=True)
    return result


def main():
    start = time.monotonic()
    dag = json.loads(DAG.read_text())
    raw = json.loads((HINTS/'eligible.json').read_text())
    old = json.loads((HINTS/'trees-wide.json').read_text())
    eligible,cuts = raw['eligible'],raw['bounds']
    assert [[b['mask'],b['cost']] for b in dag['bounds']]==cuts
    cut_records = [{'mask':cut,'cost':cost} for cut,cost in cuts]
    states,rows = live_rows(dag,eligible,cuts)
    original_bytes = len(render_data(HINTS/'programs-wide.json','cert_hint_pages',len(rows)).encode())
    assert original_bytes == 119700
    max_empty = sum(bool(e) for row in rows for _,_,e in row)
    assert max_empty == 164560

    options = []
    for row,tree in zip(rows,old):
        empty_tree = cheapest_full(row)
        options.append(merge_shapes((optimise_shape(tree,row),optimise_shape(empty_tree,row))))
    unrestricted = [r[-1] for r in options]
    print('unrestricted',packed_length(unrestricted),sum(r[1] for r in unrestricted),
          round(time.monotonic()-start,3),flush=True)
    stats = dict(original_bytes=original_bytes, max_eligible_empty=max_empty,
                 unrestricted_empty=sum(r[1] for r in unrestricted), unrestricted_bytes=packed_length(unrestricted))
    for tag,extra in [('same',0),('plus20k',20000)]:
        choices = budget_choice(options,original_bytes+extra)
        stats[tag] = write_variant(tag,choices,dag,states,eligible,cut_records,original_bytes)
    stats['total_seconds'] = round(time.monotonic()-start,3)
    (SCRATCH/'48488-empty-hints-metrics.json').write_text(json.dumps(stats,indent=2)+'\n')
    print('elapsed',stats['total_seconds'],flush=True)


if __name__ == '__main__':
    main()
