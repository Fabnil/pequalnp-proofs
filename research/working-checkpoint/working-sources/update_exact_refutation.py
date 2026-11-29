import json
from pathlib import Path
import re
import sys

from submit_exact_refutation import FORK, LOCAL, UPSTREAM, gh, proof_blob, verify_pr_file


def main(unit, src):
    if not re.fullmatch(r'L-meta-[0-9]{1,9}', unit):
        raise SystemExit('Expected an L-meta unit')
    manifest = LOCAL / 'runs' / f'{unit}.submitted.json'
    expected = json.loads(manifest.read_bytes())
    number = expected['pr']
    previous = expected['head']
    file = expected['file']
    content = src.read_bytes()
    blob = proof_blob(content)
    branch = 'desk/' + unit.lower()
    prefix = f'repos/{FORK}/git/'
    pr = gh(f'repos/{UPSTREAM}/pulls/{number}')
    if pr['head']['repo']['full_name'] != FORK or pr['head']['ref'] != branch or pr['state'] != 'open':
        raise SystemExit('Expected existing open PR on the matching fork branch')
    live = pr['head']['sha']
    if live == previous:
        verify_pr_file(number, file, expected['blob'])
        if gh(prefix + f'ref/heads/{branch}')['object']['sha'] != previous:
            raise SystemExit('Fork branch moved separately from PR')
        if expected['blob'] == blob:
            raise SystemExit('The same proof is already submitted')
        previous_tree = gh(prefix + f'commits/{previous}')['tree']['sha']
        created_blob = gh(prefix + 'blobs', payload={'encoding': 'utf-8', 'content': content.decode()})['sha']
        if blob != created_blob:
            raise SystemExit('Fork blob mismatch')
        tree = gh(prefix + 'trees', payload={'base_tree': previous_tree, 'tree': [
            {'path': file, 'mode': '100644', 'type': 'blob', 'sha': blob},
        ]})['sha']
        live = gh(prefix + 'commits', payload={
            'message': 'Use standard record types for circuit operations and bounds',
            'tree': tree, 'parents': [previous],
        })['sha']
        gh(prefix + f'refs/heads/{branch}', payload={'sha': live, 'force': False}, method='PATCH')
    verify_pr_file(number, file, blob)
    current = gh(f'repos/{UPSTREAM}/pulls/{number}')
    if current['head']['sha'] != live:
        raise SystemExit('PR head differs from the verified fork commit')
    updated = dict(expected, head=live, blob=blob, bytes=len(content), previous_head=previous)
    tmp = manifest.with_suffix('.tmp')
    tmp.write_text(json.dumps(updated) + '\n')
    tmp.replace(manifest)
    print(json.dumps(updated))


if __name__ == '__main__':
    main(sys.argv[1], Path(sys.argv[2]))
