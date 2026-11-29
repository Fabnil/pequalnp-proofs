import json

from submit_exact_refutation import FORK, LOCAL, gh, proof_blob


RECEIPT = LOCAL / 'runs/l19008-disjoint-dirty.published.json'
BRANCH = 'research/g11-disjoint-dirty'
PATH = 'research/g11-disjoint-dirty/projected_stars.cpp'
STAGE = LOCAL / 'tmp/l19008'
HEAD = f'refs/heads/{BRANCH}'
READ = '''query {
  repository(owner:"open-goat",name:"pequalnp-proofs") {
    discussion(number:21642) {
      comments(last:100) { nodes { id url body author { login } } }
    }
  }
}'''
EDIT = '''mutation($id:ID!,$body:String!) {
  updateDiscussionComment(input:{commentId:$id,body:$body}) { comment { url body } }
}'''


def read_comment(url):
    comments = gh('graphql', payload={'query': READ})['data']['repository']['discussion']['comments']['nodes']
    rows = [c for c in comments if c['url'] == url and c['author'] and c['author']['login'] == 'Fabnil']
    if len(rows) != 1:
        raise SystemExit('The original research comment could not be identified')
    return rows[0]


def main():
    report = (STAGE / 'projected_stars-exact-cover.log').read_text().splitlines()
    if len(report) != 5 or not all(row.endswith('possible 0') for row in report):
        raise SystemExit('The expected numerical run did not finish')
    if not report[3].endswith('tested pairs 8 possible 0') or not report[4].endswith('tested pairs 410 possible 0'):
        raise SystemExit('The reported final case counts differ')
    receipt = json.loads(RECEIPT.read_bytes())
    comment = read_comment(receipt['discussion'])
    source = (STAGE / 'projected_stars.cpp').read_bytes()
    git = f'repos/{FORK}/git/'
    current = gh(git + f'ref/heads/{BRANCH}')['object']['sha']
    if current == receipt['commit']:
        blob = gh(git + 'blobs', payload={'encoding': 'utf-8', 'content': source.decode()})['sha']
        if blob != proof_blob(source):
            raise SystemExit('GitHub stored different enumeration source')
        base_tree = gh(git + f'commits/{current}')['tree']['sha']
        tree = gh(git + 'trees', payload={'base_tree': base_tree, 'tree': [
            {'path': PATH, 'mode': '100644', 'type': 'blob', 'sha': blob},
        ]})['sha']
        revision = gh(git + 'commits', payload={'message': 'Check eight top terms for disjoint masks',
                                              'tree': tree, 'parents': [current]})['sha']
        gh(git + f'refs/heads/{BRANCH}', method='PATCH', payload={'sha': revision, 'force': False})
    else:
        revision = current
    remote = gh(f'repos/{FORK}/contents/{PATH}', query={'ref': revision})
    if remote['sha'] != proof_blob(source):
        raise SystemExit('The immutable source link differs from the local run')
    link = f'https://github.com/{FORK}/blob/{revision}/{PATH}'
    marker = 'A follow-up finite search also checked eight top terms.'
    body = comment['body']
    if marker not in body:
        original = 'The full stock bound for fewer top terms remains open.'
        if body.count(original) != 1:
            raise SystemExit('The original comment changed before the numerical update')
        update = f'''{marker} With at most four stock OR gates, group the projected pure stars by their connected components on the edge set. Count components that still contain an edge after removing the possible losses from the two dirty masks. Each further OR can merge at most one such component. The resulting filter leaves 8 pairs of dirty products at three pure OR gates and 410 at four. For each remaining pair, I enumerated the possible tagged OR stock and checked whether eight clean top terms can cover the 16 edge bits and the required tag. No pair gives a cover. This is a numerical exclusion for the eight-term case. The remaining cases with at most seven terms are open. [Enumeration source]({link})'''
        body = body.replace(original, '\n\n' + update)
        result = gh('graphql', payload={'query': EDIT, 'variables': {'id': comment['id'], 'body': body}})
        if result['data']['updateDiscussionComment']['comment']['url'] != comment['url']:
            raise SystemExit('The update returned another comment')
    verified = read_comment(comment['url'])['body']
    if marker not in verified or link not in verified:
        raise SystemExit('The checked numerical update is missing')
    receipt['numerical'] = link
    RECEIPT.write_text(json.dumps(receipt) + '\n')
    print(json.dumps({'discussion': comment['url'], 'numerical': link}))


if __name__ == '__main__':
    main()
