import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from submit_exact_refutation import FORK, LOCAL, ROOT, gh, proof_blob

receipt_path = LOCAL / "runs/l48502-bounds.published.json"
receipt = json.loads(receipt_path.read_text())
old = receipt["commit"]
path = "research/L48502Bounds.lean"
if receipt.get("bounds_attribution") is not None:
    raise SystemExit("Attribution was already added")
original = (ROOT / path).read_bytes()
if proof_blob(original) != receipt["blobs"][path]:
    raise SystemExit("Local source differs from verified published source")
notice = b"""
-- This file adapts the five-input certificate from L_meta_42450.lean (PR 50958)
-- and the gate-elimination lemmas from L_meta_34908.lean (PR 46269).
-- The original sources are distributed under the repository's Apache-2.0 license.
-- Changes for L-meta-48502 specialize the domain to six inputs and add the cofactor proofs and witness.
"""
first, rest = original.split(b"\n", 1)
content = first + b"\n" + notice + rest
git = f"repos/{FORK}/git"
ref = "heads/research/l48502-bounds"
branch = gh(f"{git}/ref/{ref}")
if branch["object"]["sha"] != old:
    raise SystemExit("The research branch changed")
query = '''query($n:Int!) { repository(owner:"open-goat", name:"pequalnp-proofs") {
  discussion(number:$n) { comments(last:60) { nodes { id url body author {login} } } }
} }'''
def find():
    rows = gh("graphql", payload={"query": query, "variables": {"n": 21642}})["data"]["repository"]["discussion"]["comments"]["nodes"]
    return next(x for x in rows if x["url"] == receipt["discussion"] and x["author"]["login"] == "Fabnil")
comment = find()
body = comment["body"]
old_bounds = {name: url for name, url in receipt["lean"].items() if f"/{path}#L" in url}
sha = proof_blob(content)
remote = gh(f"{git}/blobs", payload={"content": content.decode(), "encoding": "utf-8"})["sha"]
if remote != sha:
    raise SystemExit("Wrong source digest")
base_tree = gh(f"{git}/commits/{old}")["tree"]["sha"]
tree = gh(f"{git}/trees", payload={"base_tree": base_tree, "tree": [
    {"path": path, "mode": "100644", "type": "blob", "sha": sha},
]})["sha"]
new = gh(f"{git}/commits", payload={"message": "Credit the reused Lean certificate and elimination lemmas",
                                   "tree": tree, "parents": [old]})["sha"]
gh(f"{git}/refs/{ref}", payload={"sha": new, "force": False}, method="PATCH")
item = gh(f"repos/{FORK}/contents/{path}", query={"ref": new})
if item["sha"] != sha or item["size"] != len(content):
    raise SystemExit("Remote attribution could not be verified")
for name, url in old_bounds.items():
    prefix, line = url.rsplit("#L", 1)
    new_url = prefix.replace(old, new) + f"#L{int(line) + notice.count(bytes([10]))}"
    body = body.replace(url, new_url)
    receipt["lean"][name] = new_url
mutation = '''mutation($id:ID!, $body:String!) {
  updateDiscussionComment(input:{commentId:$id,body:$body}) {comment {url}}
}'''
url = gh("graphql", payload={"query": mutation, "variables": {"id": comment["id"], "body": body}})["data"]["updateDiscussionComment"]["comment"]["url"]
if url != receipt["discussion"] or find()["body"] != body:
    raise SystemExit("Could not verify the updated links")
(ROOT / path).write_bytes(content)
receipt["bounds_attribution"] = {"commit": new, "blob": sha}
receipt_path.write_text(json.dumps(receipt) + "\n")
print(url)
