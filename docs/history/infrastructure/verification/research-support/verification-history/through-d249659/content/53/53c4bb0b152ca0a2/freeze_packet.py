from pathlib import Path
import json,hashlib
W=Path(__file__).resolve().parent
checks=json.loads((W/'author_checks.json').read_text());assert checks['failed']==0
excluded={'path_map.json','publication_progress.json','publication_receipt.json'}
rows=[]
for p in sorted(W.rglob('*')):
 if not p.is_file()or p.name in excluded or '__pycache__'in p.parts:continue
 b=p.read_bytes();b.decode('utf-8')
 rows.append(dict(path=str(p.relative_to(W)),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()))
data=dict(schema='p196.61415-fourth-selected.author-path-map.v1',status='SOURCE_ONLY_PENDING_INDEPENDENT_PEER_AND_ROOT_NATIVE',directory=str(W),repository='taco-jpg/p196-algorithm',author='/root/issue_frontier',root_contribution='Initial forward-only selected D9 idea; the new reverse-carry exclusion is authored here.',public_theorems=4,predicate_signatures=2,predicate_body_audits=2,axiom_endpoint_commands=6,author_static_checks=dict(passed=checks['passed'],failed=0),accepted_providers=135,pending_source_parents=3,new_targets=2,graph_nodes=140,core_context='132 accepted +1 pending +1 new =134',thin_context='135 accepted +3 pending +2 new =140',payload_count=len(rows),payload_bytes=sum(r['bytes']for r in rows),files=rows,native_actions=0,provider_replays=0,provider_object_reads=0,transition_queries=0,publication_boundary='Computed Git ids are identities only until the separate whole-readback publication receipt is sealed. Historical pending labels remain literal; original61415/13911 actual acceptance is additive.')
p=W/'path_map.json';p.write_text(json.dumps(data,indent=2)+'\n');b=p.read_bytes()
print(json.dumps(dict(payloads=len(rows),bytes=sum(r['bytes']for r in rows),map=dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())),indent=2))
