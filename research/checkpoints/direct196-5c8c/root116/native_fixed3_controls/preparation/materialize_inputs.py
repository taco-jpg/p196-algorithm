#!/usr/bin/env python3
"""Materialize exact reviewed texts for three new independent targets; no Lean execution."""
from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root115-three-independent-native-v1')
assert not W.exists(), 'fresh context only'
W.mkdir(parents=True)
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
texts={}
for p in sorted(D.glob('remote_payloads_*.json')):texts.update(json.loads(p.read_bytes()))
rows=json.loads((D/'remote_rows.json').read_bytes())
for r in rows:
 b=texts[r['git_blob']].encode();actual=pin(b)
 assert actual['git_blob']==r['git_blob']
 for k in ('bytes','sha256'):
  if k in r:assert actual[k]==r[k],(r['relative_path'],k)
 p=W/r['relative_path'];p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 r.update(actual)
specs=[]
for short,src,aud,plan in [
 ('687','c570ae0ef4ec6dda75464a1412847f1213eab4df','309e4ae67915e23e71d983d9e8afe43e33046e8e','ce2614bda42cf1e34e9692516b6ed32cb2a5a6b6'),
 ('289','b05cf69f0f0dde1157151ebd6bbe840276d533eb','913245c4a090b4f9becf95dbc3ea886bd8335a18','2e9b351d171959079dd8de90412f4de679fa78ee'),
 ('1510','853b664c79a93fcadeea2979f30dd4e6cbc1f60e','de54453f79d9cf8e86db8f8e6fe9eaa60594ae94','7911256bb08fc57f994986d12b011558d1bca89d')]:
 p=json.loads(texts[plan]);t=p['target'];n=t['module'];count=len(t['theorem_endpoints'])
 assert not t['definition_endpoints']
 source_path='sources/'+n.replace('.','/')+'.lean';audit_path='audits/'+n.rsplit('.',1)[1]+'.full'+str(count)+'.audit.lean';plan_path='input/source_plans/'+short+'.json'
 for g,path in [(src,source_path),(aud,audit_path),(plan,plan_path)]:
  q=W/path;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(texts[g].encode())
 endpoints=[x['name'] for x in t['theorem_endpoints']]
 specs.append(dict(short=short,module=n,source=pin(texts[src].encode()),audit=pin(texts[aud].encode()),plan=pin(texts[plan].encode()),source_path=source_path,audit_path=audit_path,source_plan_path=plan_path,imports=t['imports'],full_theorem_assertions=count,definition_signatures=0,definition_body_assertions=0,endpoints=endpoints,source_endpoints=endpoints,theorem_endpoints=endpoints,definition_endpoints=[],audit_form='whole_theorem_examples_and_predicate_bodies',credit_classification='NEW_REVIEWED_SOURCE_PENDING_ORIGINAL_FOUR_GATES'))
(D/'materialized_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
(D/'target_specs.json').write_text(json.dumps(specs,indent=2)+'\n')
print(json.dumps({'workspace':str(W),'input_paths':len(rows),'unique_bodies':len(texts),'targets':[s['module'] for s in specs]}))
