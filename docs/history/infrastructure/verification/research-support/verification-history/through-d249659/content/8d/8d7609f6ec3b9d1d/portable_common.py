"""Portable source preparation helpers. No subprocess, compiler, checker, network, or restoration."""
from pathlib import Path
import hashlib,json,os,re
def dig(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
def pin(p):
 p=Path(p);assert p.is_file() and not p.is_symlink(),str(p)
 return dict(path=str(p),**dig(p.read_bytes()))
def exact(p,want):
 p=Path(p);assert p.is_file() and not p.is_symlink(),str(p)
 assert dig(p.read_bytes())==norm(want),str(p)
def put_json(p,value):
 p=Path(p);b=(json.dumps(value,indent=2)+'\n').encode()
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:
  with p.open('xb') as f:f.write(b)
def local(W,relative):
 p=Path(relative)
 assert not p.is_absolute() and '..' not in p.parts and p.parts,relative
 return W/p
def capsule(W,want_sha):
 path=W/'capsule_manifest.json'
 assert dig(path.read_bytes())['sha256']==want_sha,'Root must supply the reviewed capsule SHA256'
 m=json.loads(path.read_bytes())
 assert m['status']=='SEALED_CLOUD_SOURCE_ONLY_NO_HOST_PREFLIGHT'
 assert m['native_actions']==0 and m['host_preflight_executed'] is False
 seen=set()
 for row in m['files']:
  assert row['path'] not in seen,row['path'];seen.add(row['path'])
  exact(local(W,row['path']),row)
 assert {'contract.json','prepare.py','seal.py','run.py','portable_common.py','reference_gate_utility.py','peer_binding.json'}<=seen
 c=json.loads((W/'contract.json').read_bytes())
 assert c['module']=='P196.Direct196Overflow.BSixNineEdgeReturn'
 assert c['provider_count']==132 and c['p196_nodes']==133
 assert c['full_theorems']==3 and c['predicates']==3 and c['predicate_body_audits']==3 and c['axiom_endpoints']==6
 assert c['seconds_per_action']==1200 and c['address_space_bytes']==8589934592 and c['threads']==1
 assert c['required_native_cpu']==7 and c['execution_owner']=='/root'
 assert c['allowed_axioms']==['propext','Classical.choice','Quot.sound']
 assert c['standard_runtime_roots']==['Lean','Std']
 assert c['accepted_dependency_compilation'] is False and c['accepted_dependency_replay'] is False
 assert c['provider_restoration'] is False and c['native_actions']==0
 assert c['independent_source_peer']['status']=='COMPLETE_INDEPENDENT_SOURCE_REVIEW_NO_FINDINGS'
 return m,c
def copy_exact(source,dest,want):
 source=Path(source);dest=Path(dest);exact(source,want)
 body=source.read_bytes();dest.parent.mkdir(parents=True,exist_ok=True)
 if dest.exists():exact(dest,want)
 else:
  with dest.open('xb') as f:f.write(body)
 exact(dest,want)
def imports(p):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',Path(p).read_text(),re.M)
def graph(plan,source_imports):
 providers=plan['providers'];n=plan['module']
 assert n not in providers and len(providers)==132
 assert plan['provider_count']==132 and plan['p196_graph_nodes']==133
 assert plan['standard_roots']==['Lean','Std'] and plan['imports']==source_imports
 order=plan['topological_order'];assert len(order)==len(set(order))==132 and set(order)==set(providers)
 ready=set()
 for name in order:
  row=providers[name];assert row['module']==name
  assert all(d in ready or d in ('Lean','Std') for d in row['imports']),(name,row['imports'])
  ready.add(name)
 seen=set()
 def visit(name):
  if name in ('Lean','Std'):return
  assert name in providers,name
  if name in seen:return
  seen.add(name)
  for dependency in providers[name]['imports']:visit(dependency)
 for name in source_imports:visit(name)
 assert seen==set(providers),'Unused or missing provider'
def gate_body(text):
 start=" text=action('strict-build'";end=" assert pin(obj)==receipt['object'];inputs(True)"
 assert text.count(start)==text.count(end)==1
 return text[text.index(start):text.index(end)]
