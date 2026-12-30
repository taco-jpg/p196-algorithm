"""Serialize the exact once-extracted selected16 rows into Lean trees.
No transition, feasibility query, classification, or Lean process is run.
"""
from pathlib import Path
from collections import defaultdict
import hashlib,json

INPUT=Path('/workspace/scratch/494839441414/frontier_selected16_early_graph_execution01/NODES.jsonl')
OUT=Path('/dev/shm/root_selected16_fresh_forest_source')
EXPECTED={'git_blob':'3609abd0c623880fed0419dd1e1da62161c91d4b','bytes':24317457,'sha256':'5fa4cd3c37473df59c49347b86faff6ae8742e49cb7e67349b05f8c49eea28a5'}
NS='W20ScalarT240.Terminal22Selected16Fresh'
PREFIX='Terminal22Selected16Fresh'
def pin(raw):
 return dict(git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())
raw=INPUT.read_bytes()
assert pin(raw)==EXPECTED
groups=defaultdict(list); ids=set(); records=[]
for line in raw.splitlines():
 r=json.loads(line)
 assert len(r)==8 and r[0] not in ids
 ids.add(r[0]); kind,s,_=r[0].split(':'); s=int(s)
 assert 22<=s<=53 and kind==('forced' if s<=24 else 'future')
 code=r[4]
 assert (type(code) is int and 0<=code<2**(25-s)) if kind=='forced' else code is None
 q=r[5]
 assert len(q)==15-(s-21)//4 and all(type(x) is int and 0<=x<=18 for x in q)
 assert r[6][1]==0 and len(r[6][2])==2 and sorted(b[0] for b in r[6][2])==[0,1]
 groups[kind,s,code].append(q)
expected_groups=({('forced',22,c) for c in range(7)} |
                 {('forced',23,c) for c in range(4)} |
                 {('forced',24,c) for c in range(2)} |
                 {('future',s,None) for s in range(25,54)})
assert len(ids)==83438 and set(groups)==expected_groups
for key,qs in groups.items():
 assert len(qs)==len({tuple(q) for q in qs}), ('duplicate prefix',key)
 qs.sort()
assert not OUT.exists()
S=OUT/'source/P196/W20ScalarT240'; S.mkdir(parents=True)
def row(q): return '['+','.join(map(str,q))+']'
def tree(qs,lo=0,hi=None):
 if hi is None: hi=len(qs)
 if lo==hi: return '.empty'
 mid=(lo+hi)//2
 return '(.node '+tree(qs,lo,mid)+' '+row(qs[mid])+' '+tree(qs,mid+1,hi)+')'
def header(imports):
 return ''.join('import P196.W20ScalarT240.'+x+'\n' for x in imports)+'\nnamespace '+NS+'\nopen PrefixTreeMembership\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\n\n'
files=[]; group_index=[]
for s in range(22,54):
 keys=[k for k in groups if k[1]==s]
 keys.sort(key=lambda k:-1 if k[2] is None else k[2])
 name=PREFIX+('ForcedTrees' if s<=24 else 'Tree')+str(s)
 text=header(['PrefixTreeMembership'])
 for kind,phase,code in keys:
  qs=groups[kind,phase,code]
  stem=('forced'+str(s)+'_'+str(code)) if kind=='forced' else 'fresh'+str(s)
  text+='def '+stem+'Tree : PrefixTree :=\n  '+tree(qs)+'\n\n'
  text+='def '+stem+'At : List (List Nat) :=\n  members '+stem+'Tree\n\n'
  group_index.append(dict(kind=kind,phase=s,remaining_code=code,rows=len(qs),tree=NS+'.'+stem+'Tree',members=NS+'.'+stem+'At',module='P196.W20ScalarT240.'+name,full_depth=len(qs[0]) if qs else None))
 text+='end '+NS+'\n'
 path=S/(name+'.lean.txt'); path.write_text(text)
 files.append(dict(path=str(path.relative_to(OUT)),module='P196.W20ScalarT240.'+name,pin=pin(path.read_bytes()),imports=['P196.W20ScalarT240.PrefixTreeMembership'],status='SOURCE_ONLY_NOT_INVOKED_DEFINITIONS_NO_EXCLUSION_CLAIM'))
text=header([r['module'].split('.')[-1] for r in files])
text+='def unforcedTree : Nat → PrefixTree\n'
for s in range(25,54):text+='  | '+str(s)+' => fresh'+str(s)+'Tree\n'
text+='  | _ => .empty\n\ndef forcedTree : Nat → Nat → PrefixTree\n'
for _,s,c in sorted(k for k in groups if k[0]=='forced'):
 text+='  | '+str(s)+', '+str(c)+' => forced'+str(s)+'_'+str(c)+'Tree\n'
text+='  | _, _ => .empty\n\nend '+NS+'\n'
path=S/(PREFIX+'Trees.lean.txt');path.write_text(text)
files.append(dict(path=str(path.relative_to(OUT)),module='P196.W20ScalarT240.'+PREFIX+'Trees',pin=pin(path.read_bytes()),imports=[r['module'] for r in files],status='SOURCE_ONLY_NOT_INVOKED_DEFINITIONS_NO_EXCLUSION_CLAIM'))
report=dict(schema='p196-selected16-fresh-Lean-forest-definitions-v1',input=EXPECTED,extraction_result='a92d856ac5b2c1dd92680848c3b6145843f145f7',nodes=83438,groups=42,phase_modules=32,sources=len(files),definitions=86,source_bytes=sum(r['pin']['bytes'] for r in files),records=files,groups_index=group_index,Lean_invocations=0,transition_evaluations=0,classifications=0,qualification='Exact saved-prefix definitions only. No node label, absent edge, terminal join, or finite closure is adopted as a theorem. All source certificates and dependency providers remain separate obligations.')
(OUT/'SOURCE_INDEX.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['nodes','groups','sources','definitions','source_bytes']}|{'index':pin((OUT/'SOURCE_INDEX.json').read_bytes())}))
