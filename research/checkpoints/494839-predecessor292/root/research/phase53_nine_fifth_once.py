from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
WORK=ROOT.parents[2]
OUT=ROOT/'phase53_nine_fifth_result.json'
GUARD=ROOT/'phase53_nine_fifth_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'Inspect retained original; no replay.'
for rel,blob in [('root_pending/checkpoint292/native/phase49_nine_survivor_first','4095602bbb7f30d1daebbb396b9d1f76d51c5606'),('root_pending/checkpoint292/native/phase57_fourth_actual_first','2413c5a2085fc54c74ae42673c0b8b4e3237b0fb')]:
 r=json.loads((WORK/rel/'RECEIPT.json').read_text())
 assert r['status']=='PASS' and r['source_git_blob']==blob
helper=(WORK/'root_pending/checkpoint268/research/phase25_triple_once.py').read_bytes()
assert hashlib.sha256(helper).hexdigest()=='ff7bca8e7607f829e269eeb027efab5b736201d8924290f793bedb86cc660908'
spec=(WORK/'root_pending/checkpoint267/research/Spec_input.lean').read_bytes()
assert hashlib.sha256(spec).hexdigest()=='5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424'
LR=ast.literal_eval(spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
scope={'LR':LR}
defs=[n for n in ast.parse(helper.decode()).body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=defs,type_ignores=[]),'<retained-definitions-only>','exec'),scope)
step=scope['step']
sha=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
with GUARD.open('x') as f:json.dump({'status':'ENTERED','script_sha256':sha,'originals':1,'old_query_replays':0,'scope':'New fifth53 extension of accepted fixed fourth53=9 with actual cuts53/54/55 at4=1/0/0 and actual57 fourth cover.'},f,indent=2)
start=time.monotonic();records=[];survivors=[];failed={}
for x,bits in itertools.product(range(19),itertools.product(range(2),repeat=4)):
 q=[12,10,2,9,x];rows={'53':q};stop=None
 for t,v in zip(range(53,57),bits):
  q=step(t,q,v)[:(4 if t==56 else 5)];rows[str(t+1)]=q
 cuts=[(rows[str(t)][4]+v)//10 for t,v in zip(range(53,57),bits)]
 if cuts[:3]!=[1,0,0]:stop='accepted_actual_cut4_links'
 elif rows['55'][:4]!=[7,6,7,15] or rows['56'][:4]!=[14,12,15,10] or rows['57'][:3]!=[8,9,7]:stop='accepted_actual_prefixes'
 elif rows['57'][3] not in [2,3,4,7,8,13,18]:stop='accepted_actual57_fourth_cover'
 rec={'fifth53':x,'cut5_53to56':bits,'derived_cut4_53to56':cuts,'rows':rows,'failed_at':stop}
 records.append(rec)
 if stop is None:survivors.append(rec)
 else:failed[stop]=failed.get(stop,0)+1
cover=sorted({(r['fifth53'],r['cut5_53to56'][0],r['rows']['57'][3],r['derived_cut4_53to56'][3]) for r in survivors})
result={'schema':'P196_NEW_PHASE53_NINE_FIFTH_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_ACTUAL_FIFTH_ATTACHMENT_PENDING','script_sha256':sha,'evaluated':len(records),'survivor_count':len(survivors),'cover_fifth53_cut53five_fourth57_cut56four':cover,'failed_at':failed,'survivors':survivors,'examined':records,'old_query_replays':0,'originals':1,'elapsed_seconds':time.monotonic()-start,'scope':'Necessary prefix relaxation from accepted actual profiles; no cap witness or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in {'examined','survivors'}},indent=2))
