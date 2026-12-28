from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
WORK=ROOT.parents[2]
OUT=ROOT/'phase49_low_six_fifth_result.json'
GUARD=ROOT/'phase49_low_six_fifth_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'Inspect retained original; no replay.'
receipt=json.loads((WORK/'root_pending/checkpoint292/native/phase49_after_five_first/RECEIPT.json').read_text())
assert receipt['status']=='PASS' and receipt['source_git_blob']=='3a94d1cd5a8b4f99d5bedb2eedfc284116cf5fa0'
oldpath=WORK/'root_pending/checkpoint286/research/phase49_fourth_result.json'
oldbytes=oldpath.read_bytes()
old=json.loads(oldbytes)
retained=[r for r in old['survivors'] if r['u49']==0 and r['v51']==0 and r['x49']==6]
assert len(retained)==8
assert all(r['y49']==9 and r['cut4_49to52'][0]==0 for r in retained)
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
with GUARD.open('x') as f:json.dump({'status':'ENTERED','script_sha256':sha,'originals':1,'old_query_replays':0,'scope':'NEW fifth49 extension of accepted original low-pair profile [10,6,6,9]; eight existing fourth records read only.'},f,indent=2)
start=time.monotonic();records=[];survivors=[];failed={}
for z,bits in itertools.product(range(19),itertools.product(range(2),repeat=4)):
 q=[10,6,6,9,z];rows={'49':q}
 for t,v in zip(range(49,53),bits):
  q=step(t,q,v)[:(4 if t==52 else 5)];rows[str(t+1)]=q
 cuts=[(rows[str(t)][4]+v)//10 for t,v in zip(range(49,53),bits)]
 matched=[r for r in retained if r['cut4_49to52']==cuts and all(rows[t][:len(q0)]==q0 for t,q0 in r['rows'].items())]
 stop=None if matched else 'accepted_fourth_profile'
 rec={'fifth49':z,'cut5_49to52':bits,'derived_cut4_49to52':cuts,'rows':rows,'failed_at':stop}
 records.append(rec)
 if stop is None:survivors.append(rec)
 else:failed[stop]=failed.get(stop,0)+1
cover=sorted({(r['fifth49'],r['cut5_49to52'][0],r['rows']['53'][2],r['rows']['53'][3]) for r in survivors})
result={'schema':'P196_NEW_PHASE49_LOW_SIX_FIFTH_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_ACTUAL_FIFTH_ATTACHMENT_PENDING','script_sha256':sha,'retained_fourth_sha256':hashlib.sha256(oldbytes).hexdigest(),'retained_fourth_count':len(retained),'retained_fourth_records':retained,'evaluated':len(records),'survivor_count':len(survivors),'cover_fifth49_cut49five_third53_fourth53':cover,'failed_at':failed,'survivors':survivors,'examined':records,'old_query_replays':0,'originals':1,'elapsed_seconds':time.monotonic()-start,'scope':'Necessary prefix relaxation extending one accepted actual branch; no cap witness or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in {'examined','survivors','retained_fourth_records'}},indent=2))
