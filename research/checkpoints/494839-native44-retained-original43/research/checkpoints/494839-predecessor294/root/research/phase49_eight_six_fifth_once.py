from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
WORK=ROOT.parents[2]
OUT=ROOT/'phase49_eight_six_fifth_result.json'
GUARD=ROOT/'phase49_eight_six_fifth_guard.json'
assert not OUT.exists() and not GUARD.exists(),'Inspect retained original; no replay.'
oldpath=WORK/'root_pending/checkpoint286/research/phase49_fourth_result.json'
oldbytes=oldpath.read_bytes()
old=json.loads(oldbytes)
retained=[r for r in old['survivors'] if (r['u49'],r['v51'],r['x49'])==(0,1,6)]
assert len(retained)==34
fourths=sorted({r['y49'] for r in retained})
assert fourths==[1,4,5,6]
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
with GUARD.open('x') as f:
 json.dump({'status':'ENTERED','script_sha256':sha,'originals':1,'old_query_replays':0,'scope':'NEW fifth49 for actual triple[10,8,6];34 existing fourth records reused without physical replay.'},f,indent=2)
start=time.monotonic();records=[];survivors=[];failed={}
for y,z,bits in itertools.product(fourths,range(19),itertools.product(range(2),repeat=4)):
 q=[10,8,6,y,z];rows={'49':q}
 for t,v in zip(range(49,53),bits):
  q=step(t,q,v)[:(4 if t==52 else 5)];rows[str(t+1)]=q
 cuts=[(rows[str(t)][4]+v)//10 for t,v in zip(range(49,53),bits)]
 matched=[i for i,r in enumerate(retained) if r['y49']==y and r['cut4_49to52']==cuts and all(rows[t][:len(q0)]==q0 for t,q0 in r['rows'].items())]
 stop=None if matched else 'accepted_fourth_profile'
 rec={'fourth49':y,'fifth49':z,'cut5_49to52':bits,'derived_cut4_49to52':cuts,'rows':rows,'retained_matches':matched,'failed_at':stop}
 records.append(rec)
 if stop is None:survivors.append(rec)
 else:failed[stop]=failed.get(stop,0)+1
cover=sorted({(r['fourth49'],r['fifth49'],r['cut5_49to52'][0],r['rows']['53'][2],r['rows']['53'][3]) for r in survivors})
result={'schema':'P196_NEW_PHASE49_EIGHT_SIX_FIFTH_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_ATTACHMENT_PENDING','script_sha256':sha,'retained_fourth_sha256':hashlib.sha256(oldbytes).hexdigest(),'retained_fourth_count':len(retained),'retained_fourth_records':retained,'evaluated':len(records),'survivor_count':len(survivors),'cover_fourth49_fifth49_cut49five_third53_fourth53':cover,'failed_at':failed,'survivors':survivors,'examined':records,'old_query_replays':0,'originals':1,'elapsed_seconds':time.monotonic()-start,'scope':'Necessary new fifth-column relaxation of original actual[10,8,6]; no cap witness, actual attachment, or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in {'examined','survivors','retained_fourth_records','cover_fourth49_fifth49_cut49five_third53_fourth53'}},indent=2))
print(json.dumps({'third53_fourth53':sorted({tuple(r['rows']['53'][2:]) for r in survivors}),'fourth49_count':{str(y):sum(r['fourth49']==y for r in survivors) for y in fourths}},indent=2))
