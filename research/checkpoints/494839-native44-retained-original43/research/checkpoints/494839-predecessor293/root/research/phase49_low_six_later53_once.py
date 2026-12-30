from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
WORK=ROOT.parents[2]
OUT=ROOT/'phase49_low_six_later53_result.json'
GUARD=ROOT/'phase49_low_six_later53_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'Inspect retained original; no replay.'
incoming_path=ROOT/'phase49_low_six_fifth_result.json'
incoming_bytes=incoming_path.read_bytes()
incoming=json.loads(incoming_bytes)
assert incoming['evaluated']==304 and incoming['survivor_count']==152
sources=sorted({tuple(r['rows']['53']) for r in incoming['survivors']})
helper=(WORK/'root_pending/checkpoint268/research/phase25_triple_once.py').read_bytes()
assert hashlib.sha256(helper).hexdigest()=='ff7bca8e7607f829e269eeb027efab5b736201d8924290f793bedb86cc660908'
spec=(WORK/'root_pending/checkpoint267/research/Spec_input.lean').read_bytes()
assert hashlib.sha256(spec).hexdigest()=='5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424'
LR=ast.literal_eval(spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
scope={'LR':LR};defs=[n for n in ast.parse(helper.decode()).body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=defs,type_ignores=[]),'<retained-definitions-only>','exec'),scope)
step=scope['step'];sha=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
with GUARD.open('x') as f:json.dump({'status':'ENTERED','script_sha256':sha,'originals':1,'old_query_replays':0,'scope':'NEW cross-join of forced low49 fifth survivors with actual53 carry history and accepted57 third constraints; earlier standalone53 support source acknowledged separately.'},f,indent=2)
start=time.monotonic();records=[];survivors=[];failed={}
for src,bits in itertools.product(sources,itertools.product(range(2),repeat=4)):
 q=list(src);rows={'53':q}
 for t,v in zip(range(53,57),bits):
  q=step(t,q,v)[:(3 if t==56 else 4)];rows[str(t+1)]=q
 cuts=[(rows[str(t)][3]+v)//10 for t,v in zip(range(53,57),bits)]
 z=src[2];u,v,w=cuts[0],cuts[2],cuts[3]
 if not ((z==10 and v==0) or (z==11 and u==0 and v==1 and w==0)):stop='accepted_actual53_carry_history'
 elif rows['55'][:2]!=[7,6] or rows['56'][:2]!=[14,12] or rows['57'][0]!=8:stop='accepted_actual_pairs_heads'
 elif rows['57'][1] not in [2,7,9]:stop='accepted_actual57_second'
 elif rows['57'][1]==7 and rows['57'][2] not in [0,4]:stop='accepted_actual57_seven_third'
 elif rows['57'][1]==9 and rows['57'][2] in [7,8,9,10] and rows['57'][2]!=7:stop='accepted_actual57_nine_third'
 else:stop=None
 rec={'source53':src,'cut4_53to56':bits,'derived_cut3_53to56':cuts,'rows':rows,'failed_at':stop};records.append(rec)
 if stop is None:survivors.append(rec)
 else:failed[stop]=failed.get(stop,0)+1
live={tuple(r['source53']) for r in survivors}
joined=[dict(incoming_index=i,source49=r['rows']['49'],source53=r['rows']['53'],cut5_49to52=r['cut5_49to52']) for i,r in enumerate(incoming['survivors']) if tuple(r['rows']['53']) in live]
cover=sorted({tuple(r['source53']) for r in survivors})
result={'schema':'P196_NEW_PHASE49_LOW_SIX_LATER53_JOIN_V1','status':'COMPUTATIONAL_EVIDENCE_ACTUAL_JOINT_ATTACHMENT_PENDING','script_sha256':sha,'incoming_sha256':hashlib.sha256(incoming_bytes).hexdigest(),'sources53':sources,'evaluated':len(records),'survivor_count':len(survivors),'source53_cover':cover,'incoming_join_count':len(joined),'incoming_join':joined,'failed_at':failed,'survivors':survivors,'examined':records,'old_query_replays':0,'originals':1,'elapsed_seconds':time.monotonic()-start,'scope':'Necessary actual-row join; old source-only53 support claim is prior work, not accepted proof. No cap witness or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in {'examined','survivors','incoming_join'}},indent=2))
