from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
WORK=ROOT.parents[2]
OUT=ROOT/'phase57_fourth_result.json'
GUARD=ROOT/'phase57_fourth_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'Inspect retained original; no replay.'
receipt=json.loads((WORK/'root_pending/checkpoint291/native/phase65_two_actual_first/RECEIPT.json').read_text())
assert receipt['status']=='PASS' and receipt['source_git_blob']=='4699704c911ff1bf5b3623b4ba59c3e69191bda4'
helper=(WORK/'root_pending/checkpoint268/research/phase25_triple_once.py').read_bytes()
assert hashlib.sha256(helper).hexdigest()=='ff7bca8e7607f829e269eeb027efab5b736201d8924290f793bedb86cc660908'
spec=(WORK/'root_pending/checkpoint267/research/Spec_input.lean').read_bytes()
assert hashlib.sha256(spec).hexdigest()=='5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424'
LR=ast.literal_eval(spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
scope={'LR':LR}
defs=[n for n in ast.parse(helper.decode()).body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=defs,type_ignores=[]),'<retained-definitions-only>','exec'),scope)
step=scope['step']
heads={t:LR[t%8][((t+3)//4)%20] for t in range(57,62)}
sha=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
with GUARD.open('x') as f:json.dump({'status':'ENTERED','script_sha256':sha,'originals':1,'old_query_replays':0,'scope':'New fourth57-to-third61 relaxation; actual61 third attachment still required.'},f,indent=2)
start=time.monotonic();records=[];survivors=[];failed={}
thirds={1:[9,13,14,18],4:[1,2,5,6,7],6:[3,4,8,9],8:[11,12,15,16,17]}
for k,x,bits in itertools.product([7,9],range(19),itertools.product(range(2),repeat=4)):
 q=[8,k,4 if k==7 else 7,x];rows={'57':q};stop=None
 for t,v in zip(range(57,61),bits):
  q=step(t,q,v)[:(3 if t==60 else 4)];rows[str(t+1)]=q
  if q[0]!=heads[t+1] or any(n>18 for n in q):stop=str(t+1)+'_head';break
 cut3=None
 if stop is None:
  cut3=[(rows[str(t)][3]+v)//10 for t,v in zip(range(57,61),bits)]
  a,b,c,d=cut3;y,z=q[1:3]
  if k==7:
   prior=a==1 and c==1 and ((b==0 and y==6) or (b==1 and y==8))
  else:
   prior=(a==0 and c==0 and d==0 and y==4) or (a==0 and c==1 and y==6) or (a==1 and c==1 and y==8)
  if not prior:stop='accepted_57_cut3_selection'
  elif z not in thirds.get(y,[]):stop='new_61_third_values'
 rec={'second57':k,'fourth57':x,'cut4_57to60':bits,'derived_cut3_57to60':cut3,'rows':rows,'failed_at':stop}
 records.append(rec)
 if stop is None:survivors.append(rec)
 else:failed[stop]=failed.get(stop,0)+1
cover=sorted({(r['second57'],r['fourth57'],r['cut4_57to60'][0],r['rows']['61'][1],r['rows']['61'][2]) for r in survivors})
result={'schema':'P196_NEW_PHASE57_FOURTH_ONCE_V1','status':'CONDITIONAL_COMPUTATIONAL_EVIDENCE_ACTUAL61_ATTACHMENT_REQUIRED','script_sha256':sha,'heads':heads,'provider61_pure':'051827c8d9e2414a33b68fab796359f1cce25575','evaluated':len(records),'survivor_count':len(survivors),'cover_second57_fourth57_cut57four_second61_third61':cover,'failed_at':failed,'survivors':survivors,'examined':records,'old_query_replays':0,'originals':1,'elapsed_seconds':time.monotonic()-start,'scope':'Necessary prefix relaxation conditional on the new actual61 third attachment; no cap witness or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in {'examined','survivors'}},indent=2))
