from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
WORK=ROOT.parents[2]
OUT=ROOT/'phase61_third_result.json'
GUARD=ROOT/'phase61_third_guard.json'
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
heads={t:LR[t%8][((t+3)//4)%20] for t in range(61,66)}
sha=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
with GUARD.open('x') as f:json.dump({'status':'ENTERED','script_sha256':sha,'originals':1,'old_query_replays':0,'scope':'New actual61 third column through65; distinct from old two-column classification.'},f,indent=2)
start=time.monotonic();records=[];survivors=[];failed={}
source_carry={1:1,4:0,6:0,8:1}
for y,z,bits in itertools.product([1,4,6,8],range(19),itertools.product(range(2),repeat=4)):
 rows={'61':[7,y,z]};stop=None;a,b,c,d=bits
 if (z+a)//10!=source_carry[y]:stop='61_cut2'
 else:
  q=rows['61']
  for t,v in zip(range(61,65),bits):
   q=step(t,q,v)[:(2 if t==64 else 3)];rows[str(t+1)]=q
   if q[0]!=heads[t+1] or any(n>18 for n in q):stop=str(t+1)+'_head';break
  if stop is None and (rows['63'][2]+c)//10!=1:stop='63_cut2'
  if stop is None and (rows['64'][2]+d)//10!=0:stop='64_cut2'
  if stop is None and rows['65'][1] not in [11,13,15,17,18]:stop='65_second'
 record={'second61':y,'third61':z,'cut3_61to64':bits,'rows':rows,'failed_at':stop}
 records.append(record)
 if stop is None:survivors.append(record)
 else:failed[stop]=failed.get(stop,0)+1
cover=sorted({(r['second61'],r['third61'],r['cut3_61to64'][0],r['rows']['65'][1]) for r in survivors})
result={'schema':'P196_NEW_PHASE61_THIRD_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE','script_sha256':sha,'heads':heads,'provider61':'d112fef40084d6cf819b24081b976531550a3cfb','provider65':receipt['source_git_blob'],'evaluated':len(records),'survivor_count':len(survivors),'cover_second61_third61_cut61three_second65':cover,'failed_at':failed,'survivors':survivors,'examined':records,'old_query_replays':0,'originals':1,'elapsed_seconds':time.monotonic()-start,'scope':'Necessary actual-prefix relaxation; no complete cap witness or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in {'examined','survivors'}},indent=2))
