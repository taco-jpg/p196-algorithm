from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase57_seven_result.json';GUARD=ROOT/'phase57_seven_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'Read the retained original; no replay.'
base=ROOT.parent.parent
helper=(base/'checkpoint268/research/phase25_triple_once.py').read_bytes()
assert hashlib.sha256(helper).hexdigest()=='ff7bca8e7607f829e269eeb027efab5b736201d8924290f793bedb86cc660908'
spec=(base/'checkpoint267/research/Spec_input.lean').read_bytes()
assert hashlib.sha256(spec).hexdigest()=='5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424'
LR=ast.literal_eval(spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
scope={'LR':LR}
defs=[n for n in ast.parse(helper.decode()).body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=defs,type_ignores=[]),'<retained-definitions-only>','exec'),scope)
step=scope['step'];script_sha=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
heads={t:LR[t%8][((t+3)//4)%20] for t in range(57,62)}
with GUARD.open('x') as f:json.dump({'status':'ENTERED','script_sha256':script_sha,'originals':1,'old_query_replays':0,'domain':'NEW generic phase57 prefix [8,7,y], y<=18, four distinct cut3 suffixes through61; accepted global second61 in1/4/6/8. Disjoint from the second57=9 lane.'},f,indent=2)
start=time.monotonic();survivors=[];failed_at={};examined=[]
for y,bits in itertools.product(range(19),itertools.product(range(2),repeat=4)):
 q=[heads[57],7,y];rows={'57':q};valid=True;stop=None
 for t,a in zip(range(57,61),bits):
  q=step(t,q,a)[:(2 if t==60 else 3)];rows[str(t+1)]=q
  if not q or q[0]!=heads[t+1] or any(v>18 for v in q):
   valid=False;stop=t+1;failed_at[str(stop)]=failed_at.get(str(stop),0)+1;break
 if valid and q[1] not in {1,4,6,8}:
  valid=False;stop='61_second';failed_at[str(stop)]=failed_at.get(str(stop),0)+1
 record={'third57':y,'cuts57to60':bits,'rows':rows,'failed_at':stop}
 examined.append(record)
 if valid:survivors.append(record)
result={'schema':'P196_NEW_PHASE57_SEVEN_THIRD_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE','script_sha256':script_sha,'heads':heads,'source_spec_sha256':hashlib.sha256(spec).hexdigest(),'accepted_second61_provider':'d112fef40084d6cf819b24081b976531550a3cfb','evaluated':len(examined),'survivor_count':len(survivors),'failed_at':failed_at,'survivors':survivors,'examined':examined,'elapsed_seconds':time.monotonic()-start,'originals':1,'old_query_replays':0,'scope':'Actual-row necessary prefix relaxation only; no P196 verdict and no unconstrained carry identification.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in {'examined','survivors'}},indent=2))
