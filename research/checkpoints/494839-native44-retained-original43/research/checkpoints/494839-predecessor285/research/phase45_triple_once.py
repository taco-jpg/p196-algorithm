from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase45_triple_result.json';GUARD=ROOT/'phase45_triple_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'Read the retained result; no second original.'
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_bytes()
helper=(ROOT.parent.parent/'checkpoint268/research/phase25_triple_once.py').read_bytes()
assert hashlib.sha256(spec).hexdigest()=='5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424'
assert hashlib.sha256(helper).hexdigest()=='ff7bca8e7607f829e269eeb027efab5b736201d8924290f793bedb86cc660908'
LR=ast.literal_eval(spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
scope={'LR':LR};defs=[n for n in ast.parse(helper.decode()).body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=defs,type_ignores=[]),'<retained-functions-only>','exec'),scope)
step=scope['step'];pin=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
with GUARD.open('x') as f:
 json.dump({'schema':'P196_ONCE_QUERY_GUARD_V1','status':'ENTERED','script_sha256':pin,
 'domain':'Q45=[4+5*j,5+2*r,x]; j=actual43cut2,r=actual47cut2,j1 impliesr1; x0..18; cut3 candidates45..48; actual49cut2 p and51cut2 h',
 'originals':1,'old_query_replays':0},f,indent=2)
start=time.monotonic();survivors=[];evaluated=0
for j,r in ((0,0),(0,1),(1,1)):
 for x,bits in itertools.product(range(19),itertools.product(range(2),repeat=6)):
  evaluated+=1;a,b,c,d,p,h=bits
  if (x+a)//10+j!=1:continue
  q45=[4+5*j,5+2*r,x];q46=step(45,q45,a)[:3];q47=step(46,q46,b)[:3]
  if (q47[2]+c)//10!=r:continue
  q48=step(47,q47,c)[:3];q49=step(48,q48,d)[:2]
  if q46[:2]!=[9,11+4*r] or q47[:2]!=[13,1+4*r] or q48[:2]!=[7,3+9*r]:continue
  if q49[0]!=10 or q49[1]+5*p!=6+2*h:continue
  survivors.append({'j43':j,'r47':r,'x45':x,'cuts45to48':bits[:4],'p49':p,'h51':h,
   'rows':{t:q for t,q in zip(range(45,50),[q45,q46,q47,q48,q49])}})
result={'schema':'P196_NEW_PHASE45_TRIPLE_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE',
 'script_sha256':pin,'spec_sha256':hashlib.sha256(spec).hexdigest(),'retained_functions_sha256':hashlib.sha256(helper).hexdigest(),
 'accepted41':'5773b82fdb2516eaed8868b500faeab6416260a7','accepted45':'0e1dc02c83b1c59d08dffad2fd010cd6c5ecb7e6',
 'accepted49':'3c19d8c42d46bf70a9c0d63194eb3728e66825f3',
 'evaluated':evaluated,'survivor_count':len(survivors),'survivors':survivors,'originals':1,'old_query_replays':0,
 'elapsed_seconds':time.monotonic()-start,'scope':'New SAME actual45 triple to49 pair; no P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'},indent=2))
