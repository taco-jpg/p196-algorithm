from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase41_triple_result.json';GUARD=ROOT/'phase41_triple_guard.json'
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
 'domain':'Q41=[2,3+4*u+w,x]; actual41/43cut2 u,w not both1; x0..18; cut3 candidates41..44; actual47cut2 h',
 'originals':1,'old_query_replays':0},f,indent=2)
start=time.monotonic();survivors=[];evaluated=0
for u,w in ((0,0),(0,1),(1,0)):
 for x,bits in itertools.product(range(19),itertools.product(range(2),repeat=5)):
  evaluated+=1;a,b,c,d,h=bits
  if (x+a)//10!=u:continue
  q41=[2,3+4*u+w,x];q42=step(41,q41,a)[:3];q43=step(42,q42,b)[:3]
  if (q43[2]+c)//10!=w:continue
  q44=step(43,q43,c)[:3];q45=step(44,q44,d)[:2]
  if q42[:2]!=[4,6+9*u+2*w] or q43[:2]!=[11,10+2*w] or q44[:2]!=[3,1+5*w]:continue
  if q45!=[4+5*w,5+2*h]:continue
  survivors.append({'u41':u,'w43':w,'x41':x,'cuts41to44':bits[:4],'h47':h,
   'rows':{t:q for t,q in zip(range(41,46),[q41,q42,q43,q44,q45])}})
result={'schema':'P196_NEW_PHASE41_TRIPLE_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE',
 'script_sha256':pin,'spec_sha256':hashlib.sha256(spec).hexdigest(),'retained_functions_sha256':hashlib.sha256(helper).hexdigest(),
 'accepted41':'cc484069cbf5e8bbab88027912010ea3832422a4','accepted37':'e28f21316c9ed1d8d1dcf9ef1618ec6b1291b509',
 'accepted45':'0e1dc02c83b1c59d08dffad2fd010cd6c5ecb7e6',
 'evaluated':evaluated,'survivor_count':len(survivors),'survivors':survivors,'originals':1,'old_query_replays':0,
 'elapsed_seconds':time.monotonic()-start,'scope':'New SAME actual41 triple to45 pair; no P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'},indent=2))
