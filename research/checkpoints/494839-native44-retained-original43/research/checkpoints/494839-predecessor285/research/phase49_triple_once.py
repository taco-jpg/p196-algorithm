from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase49_triple_result.json';GUARD=ROOT/'phase49_triple_guard.json'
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
 'domain':'Q49=[10,6+2*v-5*u,x]; u=actual49cut2,v=actual51cut2,u1 impliesv1; x0..18; cut3 candidates49..52; actual53cut2 h',
 'originals':1,'old_query_replays':0,'old53_query':0},f,indent=2)
start=time.monotonic();survivors=[];evaluated=0
for u,v in ((0,0),(0,1),(1,1)):
 for x,bits in itertools.product(range(19),itertools.product(range(2),repeat=5)):
  evaluated+=1;a,b,c,d,h=bits
  if (x+a)//10!=u:continue
  q49=[10,6+2*v-5*u,x];q50=step(49,q49,a)[:3];q51=step(50,q50,b)[:3]
  if (q51[2]+c)//10!=v:continue
  q52=step(51,q51,c)[:3];q53=step(52,q52,d)[:2]
  if q50[:2]!=[0,13+4*v-9*u] or q51[:2]!=[6,4+4*v] or q52[:2]!=[13,8+9*v]:continue
  if q53!=[12,10+4*h]:continue
  survivors.append({'u49':u,'v51':v,'x49':x,'cuts49to52':bits[:4],'h53':h,
   'rows':{t:q for t,q in zip(range(49,54),[q49,q50,q51,q52,q53])}})
result={'schema':'P196_NEW_PHASE49_TRIPLE_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE',
 'script_sha256':pin,'spec_sha256':hashlib.sha256(spec).hexdigest(),'retained_functions_sha256':hashlib.sha256(helper).hexdigest(),
 'accepted45':'b8184dee5dfccb7898f8de99e766f9a78a528721','accepted49':'3c19d8c42d46bf70a9c0d63194eb3728e66825f3',
 'reused53':'49031dcd7198e4425010a73c30688a802760ed59',
 'evaluated':evaluated,'survivor_count':len(survivors),'survivors':survivors,'originals':1,'old_query_replays':0,'old53_query':0,
 'elapsed_seconds':time.monotonic()-start,'scope':'New SAME actual49 triple to existing53 pair; no P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'},indent=2))
