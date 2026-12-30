from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase33_triple_result.json'
GUARD=ROOT/'phase33_triple_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'This diagnostic has already entered; read its retained result.'
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_bytes()
helper=(ROOT.parent.parent/'checkpoint268/research/phase25_triple_once.py').read_bytes()
assert hashlib.sha256(spec).hexdigest()=='5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424'
assert hashlib.sha256(helper).hexdigest()=='ff7bca8e7607f829e269eeb027efab5b736201d8924290f793bedb86cc660908'
block=spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0]
LR=ast.literal_eval(block.strip())
scope={'LR':LR}
defs=[n for n in ast.parse(helper.decode()).body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=defs,type_ignores=[]),'<retained-functions-only>','exec'),scope)
step=scope['step']
pin=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
with GUARD.open('x') as f:
 json.dump({'schema':'P196_ONCE_QUERY_GUARD_V1','status':'ENTERED','script_sha256':pin,
 'domain':'Q33=[10,1+4*u+2*v,x], u/v in0..1, x0..18; five independent bits33..36cut3 and37cut2',
 'originals':1,'old_query_replays':0},f,indent=2)
start=time.monotonic();survivors=[];evaluated=0
for u,v,x,bits in itertools.product(range(2),range(2),range(19),itertools.product(range(2),repeat=5)):
 evaluated+=1;a,b,c,d,h=bits
 q33=[10,1+4*u+2*v,x];q34=step(33,q33,a)[:3];q35=step(34,q34,b)[:3]
 q36=step(35,q35,c)[:3];q37=step(36,q36,d)[:2]
 if (x+a)//10!=u or (q35[2]+c)//10!=v:continue
 if q34[:2]!=[1,3+9*u+4*v] or q35[:2]!=[6,4+4*v] or q36[:2]!=[13,8+9*v]:continue
 if q37!=[12,11+4*h]:continue
 survivors.append({'u33':u,'v35':v,'x33':x,'cuts33to37':bits,
 'rows':{t:q for t,q in zip(range(33,38),[q33,q34,q35,q36,q37])}})
result={'schema':'P196_NEW_PHASE33_TRIPLE_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE',
 'script_sha256':pin,'spec_sha256':hashlib.sha256(spec).hexdigest(),
 'retained_functions_sha256':hashlib.sha256(helper).hexdigest(),
 'accepted33_actual':'936457475a0c1455c4308b821d84a752472e71aa',
 'accepted37_actual':'f1dec6d135591cdb802c90f2a4d26ebe08cd29d4',
 'evaluated':evaluated,'survivor_count':len(survivors),'survivors':survivors,
 'old_query_replays':0,'originals':1,'elapsed_seconds':time.monotonic()-start,
 'scope':'Necessary SAME original-cap third33 extension supporting new fourth29; no whole cap or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'},indent=2))
for u in range(2):
 for v in range(2):
  print('GROUP',u,v)
  for key in sorted({(s['x33'],s['cuts33to37'][0],s['cuts33to37'][2],s['cuts33to37'][4],tuple(s['rows'][34]),tuple(s['rows'][35]),tuple(s['rows'][36]),tuple(s['rows'][37])) for s in survivors if s['u33']==u and s['v35']==v}):print(key)
