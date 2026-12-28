from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase29_fourth_result.json'
GUARD=ROOT/'phase29_fourth_guard.json'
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
 'domain':'Q29=[17,11,12+i,x], i0/1, x0..18; independent bits29..32cut4,33cut2,35cut2',
 'originals':1,'old_query_replays':0},f,indent=2)
cover={(0,0):{0,1,2,6,7},(0,1):{2,3,4,6,7,9},
 (1,0):{9,10,11,12,14,16,17},(1,1):{12,13,16,17}}
start=time.monotonic();survivors=[];evaluated=0
for i,x,bits in itertools.product(range(2),range(19),itertools.product(range(2),repeat=6)):
 evaluated+=1;a,b,c,d,u,v=bits
 q29=[17,11,12+i,x];q30=step(29,q29,a)[:4];q31=step(30,q30,b)[:4]
 q32=step(31,q31,c)[:4];q33=step(32,q32,d)[:3]
 if (q31[3]+c)//10!=1:continue
 if q33[:2]!=[10,1+4*u+2*v]:continue
 if q33[2] not in cover[(u,v)]:continue
 survivors.append({'i29':i,'x29':x,'cuts29to35':bits,
 'rows':{t:q for t,q in zip(range(29,34),[q29,q30,q31,q32,q33])}})
result={'schema':'P196_NEW_PHASE29_FOURTH_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE',
 'script_sha256':pin,'spec_sha256':hashlib.sha256(spec).hexdigest(),
 'retained_functions_sha256':hashlib.sha256(helper).hexdigest(),
 'accepted29_two_prefixes':'8e7df118cf21be0d6914f7356a2996ebd9fba4c3',
 'accepted31cut3':'8d6ff0d4de3c705ebe85b0cf157f2293e4a520dd',
 'accepted33_triple':'f6f542c4ba4e4b9afccc70a3e90f216e88419fff',
 'evaluated':evaluated,'survivor_count':len(survivors),'survivors':survivors,
 'old_query_replays':0,'originals':1,'elapsed_seconds':time.monotonic()-start,
 'scope':'Necessary SAME original-cap fourth29 extension using exact accepted33 cover; no cap existence or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'},indent=2))
for i in range(2):
 print('GROUP',i)
 for key in sorted({(s['x29'],s['cuts29to35'][0],s['cuts29to35'][2],s['cuts29to35'][4],s['cuts29to35'][5],tuple(s['rows'][30]),tuple(s['rows'][31]),tuple(s['rows'][32]),tuple(s['rows'][33])) for s in survivors if s['i29']==i}):print(key)
