from pathlib import Path
import ast,hashlib,itertools,json,time

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase25_ten_complement_result.json'
GUARD=ROOT/'phase25_ten_complement_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'This exact diagnostic was already entered; read its retained result.'
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_bytes()
assert hashlib.sha256(spec).hexdigest()=='5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424'
helper=(ROOT.parent.parent/'checkpoint268/research/phase25_triple_once.py').read_bytes()
assert hashlib.sha256(helper).hexdigest()=='ff7bca8e7607f829e269eeb027efab5b736201d8924290f793bedb86cc660908'
block=spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0]
LR=ast.literal_eval(block.strip())
assert len(LR)==8 and all(len(r)==20 for r in LR)
scope={'LR':LR}
defs=[n for n in ast.parse(helper.decode()).body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=defs,type_ignores=[]),'<retained-functions-only>','exec'),scope)
step=scope['step']
pin=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
with GUARD.open('x') as f:
    json.dump({'schema':'P196_ONCE_QUERY_GUARD_V1','status':'ENTERED','script_sha256':pin,
      'domain':'v25=10; x25 in2..18; accepted x25=0/1 cases excluded from this new query; five independent actual candidate bits25,26,27,28cut4 and29cut2',
      'old_query_replays':0,'originals':1},f,indent=2)
started=time.monotonic();survivors=[];evaluated=0
for v,x,bits in itertools.product([10],range(2,19),itertools.product(range(2),repeat=5)):
    evaluated+=1;a,b,c,d,h=bits
    q25=[8,12,v,x];q26=step(25,q25,a)[:4];q27=step(26,q26,b)[:4]
    q28=step(27,q27,c)[:4];q29=step(28,q28,d)[:3]
    cut=(x+a)//10
    entry=(v,cut,q29[1],h) in {(10,0,11,1)}
    relative=q29[2] in [10*h+u for u in [2,3,6,7,8]]
    if not(entry and relative):continue
    survivors.append({'v25':v,'x25':x,'suffixes25to29':bits,'cut25three':cut,
      'rows':{str(t):q for t,q in zip(range(25,30),[q25,q26,q27,q28,q29])}})
groups={str(v):[] for v in [10]}
for v in [10]:
    for key in sorted({(s['x25'],*s['suffixes25to29']) for s in survivors if s['v25']==v}):
        groups[str(v)].append(key)
result={'schema':'P196_NEW_25_TEN_COMPLEMENT_ONCE_V1','script_sha256':pin,
 'spec_sha256':hashlib.sha256(spec).hexdigest(),'retained_functions_sha256':hashlib.sha256(helper).hexdigest(),
 'accepted25_actual':'2c80d237c5497f10db2f387914acd8b9d1c7dac0',
 'accepted29_actual':'8d6ff0d4de3c705ebe85b0cf157f2293e4a520dd',
 'status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE','old_query_replays':0,'originals':1,
 'evaluated':evaluated,'survivor_count':len(survivors),'groups':groups,'survivors':survivors,
 'elapsed_seconds':time.monotonic()-started,
 'qualification':'Necessary finite relaxation of SAME original rows; no full cap existence, ordinary196 entry or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ['survivors','groups']},indent=2))
for v,group in groups.items():print(v,group)
