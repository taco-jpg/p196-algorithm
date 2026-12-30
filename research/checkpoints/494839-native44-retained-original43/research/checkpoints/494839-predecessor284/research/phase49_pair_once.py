from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase49_pair_result.json'
GUARD=ROOT/'phase49_pair_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'Read the retained result; no second original.'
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
expected={t:LR[t%8][((t+3)//4)%20] for t in range(50,54)}
with GUARD.open('x') as f:
 json.dump({'schema':'P196_ONCE_QUERY_GUARD_V1','status':'ENTERED','script_sha256':pin,
 'domain':'Q49=[10,v],v0..18; distinct cut2 candidates49..52; actual bulk50..53 heads',
 'parent_checkpoint':'c5b8d2ab6a3f55df283f5ae714c2fbeb3813abda',
 'originals':1,'old_query_replays':0},f,indent=2)
start=time.monotonic();survivors=[];evaluated=0
for v,bits in itertools.product(range(19),itertools.product(range(2),repeat=4)):
 evaluated+=1;a,b,c,d=bits
 q49=[10,v];q50=step(49,q49,a)[:2];q51=step(50,q50,b)[:2]
 q52=step(51,q51,c)[:2];q53=step(52,q52,d)[:1]
 rs={t:q for t,q in zip(range(49,54),[q49,q50,q51,q52,q53])}
 if any(rs[t][0]!=expected[t] for t in range(50,54)):continue
 survivors.append({'v49':v,'cuts49to52':bits,'rows':rs})
result={'schema':'P196_NEW_PHASE49_PAIR_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE',
 'script_sha256':pin,'spec_sha256':hashlib.sha256(spec).hexdigest(),
 'retained_functions_sha256':hashlib.sha256(helper).hexdigest(),'bulk_heads':expected,'initial49_head':10,
 'evaluated':evaluated,'survivor_count':len(survivors),'survivors':survivors,
 'old_query_replays':0,'originals':1,'elapsed_seconds':time.monotonic()-start,
 'scope':'New original-cap49-to53 pair supplier; no full cap or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'},indent=2))
