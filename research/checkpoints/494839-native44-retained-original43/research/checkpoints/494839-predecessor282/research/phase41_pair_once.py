from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase41_pair_result.json'
GUARD=ROOT/'phase41_pair_guard.json'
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
expected={t:LR[t%8][((t+3)//4)%20] for t in range(41,45)}
with GUARD.open('x') as f:
 json.dump({'schema':'P196_ONCE_QUERY_GUARD_V1','status':'ENTERED','script_sha256':pin,
 'domain':'Q41=[2,v], v0..18; four independent cut2 candidates41..44; actual bulk heads42..44; exceptional45 head in [4,9]',
 'originals':1,'old_query_replays':0},f,indent=2)
start=time.monotonic();survivors=[];evaluated=0
for v,bits in itertools.product(range(19),itertools.product(range(2),repeat=4)):
 evaluated+=1;a,b,c,d=bits
 q41=[2,v];q42=step(41,q41,a)[:2];q43=step(42,q42,b)[:2]
 q44=step(43,q43,c)[:2];q45=step(44,q44,d)[:1]
 rs={t:q for t,q in zip(range(41,46),[q41,q42,q43,q44,q45])}
 if any(rs[t][0]!=expected[t] for t in range(42,45)):continue
 if q45[0] not in (4,9):continue
 survivors.append({'v41':v,'cuts41to44':bits,'rows':rs})
result={'schema':'P196_NEW_PHASE41_PAIR_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE',
 'script_sha256':pin,'spec_sha256':hashlib.sha256(spec).hexdigest(),
 'retained_functions_sha256':hashlib.sha256(helper).hexdigest(),'bulk_heads':expected,'exceptional45':[4,9],
 'evaluated':evaluated,'survivor_count':len(survivors),'survivors':survivors,
 'old_query_replays':0,'originals':1,'elapsed_seconds':time.monotonic()-start,
 'scope':'New original-cap41-to45 pair supplier for the reserved37triple continuation. No full cap or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
