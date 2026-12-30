from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase37_triple_result.json'
GUARD=ROOT/'phase37_triple_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'This diagnostic has already entered; read its retained result.'
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_bytes()
helper=(ROOT.parent.parent/'checkpoint268/research/phase25_triple_once.py').read_bytes()
assert hashlib.sha256(spec).hexdigest()=='5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424'
assert hashlib.sha256(helper).hexdigest()=='ff7bca8e7607f829e269eeb027efab5b736201d8924290f793bedb86cc660908'
block=spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0]
LR=ast.literal_eval(block.strip());scope={'LR':LR}
defs=[n for n in ast.parse(helper.decode()).body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=defs,type_ignores=[]),'<retained-functions-only>','exec'),scope)
step=scope['step'];pin=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
with GUARD.open('x') as f:
 json.dump({'schema':'P196_ONCE_QUERY_GUARD_V1','status':'ENTERED','script_sha256':pin,
 'domain':'u=H37cut2; Q37=[12,11+4u,x], x0..18; four independent cut3 candidates37..40; v=H41cut2,w=H43cut2; 37/39 inner cuts; exact pair41 [2,3+4v+w]',
 'originals':1,'old_query_replays':0},f,indent=2)
start=time.monotonic();survivors=[];evaluated=0
for u,x,bits in itertools.product(range(2),range(19),itertools.product(range(2),repeat=6)):
 evaluated+=1;a,b,c,d,v,w=bits
 if (x+a)//10!=u:continue
 q37=[12,11+4*u,x];q38=step(37,q37,a)[:3];q39=step(38,q38,b)[:3]
 if (q39[2]+c)//10!=1:continue
 q40=step(39,q39,c)[:3];q41=step(40,q40,d)[:2]
 if q38[:2]!=[6,3+9*u] or q39[:2]!=[10,9] or q40[:2]!=[2,0]:continue
 if q41!=[2,3+4*v+w]:continue
 survivors.append({'u37':u,'x37':x,'cuts37to43':bits,
 'rows':{t:q for t,q in zip(range(37,42),[q37,q38,q39,q40,q41])}})
result={'schema':'P196_NEW_PHASE37_TRIPLE_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE',
 'script_sha256':pin,'spec_sha256':hashlib.sha256(spec).hexdigest(),
 'retained_functions_sha256':hashlib.sha256(helper).hexdigest(),
 'pair37_source':'f1dec6d135591cdb802c90f2a4d26ebe08cd29d4',
 'pair41_source':'cc484069cbf5e8bbab88027912010ea3832422a4',
 'evaluated':evaluated,'survivor_count':len(survivors),'survivors':survivors,
 'old_query_replays':0,'originals':1,'elapsed_seconds':time.monotonic()-start,
 'scope':'Original-cap37 third-coefficient continuation with retained41/43carry correlations; no full cap or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'},indent=2))
compact=sorted(set((s['u37'],s['x37'],s['cuts37to43'][0],s['cuts37to43'][2],s['cuts37to43'][4],s['cuts37to43'][5],s['rows'][38][2],s['rows'][39][2],s['rows'][40][2]) for s in survivors))
print(json.dumps({'compact_u_x_a_c_v_w_r38_r39_r40':compact},indent=2))
