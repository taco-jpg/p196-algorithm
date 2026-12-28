from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase33_fourth_result.json';GUARD=ROOT/'phase33_fourth_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'Original already entered; read the saved result.'
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_bytes()
helper=(ROOT.parent.parent/'checkpoint268/research/phase25_triple_once.py').read_bytes()
assert hashlib.sha256(spec).hexdigest()=='5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424'
assert hashlib.sha256(helper).hexdigest()=='ff7bca8e7607f829e269eeb027efab5b736201d8924290f793bedb86cc660908'
block=spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0]
scope={'LR':ast.literal_eval(block.strip())}
defs=[n for n in ast.parse(helper.decode()).body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=defs,type_ignores=[]),'<retained-functions-only>','exec'),scope)
step=scope['step'];pin=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
allowed={(0,0):[0,1,2,6,7],(0,1):[2,3,4,6,7,9],(1,0):[9,10,11,12,16,17],(1,1):[12,13,17]}
with GUARD.open('x') as f:
 json.dump({'schema':'P196_ONCE_QUERY_GUARD_V1','status':'ENTERED','script_sha256':pin,
 'domain':'Q33=[10,1+4u+2v,z,x], u,v bits; z,x0..18; distinct actual candidate cut4 bits33..36; h=H37cut2; accepted33cover/bad-case exclusion and37third cover',
 'originals':1,'old_query_replays':0},f,indent=2)
start=time.monotonic();survivors=[];evaluated=0
for u,v,z,x,bits in itertools.product(range(2),range(2),range(19),range(19),itertools.product(range(2),repeat=5)):
 evaluated+=1;a,b,c,d,h=bits
 if z not in allowed[(u,v)]:continue
 cut33=(x+a)//10
 if (z+cut33)//10!=u:continue
 q33=[10,1+4*u+2*v,z,x];q34=step(33,q33,a)[:4];q35=step(34,q34,b)[:4]
 cut35=(q35[3]+c)//10
 if (q35[2]+cut35)//10!=v:continue
 q36=step(35,q35,c)[:4];q37=step(36,q36,d)[:3]
 if q34[:2]!=[1,3+9*u+4*v] or q35[:2]!=[6,4+4*v] or q36[:2]!=[13,8+9*v]:continue
 if q37[:2]!=[12,11+4*h]:continue
 r=q37[2]
 if not (r==10*h+3 or r==10*h+8 or (h==0 and r in (4,9))):continue
 survivors.append({'u33':u,'v35':v,'z33':z,'x33':x,'cuts33to37':bits,'cut33at3':cut33,'cut35at3':cut35,
 'rows':{t:q for t,q in zip(range(33,38),[q33,q34,q35,q36,q37])}})
result={'schema':'P196_NEW_PHASE33_FOURTH_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE',
 'script_sha256':pin,'spec_sha256':hashlib.sha256(spec).hexdigest(),'retained_functions_sha256':hashlib.sha256(helper).hexdigest(),
 'accepted33':'f6f542c4ba4e4b9afccc70a3e90f216e88419fff','accepted33bad':'f0ab614594419bf7a1086b4367c46b50835d507d',
 'accepted37':'e28f21316c9ed1d8d1dcf9ef1618ec6b1291b509','evaluated':evaluated,'survivor_count':len(survivors),
 'survivors':survivors,'originals':1,'old_query_replays':0,'elapsed_seconds':time.monotonic()-start,
 'scope':'Necessary SAME actual33fourth continuation; no full cap or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'},indent=2))
print(json.dumps({'surviving_u_v_z':sorted(set((s['u33'],s['v35'],s['z33']) for s in survivors)),
 'q36_patterns':sorted(set(tuple(s['rows'][36]) for s in survivors))},indent=2))
