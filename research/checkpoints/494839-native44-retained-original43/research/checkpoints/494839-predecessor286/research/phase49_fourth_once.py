from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase49_fourth_result.json';GUARD=ROOT/'phase49_fourth_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'Read the retained result; no second original.'
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_bytes()
helper=(ROOT.parent.parent/'checkpoint268/research/phase25_triple_once.py').read_bytes()
prior=(ROOT.parent.parent/'checkpoint285/research/phase49_triple_result.json').read_bytes()
assert hashlib.sha256(spec).hexdigest()=='5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424'
assert hashlib.sha256(helper).hexdigest()=='ff7bca8e7607f829e269eeb027efab5b736201d8924290f793bedb86cc660908'
assert hashlib.sha256(prior).hexdigest()=='b9f63e92eaea1a0c3243322ed183b35f44de2b9614c71d0bf69dc68b7336e3f4'
LR=ast.literal_eval(spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
scope={'LR':LR};defs=[n for n in ast.parse(helper.decode()).body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=defs,type_ignores=[]),'<retained-functions-only>','exec'),scope)
step=scope['step'];pin=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
with GUARD.open('x') as f:
 json.dump({'schema':'P196_ONCE_QUERY_GUARD_V1','status':'ENTERED','script_sha256':pin,
 'domain':'Extend retained74 Q49 triple rows by one new fourth coefficient and four actual cut4 candidates; enforce every shared cut3 recurrence and accepted53 JointPair.',
 'originals':1,'old_query_replays':0,'old53_query':0},f,indent=2)
start=time.monotonic();survivors=[];evaluated=0;retained=json.loads(prior)['survivors'];kept=0
for index,old in enumerate(retained):
 if old['u49']==0 and old['v51']==0 and old['x49']==4:continue
 kept+=1
 for y,bits in itertools.product(range(19),itertools.product(range(2),repeat=4)):
  evaluated+=1;q=old['rows']['49']+[y];rows={'49':q};valid=True
  for t,A,cut3 in zip(range(49,53),bits,old['cuts49to52']):
   if (q[3]+A)//10!=cut3:valid=False;break
   q=step(t,q,A)[:(3 if t==52 else 4)]
   if q[:len(old['rows'][str(t+1)])]!=old['rows'][str(t+1)]:valid=False;break
   rows[str(t+1)]=q
  if not valid:continue
  support=([0,1,2,4,5,6,7] if old['h53']==0 else [10,11,12,14,15,16,17])
  if q[2] not in support:continue
  survivors.append({'prior_index':index,'u49':old['u49'],'v51':old['v51'],'x49':old['x49'],
   'cut3_49to52':old['cuts49to52'],'h53':old['h53'],'y49':y,'cut4_49to52':bits,'rows':rows})
groups={}
for r in survivors:
 key=str((r['u49'],r['v51'],r['x49']))
 groups.setdefault(key,{'fourth':set(),'third53':set(),'port49':set()})
 groups[key]['fourth'].add(r['y49']);groups[key]['third53'].add(r['rows']['53'][2]);groups[key]['port49'].add((r['y49'],r['cut4_49to52'][0]))
groups={k:{a:sorted(v) for a,v in x.items()} for k,x in groups.items()}
result={'schema':'P196_NEW_PHASE49_FOURTH_ONCE_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE',
 'script_sha256':pin,'spec_sha256':hashlib.sha256(spec).hexdigest(),'retained_functions_sha256':hashlib.sha256(helper).hexdigest(),
 'retained49_result_sha256':hashlib.sha256(prior).hexdigest(),'retained_inputs':kept,
 'accepted49':'9f037ace4f32f30eab856aaedb93e79a312397b6','reused53':'f8734abc412dcf53a661c10a9d65f5673e7d08f8',
 'evaluated':evaluated,'survivor_count':len(survivors),'groups':groups,'survivors':survivors,
 'originals':1,'old_query_replays':0,'old53_query':0,'elapsed_seconds':time.monotonic()-start,
 'scope':'New SAME actual49 fourth to existing53 joint pair; no P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'},indent=2))
