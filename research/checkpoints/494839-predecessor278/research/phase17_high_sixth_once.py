from pathlib import Path
import ast,hashlib,itertools,json,time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase17_high_sixth_result.json'
GUARD=ROOT/'phase17_high_sixth_guard.json'
assert not OUT.exists() and not GUARD.exists(), 'Original consumed: read retained guard/result; never replay.'
source=Path(__file__).read_bytes()
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_bytes()
retained=ROOT.parent.parent/'checkpoint268/research/phase25_triple_once.py'
helper=retained.read_bytes()
LR=ast.literal_eval(spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
tree=ast.parse(helper.decode())
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),'retained_prefix_functions','exec'))
metadata={'schema':'P196_NEW_PHASE17_HIGH_SIXTH_ONCE_V1','script_sha256':hashlib.sha256(source).hexdigest(),
 'spec_sha256':hashlib.sha256(spec).hexdigest(),'retained_functions_sha256':hashlib.sha256(helper).hexdigest(),
 'accepted17_actual':'0c0918694471305732e77ac57da3a90b68de022e',
 'accepted21_actual':'0d868a394a23f351289c9af1ae60d29aac849296',
 'domain':'5 fifth17 values x19 sixth17 values x64 independent six-bit assignments',
 'status':'RESERVED_BEFORE_EXECUTION','old_query_replays':0,'originals':1}
with GUARD.open('x') as f: f.write(json.dumps(metadata,indent=2)+'\n')
start=time.monotonic();evaluated=0;survivors=[]
cover21={(1,1),(2,0),(2,1),(3,0),(4,0),(6,0),(6,1),(7,0),(7,1),(8,1),(9,0)}
for v,x,bits in itertools.product([10,11,14,15,16],range(19),itertools.product(range(2),repeat=6)):
 evaluated+=1;a,b,c,d,e,f=bits
 A=(x+a)//10
 if (v+A)//10!=1:continue
 q17=[10,7,8,11,v,x]
 q18=step(17,q17,a)[:6]
 q19=step(18,q18,b)[:6]
 C=(q19[5]+c)//10
 if (q19[4]+C)//10!=0:continue
 q20=step(19,q19,c)[:6]
 q21=step(20,q20,d)[:5]
 E=(q21[4]+e)//10
 if q21[:3]!=[9,5,13] or (q21[3],E) not in cover21:continue
 q22=step(21,q21,e)[:5]
 F=(q22[4]+f)//10
 if q21[3] in (4,9) and F!=0:continue
 survivors.append({'v17':v,'x17':x,'suffixes17to22':bits,'cut17five':A,'cut19five':C,'cut21four':E,'cut22four':F,
  'rows':{str(t):q for t,q in zip(range(17,23),[q17,q18,q19,q20,q21,q22])}})
cover=sorted({(s['v17'],s['x17'],s['suffixes17to22'][0]) for s in survivors})
result={**metadata,'status':'COMPUTATIONAL_EVIDENCE_ONLY_PENDING_LEAN',
 'evaluated':evaluated,'survivors':survivors,'survivor_count':len(survivors),'cover_v17_x17_cut6':cover,
 'elapsed_seconds':time.monotonic()-start,
 'qualification':'New necessary SAME-row extension. The literal phase21-four/nine implication is from accepted0d868a; no new cap witness or P196 conclusion.'}
with OUT.open('x') as f:f.write(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'}))
