from pathlib import Path
import ast, hashlib, itertools, json, time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase13_low_fifth_result.json'
assert not OUT.exists(), 'This exact new diagnostic is consumed; read its saved output.'
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_bytes()
LR=ast.literal_eval(spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
source=ROOT.parent.parent/'checkpoint268/research/phase25_triple_once.py'
tree=ast.parse(source.read_text())
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),'retained_prefix_functions','exec'))
cover0={(3,1),(4,0),(8,0),(8,1),(9,0)}
cover1={(11,0),(11,1),(12,0),(12,1),(15,1),(16,0),(16,1),(17,0)}
start=time.monotonic(); evaluated=0; survivors=[]
for k,v,bits in itertools.product(range(2),range(19),itertools.product(range(2),repeat=5)):
    evaluated+=1
    a,b,c,d,e=bits
    if (v+a)//10!=k: continue
    q13=[8,6,6,8,v]
    q14=step(13,q13,a)[:5]
    q15=step(14,q14,b)[:5]
    if (q15[4]+c)//10!=1: continue
    q16=step(15,q15,c)[:5]
    q17=step(16,q16,d)[:4]
    if (q17[3],e) not in (cover0 if k==0 else cover1): continue
    survivors.append({'k':k,'fifth13':v,'suffixes13to17':bits,
      'rows':{str(t):q for t,q in zip(range(13,18),[q13,q14,q15,q16,q17])}})
cover=sorted({(s['k'],s['fifth13'],s['suffixes13to17'][0]) for s in survivors})
result={'schema':'P196_NEW_PHASE13_LOW_FIFTH_ONCE_V1','status':'COMPUTATIONAL_ONLY_PENDING_LEAN',
 'source_spec_sha256':hashlib.sha256(spec).hexdigest(),
 'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'accepted_fixed13_source':'666d95b060388c09786fdfe0cc786366a076fc40',
 'accepted_fourth17_source':'e0f5ee5419f289cff21ae63db2f1e22a4f583706',
 'evaluated':evaluated,'survivor_count':len(survivors),'cover_k_v_H13cut5':cover,
 'survivors':survivors,'elapsed_seconds':time.monotonic()-start,
 'unapplied_obstruction':'Frontier ea0f low-dead-end remains native-pending; no such gate applied.',
 'old_query_replays':0,'scope':'New fifth13 necessity, five separate actual suffixes, SAME accepted FourthCover17; not a caps witness or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'}))
