from pathlib import Path
import ast, hashlib, itertools, json, time
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase17_low_fourth_result.json'
assert not OUT.exists(), 'This exact new diagnostic is consumed; read its saved output.'
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_bytes()
LR=ast.literal_eval(spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
source=ROOT.parent.parent/'checkpoint268/research/phase25_triple_once.py'
tree=ast.parse(source.read_text())
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),'retained_prefix_functions','exec'))
entry={(11,0),(13,0),(13,1),(15,1),(17,1),(18,0)}
start=time.monotonic(); evaluated=0; survivors=[]
for k,w,bits in itertools.product(range(2),range(19),itertools.product(range(2),repeat=5)):
    evaluated+=1
    a,b,c,d,e=bits
    if (w+a)//10!=k: continue
    q17=[10,7,6+2*k,w]
    q18=step(17,q17,a)[:4]
    q19=step(18,q18,b)[:4]
    if q19[:3] not in ([6,7,9],[6,7,14]) or (q19[3]+c)//10!=1: continue
    q20=step(19,q19,c)[:4]
    if q20[:3]!=[12,15,9] or (q20[3]+d)//10!=0: continue
    q21=step(20,q20,d)[:3]
    if q21[:2]!=[9,5] or (q21[2],e) not in entry: continue
    survivors.append({'k':k,'fourth17':w,'suffixes17to21':bits,
      'rows':{str(t):q for t,q in zip(range(17,22),[q17,q18,q19,q20,q21])}})
cover=sorted({(s['k'],s['fourth17'],s['suffixes17to21'][0]) for s in survivors})
result={'schema':'P196_NEW_PHASE17_LOW_FOURTH_ONCE_V1',
 'status':'COMPUTATIONAL_ONLY_PENDING_LEAN',
 'source_spec_sha256':hashlib.sha256(spec).hexdigest(),
 'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'accepted_low11_future':'8772da670dbcb01f2f906c12092eb22a4b46525d',
 'accepted_common_future':'da77014b30b87c702432050c8c9df226e897f928',
 'accepted_entry_module':'P196.W20ScalarT240.Terminal21TripleFutureActual',
 'evaluated':evaluated,'survivor_count':len(survivors),'cover_k_w_H17cut4':cover,
 'survivors':survivors,'elapsed_seconds':time.monotonic()-start,
 'old_query_replays':0,'scope':'New fourth17 necessity; five separate actual suffixes; accepted SAME Q21 Entry; no caps witness or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='survivors'}))
