from pathlib import Path
import ast, hashlib, itertools, json, time

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'phase11_low_sixth_result.json'
assert not OUT.exists(), 'This new sixth diagnostic is consumed; read the saved result.'
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_bytes()
LR=ast.literal_eval(spec.decode().split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
functions=ROOT.parent.parent/'checkpoint268/research/phase25_triple_once.py'
tree=ast.parse(functions.read_text())
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),'retained_prefix_functions','exec'))
cover0={(1,1),(2,0),(3,0),(4,0),(6,0),(6,1),(7,1),(8,1)}
cover1={(12,1),(13,0),(17,0),(17,1)}
start=time.monotonic(); evaluated=0; survivors=[]; mismatches=[]
for k,j,z,bits,k13 in itertools.product(range(2),range(4),range(19),itertools.product(range(2),repeat=3),range(2)):
    evaluated+=1
    a,b,c=bits
    fourth=10*(1-k)+(2 if j<2 else 7)
    fifth=[11,15+k,1,5+k][j]
    cut5=k if j in (0,2) else 1-k
    if (z+a)//10!=cut5: continue
    q11=[1,7,5*k,fourth,fifth,z]
    q12=step(11,q11,a)[:6]
    q13=step(12,q12,b)[:5]
    expected12=[3,14,1+9*k,5 if j<2 else 14,3 if j in (0,2) else 12]
    if q12[:5]!=expected12 or q13[:4]!=[8,6,6,8]:
        mismatches.append({'k':k,'j':j,'z':z,'bits':bits,'rows':[q11,q12,q13]})
    if (q13[4],c) not in (cover0 if k13==0 else cover1): continue
    survivors.append({'k11':k,'template':j,'sixth11':z,'suffixes11_6_12_6_13_5':bits,'k13':k13,
      'rows':{'11':q11,'12':q12,'13':q13}})
cover=sorted({(s['k11'],s['template'],s['sixth11'],s['suffixes11_6_12_6_13_5'][0],s['k13']) for s in survivors})
result={'schema':'P196_NEW_PHASE11_LOW_SIXTH_ONCE_V1','status':'COMPUTATIONAL_ONLY_PENDING_LEAN',
 'source_spec_sha256':hashlib.sha256(spec).hexdigest(),
 'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'accepted_source_templates':'666d95b060388c09786fdfe0cc786366a076fc40',
 'accepted_actual13_fifth':'bda84d64cd03d9e469a49e417d0c238fc33fa0f3',
 'evaluated':evaluated,'survivor_count':len(survivors),'prefix_mismatches':mismatches,
 'source_cover_k11_template_sixth_cut11six_k13':cover,'survivors':survivors,
 'elapsed_seconds':time.monotonic()-start,'old_query_replays':0,
 'unapplied_obstruction':'Frontier k13=0,v13=6,H13cut5=0 candidate is not yet Lean accepted; no such gate applied.',
 'scope':'New depth6 actual low11 necessity. Independent cuts11/6,12/6,13/5; not a cap witness or P196 verdict.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ('survivors','prefix_mismatches')}))
print('prefix_mismatch_count',len(mismatches))
