from pathlib import Path
from array import array
import ast,base64,hashlib,json,zlib
ROOT=Path(__file__).resolve().parent;OUT=ROOT/'phase11_zero_five_graph_projection.json'
assert not OUT.exists(), 'Read the saved projection.'
q=json.loads((ROOT/'phase11_zero_five_fourth_result.json').read_text())
old=json.loads((ROOT.parent.parent/'checkpoint255/reused_incoming_catalogue/CATALOGUE.json').read_text())
lookup={tuple(s):i for i,s in enumerate(old['states'])}
spec=(ROOT.parent.parent/'checkpoint267/research/Spec_input.lean').read_text()
LR=ast.literal_eval(spec.split('def leftRows : List (List Nat) := ',1)[1].split('\ndef leftRow ',1)[0].strip())
tree=ast.parse((ROOT.parent.parent/'checkpoint268/research/phase25_triple_once.py').read_text())
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),'retained_prefix_functions','exec'))
reaches={}
for base in [0,80,160]:
    data=json.loads((ROOT/('five_row_reachability_%03d.json'%base)).read_text())
    raw=zlib.decompress(base64.b64decode(data['payload']))
    assert hashlib.sha256(raw).hexdigest()==data['raw_sha256']
    a=array('i');a.frombytes(raw);reaches[base]=a
records=[]
for i,s in enumerate(q['survivors']):
    A,B,C,D,E=[s['rows'][str(t)] for t in range(11,16)]
    a,b,c,d,e,f=s['suffixes11to16']
    low=lambda q,t:norm(q,ll(t,(t+3)//4))[1]
    seven=[low(A,11),a,low(B,12),b,low(C,13),c,(B[3]+b)%10]
    four=4*lookup[tuple(seven)]+2*low(D,14)+d
    five=(four*10+(D[2]+d)%10)*4+2*low(E,15)+e
    records.append({'survivor':i,'n':s['n11'],'x':s['x11'],'suffixes':s['suffixes11to16'],'three_state':seven,'four_state':four,'five_state':five,'reachable_bases':[base for base,nex in reaches.items() if nex[five]!=-2]})
result={'schema':'P196_NEW_PHASE11_SAVED_FIVE_GRAPH_PROJECTION_V1','status':'COMPUTATIONAL_EVIDENCE_NOT_LEAN_ACCEPTANCE','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'classification_replays':0,'prefix_query_replays':0,'records':records}
OUT.write_text(json.dumps(result,indent=2)+'\n')
bad=[r for r in records if len(r['reachable_bases'])<3]
print(json.dumps({'records':len(records),'bad_records':len(bad),'unique_states':len({r['five_state'] for r in records}),'bad_profiles':sorted({(r['n'],r['x'],tuple(r['suffixes']),tuple(r['three_state']),r['five_state']) for r in bad})}))
