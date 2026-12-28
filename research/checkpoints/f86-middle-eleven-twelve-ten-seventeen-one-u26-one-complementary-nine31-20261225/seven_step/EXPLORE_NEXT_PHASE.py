from pathlib import Path
import ast,json,hashlib,time
P=Path(__file__).resolve().parent
base=Path('/workspace/scratch/audit-seventeen-one-u26-one-nine27-transitions-0001')
source=(base/'explore_transitions.py').read_text()
node=next(x for x in ast.parse(source).body if isinstance(x,ast.FunctionDef) and x.name=='step')
scope={};exec(compile(ast.Module(body=[node],type_ignores=[]),'<existing-step-function-only>','exec'),scope)
raw=(base/'SUCCESSOR30_EXPLORATION.json').read_bytes();data=json.loads(raw)
pair=[[12,4,9,9,0,1,0],[9,9,9,9,0,1,0]]
selected=[x for x in data['next_states'] if pair in x['pairs']]
start=time.monotonic();out=[]
for row in selected:
 assert row['row30'][1:6]==[11,9,9,9,9]
 assert row['low31'][2:5]==[1,0,1] and row['back31'][2:5]==[0,1,0]
 for y in scope['step'](row['row30'],row['low31'],row['back31']):
  out.append({'from30':row,'next31':y})
rows=sorted(set(tuple(x['next31']['row'][2:6])+tuple(x['next31']['back_next'][2:5]) for x in out))
ports=sorted(set((x['next31']['row'][0],x['next31']['row'][1],x['next31']['row'][2],x['next31']['back_next'][0],x['next31']['low_next'][0]) for x in out))
r={'schema':1,'status':'EXPLORATION_ONLY_NOT_A_PROOF','input_sha256':hashlib.sha256(raw).hexdigest(),'scope':'Only the selected U28=12,U29=9 complementary-nine state. Interior31 is required; current new generic frame establishes31<V. No global realizability claim.','states30':len(selected),'states31':len(out),'rows31':rows,'ancestor_ports31':ports,'seconds':time.monotonic()-start,'states':out}
P.joinpath('NEXT_PHASE_EXPLORATION.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({k:v for k,v in r.items() if k!='states'}))
