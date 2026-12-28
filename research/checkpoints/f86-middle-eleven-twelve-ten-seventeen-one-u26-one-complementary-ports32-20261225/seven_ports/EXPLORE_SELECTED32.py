from pathlib import Path
import ast,hashlib,json,time
P=Path(__file__).resolve().parent
src=Path('/workspace/scratch/audit-seventeen-one-u26-one-nine27-transitions-0001/explore_transitions.py').read_text()
node=next(x for x in ast.parse(src).body if isinstance(x,ast.FunctionDef) and x.name=='step')
scope={};exec(compile(ast.Module(body=[node],type_ignores=[]),'<retained-step-function-only>','exec'),scope)
raw=Path('/workspace/scratch/audit-complementary-nine-seven-step-0001/NEXT_PHASE_EXPLORATION.json').read_bytes();old=json.loads(raw)
selected={}
for x in old['states']:
 y=x['next31']
 if y['row'][2]==9:
  k=json.dumps(y,sort_keys=True);selected[k]=y
start=time.monotonic();states=[]
for y in selected.values():
 for z in scope['step'](y['row'],y['low_next'],y['back_next']):
  states.append({'from31':y,'next32':z})
rows={}
for p in (7,16):
 rr=[x for x in states if x['from31']['row'][1]==p]
 rows[str(p)]={'states':len(rr),'correlated_rows32':sorted(set(tuple(x['next32']['row'][1:6])+tuple(x['next32']['back_next'][2:5]) for x in rr)),'ancestor_frames32':sorted(set((x['next32']['row'][0],x['next32']['row'][1],x['next32']['row'][2],x['next32']['back_next'][0],x['next32']['low_next'][0]) for x in rr))}
r={'schema':1,'status':'EXPLORATION_ONLY_NOT_A_PROOF','input_sha256':hashlib.sha256(raw).hexdigest(),'selected_unique_states31':len(selected),'states32':len(states),'rows_by_P31':rows,'seconds':time.monotonic()-start,'finite_width_requirement':'32<V; the checked matched-successor lemma supplies this from the actual matched frame at31.','states':states}
P.joinpath('SELECTED32_EXPLORATION.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='states'}))
