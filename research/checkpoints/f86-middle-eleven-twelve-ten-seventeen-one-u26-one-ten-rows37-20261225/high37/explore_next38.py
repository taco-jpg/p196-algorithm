from pathlib import Path
import ast,hashlib,json,time
P=Path(__file__).resolve().parent
supplier=Path('/workspace/scratch/audit-seventeen-one-u26-one-nine27-transitions-0001/explore_transitions.py')
text=supplier.read_text();node=next(n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef) and n.name=='step')
scope={};exec(compile(ast.Module(body=[node],type_ignores=[]),'<retained-transition-function>','exec'),scope)
src=Path('/workspace/scratch/audit-u26-one-nine-zero-frame34-components-0001/EXPLORATORY_ZERO_FRAME36.json').read_bytes();old=json.loads(src)
selected=[x['next36'] for x in old['states'] if x['from35']['row'][2]==9 and x['from35']['row'][5]==0 and x['next36']['row'][5]==1]
unique={json.dumps(x,sort_keys=True):x for x in selected};start=time.monotonic();states=[];by={}
for x in unique.values():
 for y in scope['step'](x['row'],x['low_next'],x['back_next']):
  key=tuple(y['row'][1:6])+tuple(y['back_next'][2:5])
  z=list(scope['step'](y['row'],y['low_next'],y['back_next']))
  row=by.setdefault(key,{'states37':0,'states38':0,'rows38':set()});row['states37']+=1;row['states38']+=len(z)
  row['rows38'].update(tuple(q['row'][1:6])+tuple(q['back_next'][2:5]) for q in z)
  states.append({'from36':x,'next37':y,'next38':z})
out={'schema':1,'status':'EXPLORATION_ONLY_NOT_A_PROOF','input_sha256':hashlib.sha256(src).hexdigest(),'step_source_sha256':hashlib.sha256(text.encode()).hexdigest(),'unique_selected36':len(unique),'width':'38<V is provided by the new checked actual column37 theorem.','rows_by37':[{'row37':list(k),**{n:v for n,v in x.items() if n!='rows38'},'rows38':[list(v) for v in sorted(x['rows38'])]} for k,x in sorted(by.items())],'seconds':time.monotonic()-start,'states':states}
(P/'NEXT38_EXPLORATION.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='states'}))
