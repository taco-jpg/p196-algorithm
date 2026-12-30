"""Project one existing saved-edge subgraph; no recurrence/model is implemented."""
from pathlib import Path
import json,hashlib
R=Path('/workspace/scratch/494839441414');W=Path(__file__).parent
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,d):
 s=json.dumps(d,ensure_ascii=False,indent=2)+'\n';(W/n).write_text(s);return pin(s)
path=R/'frontier_third_column_preparation/inputs/flat.json';raw=path.read_bytes();d=json.loads(raw)
stages={s['phase']:s for s in d['source_stages']}
seed=[14,3,18,1,4,7,12,15,7,18,3,0]
assert stages[24]['states'][707]==seed
selected={707};levels=[{'phase':24,'source_indices':[707],'rows':[seed],'incoming_edges':[]}]
checks=2
for phase in range(25,46):
 edges=[{'saved_edge_index':j,'source':e[0],'carry':e[1],'target':e[2]}for j,e in enumerate(stages[phase]['edges'])if e[0]in selected]
 targets=sorted({e['target']for e in edges});source_order=levels[-1]['source_indices'];source_map={v:i for i,v in enumerate(source_order)};target_map={v:i for i,v in enumerate(targets)}
 for e in edges:
  assert e['carry'] in [0,1] and e['source']in selected and 0<=e['target']<len(stages[phase]['states']);checks+=3
  e['selected_source']=source_map[e['source']];e['selected_target']=target_map[e['target']]
 levels.append({'phase':phase,'source_indices':targets,'rows':[stages[phase]['states'][i]for i in targets],'incoming_edges':edges})
 selected=set(targets)
assert not selected and len(levels)==22
counts={'rows':sum(len(x['rows'])for x in levels),'edges':sum(len(x['incoming_edges'])for x in levels),'first_empty_phase':45,'phase_counts':[[x['phase'],len(x['rows'])]for x in levels]}
join=save('SAVED_BRANCH.json',{'schema':'p196-selected220-missing-code-phase24-saved-branch-v1','status':'EXACT_SAVED_EDGE_SELECTION_NOT_YET_A_LEAN_CERTIFICATE','parent':pin(raw),'parent_file':str(path),'parent_schema':d['schema'],'parent_scope':d['scope'],'seed_phase':24,'seed_saved_index':707,'seed':seed,'levels':levels,'counts':counts,'checks':checks,'transition_evaluations':0,'incoming_enumerations':0,'native_calls':0,'qualification':'Selection copies all outgoing saved edges from the chosen nodes. A finite Lean implication for both carry values at every row is still required; no absence is treated as a proof. Only phases24..45 are consumed, with their existing actual head/phase27/phase36/global45 guards.'})
early=[]
for root_index in [1240,1406,1415]:
 for j,e in enumerate(stages[23]['edges']):
  if e[0]!=root_index:continue
  follow=[{'edge_index':k,'edge':f,'row24':stages[24]['states'][f[2]]}for k,f in enumerate(stages[24]['edges'])if f[0]==e[2]]
  early.append({'row22_index':root_index,'row22':stages[22]['states'][root_index],'edge22_index':j,'edge22':e,'row23':stages[23]['states'][e[2]],'edges23':follow})
obligations=save('ACTUAL_CODE_OBLIGATIONS.json',{'schema':'p196-selected220-missing-code-proof-obligations-v1','source_context_cover':'3c451fdef3163325aad6924fe50efe830b859669','selected_branch':join,'source_parent':pin(raw),'early_saved_edges':early,'cases':[{'preimage':165,'missing':'c23=1, either c22, either c24','required_proof':'Actual phase22 and23 prefix equations give the phase24 seed707, then a complete24..45 guarded certificate gives False.'},{'preimage':164,'missing':'c22=c23=0','required_proof':'Existing ClockOneBoundaryCompatibility at phase22, last9 and low22=1.'},{'preimage':164,'missing':'c22=c23=1','required_proof':'Existing ClockZeroThreeRowBoundaryCompatibility at phase21, low21=0,c21=1,low22=1,last22=9.'},{'preimage':166,'missing':'c22=c23=0','required_proof':'Existing ClockOneBoundaryCompatibility at phase22, last9 and low22=1.'},{'preimage':166,'missing':'c22=c23=1','required_proof':'The same actual phase24 seed707 and24..45 guarded certificate.'}],'counts':{'direct_clock_one_or_three_row_codes':6,'seed707_codes':6,'all_missing_codes':12},'all_rows_and_carries_must_be_actual':True,'formal_status':'PROOF_SCHEME_SOURCE_PENDING','root_exclusion_claimed':False})
boundary=save('BOUNDARY.json',{'schema':'p196-selected220-saved-branch-projection-boundary-v1','mode':'NO_MODEL_READ_ONLY_SAVED_EDGE_JOIN','input':pin(raw),'input_field':'source_stages','selection':'phase24 source index707 and every retained outgoing saved edge through45','output':join,'actual_obligations':obligations,'counts':counts,'does_not_call_transition_or_search':True,'independent_source_peer_required':True})
files=[{'path':p.name,**pin(p.read_bytes())}for p in sorted(W.iterdir())if p.is_file()and p.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']]
index=save('INDEX.json',{'files':files})
handoff=save('HANDOFF.json',{'status':'SAVED_ONLY_PREPARATION_NO_NATIVE_OR_NEW_MODEL','selection':join,'obligations':obligations,'boundary':boundary,'index':index,'counts':counts})
print(json.dumps({'selection':join,'obligations':obligations,'boundary':boundary,'index':index,'handoff':handoff,'counts':counts},indent=2))
