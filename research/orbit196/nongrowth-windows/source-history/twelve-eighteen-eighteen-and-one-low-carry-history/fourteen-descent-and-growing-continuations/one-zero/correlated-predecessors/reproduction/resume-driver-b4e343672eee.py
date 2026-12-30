#!/usr/bin/env python3
"""Complete the unchanged strict object after the one-library checker requirement."""
from pathlib import Path
import importlib.util,json,sys,hashlib
BASE=Path('/workspace/scratch/2fda1e9ac317/construction-outer-one-zero001').resolve()
sys.argv=[str(BASE/'run_fresh.py'),'gate003','P196.Actual196TwoFourteenOuterOneZeroCorrelation']
spec=importlib.util.spec_from_file_location('fresh',BASE/'run_fresh.py')
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
def main():
 prior_path=BASE/'gate002/result.json';prior=json.loads(prior_path.read_text())
 assert prior['status']=='FAILED_REPLAY' and prior['stages'][0]['status']=='passed'
 assert prior['stages'][1]['log_pin']['blob']=='028a7980abc041b226281877216b4ce9a3f6f2ab'
 assert g.pin(Path(prior['stages'][1]['log']).read_bytes())==prior['stages'][1]['log_pin']
 for r in (g.COMPILER,g.CHECKER):assert hashlib.sha256(Path(r['path']).read_bytes()).hexdigest()==r['sha256']
 original_plan=json.loads((BASE/'gate002/plan.json').read_text())
 snapshot={}
 for p,v in original_plan['input_objects'].items():
  src=Path(p);assert g.pin(src.read_bytes())==v;snapshot[p]=v
  rel=src.relative_to(g.PLIB);dest=g.LIB/rel;dest.parent.mkdir(parents=True,exist_ok=True)
  if dest.exists():assert g.pin(dest.read_bytes())==v
  else:dest.write_bytes(src.read_bytes());dest.chmod(0o444)
  snapshot[str(dest)]=v
 source=g.SOURCES/(g.MODULE.replace('.','/')+'.lean')
 obj=g.LIB/(g.MODULE.replace('.','/')+'.olean')
 assert g.pin(source.read_bytes())==prior['source'] and g.pin(obj.read_bytes())==prior['object']
 assert g.axioms(Path(prior['stages'][0]['log']),prior['endpoints'])==prior['build_axioms']
 g.RUN.mkdir()
 state={'schema':'p196.construction.outer-one-zero.same-object-replay-completion.v1','status':'RUNNING','module':g.MODULE,'source':prior['source'],'object':prior['object'],'prior_gate':g.pin(prior_path.read_bytes()),'reused_strict':prior['stages'][0],'compiler':g.COMPILER,'checker':g.CHECKER,'limits':g.LIMIT,'allowed_axioms':g.ALLOWED,'driver':g.pin(Path(__file__).read_bytes()),'stage_driver':g.pin((BASE/'run_fresh.py').read_bytes()),'parent_copies':123,'new_strict_builds':0,'parent_rebuilds':0,'prior_parent_replays':0,'driver_correction':'Exact copies of all 123 readonly parent objects in the one LEAN_PATH directory required by the checker; unchanged strict target reused.','endpoints':prior['endpoints'],'build_axioms':prior['build_axioms'],'stages':[],'proof_invocations':0,'actual196_resolved':False}
 g.save('result.json',state)
 s=g.stage('official-replay',[g.CHECKER['path'],g.MODULE])
 state['stages'].append(s);state['proof_invocations']+=1;g.save('result.json',state)
 if s['status']!='passed':state['status']='FAILED_REPLAY';g.save('result.json',state);return
 audit=g.RUN/'ImportedAudit.lean';audit.write_text('import '+g.MODULE+'\n'+''.join('#print axioms '+n+'\n' for n in prior['endpoints']));audit.chmod(0o444)
 s=g.stage('imported-audit',[g.COMPILER['path'],'-j1','-DwarningAsError=true',str(audit)])
 state['stages'].append(s);state['proof_invocations']+=1;g.save('result.json',state)
 if s['status']!='passed':state['status']='FAILED_AUDIT';g.save('result.json',state);return
 state['imported_axioms']=g.axioms(Path(s['log']),prior['endpoints'])
 assert state['imported_axioms']==prior['build_axioms']
 for p,v in snapshot.items():assert g.pin(Path(p).read_bytes())==v
 assert g.pin(source.read_bytes())==prior['source'] and g.pin(obj.read_bytes())==prior['object']
 state.update(status='PASSED',input_objects_unchanged=True,same_object_unchanged=True,audited_public_theorems=len(prior['endpoints']))
 g.save('result.json',state);print(json.dumps({'status':'PASSED','endpoints':len(prior['endpoints']),'source':prior['source'],'object':prior['object']}),flush=True)
if __name__=='__main__':main()
