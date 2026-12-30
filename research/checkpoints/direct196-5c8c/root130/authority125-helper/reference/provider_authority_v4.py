"""Retain original132 metadata, select its minimal131 subset, add actual Selected."""
from pathlib import Path
from contextlib import contextmanager
import importlib,importlib.util,json,sys

SELECTED='P196.Direct196Overflow.BSixEightSevenSelectedGrowing'
UNUSED='P196.Direct196Overflow.BFifteenTwoFourteenFourthBound'
SATURATED='P196.Direct196Overflow.BSixEightSevenFifteenHistory'

def norm(p):
 return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))

@contextmanager
def historical_modules(O):
 names=('provider_authority','source_peer','source_alpha','source_repair','scope_authority')
 saved={n:sys.modules.get(n) for n in names};oldpath=list(sys.path)
 try:
  for n in names:sys.modules.pop(n,None)
  sys.path.insert(0,str(O/'controls'))
  yield
 finally:
  sys.path[:]=oldpath
  for n in names:
   sys.modules.pop(n,None)
   if saved[n] is not None:sys.modules[n]=saved[n]

def inherited_context(C,W,exact,need):
 a=C['inherited132'];O=Path(a['root'])
 need(str(O)=='/workspace/library-files/p196-research-scratch-5c8c105226cc/root125-next687-remaining-three-native-v3','immutable original18673 context')
 need(a['files']['manifest']['git_blob']=='391ca76c96bc087e24ea4255797714056156f903','original v3 manifest identity')
 data={}
 for k,p in a['files'].items():
  b=(O/p['relative_path']).read_bytes();exact(b,p);data[k]=b
 M=json.loads(data['manifest'])
 for p in M['files']:exact((O/p['relative_path']).read_bytes(),p)
 return O,json.loads(data['config']),json.loads(data['providers'])

def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
 O,oldC,oldP=inherited_context(C,W,exact,need)
 need(len(oldP['providers'])==132 and len(P['providers'])==132,'same bounded provider count')
 need(set(P['providers'])==(set(oldP['providers'])-{UNUSED})|{SELECTED},'exact minimal131 plus actual Selected')
 for n,p in oldP['providers'].items():
  if n!=UNUSED:need(P['providers'][n]==p,'literal retained whole provider row '+n)
 need(UNUSED not in P['providers'] and SATURATED not in P['providers'],'unused15214 and unaccepted target excluded')
 for k in ('runtime','limits','allowed_axioms','historical_boundaries'):
  need(C[k]==oldC[k],'original authority policy '+k)
 for p in C['current_recovery']['files'].values():exact(Path(p['path']).read_bytes(),p)
 runtime=json.loads(Path(C['current_recovery']['files']['runtime']['path']).read_bytes())
 ready=json.loads(Path(C['current_recovery']['files']['readiness']['path']).read_bytes())
 need(runtime['status']=='EXACT_4617_OFFICIAL_ENTRIES_AND_ORIGINAL_CHECKER' and runtime['verified_entries']==4617 and runtime['native_actions']==0,'actual replacement-host runtime restoration retained')
 need(ready['status']=='PASS_NO_NATIVE' and ready['passed']==11949 and ready['failed']==0 and ready['native_actions']==0,'actual fresh v3 readiness retained separately from frozen historical receipt')
 expected_retained={n:p for n,p in oldC['retained_acceptances'].items() if n!=UNUSED}
 for n,p in expected_retained.items():need(C['retained_acceptances'][n]==p,'literal retained acceptance '+n)
 need(set(C['retained_acceptances'])==set(expected_retained)|{SELECTED},'selected retained acceptance set')
 # The original executable metadata verifier is imported unchanged. This call
 # executes no compiler/checker and does not stage the unused15214 binary.
 with historical_modules(O):
  old=importlib.import_module('provider_authority')
  old.verify_provider_authority(oldC,oldP,O,Path(oldC['ram_stage']),L,K,exact,need,sha,pin)
 A=W/'input/accepted_selected';a=C['accepted_selected']
 for rel,p in a['files'].items():exact((A/rel).read_bytes(),p)
 out=json.loads((A/'selected/attempt/outcome.json').read_bytes())
 idx=json.loads((A/'acceptance_index.json').read_bytes())
 reg=json.loads((A/'batch/accepted.json').read_bytes())
 terminal=json.loads((A/'invocation/native_terminal.json').read_bytes())
 need(terminal['original_session']==18673 and terminal['exit_code']==1 and terminal['reinvoked'] is False,'one original18673 terminal invocation')
 need(idx['status']=='PARTIAL_NATIVE_RESULT_PRESERVED' and idx['original_session']==18673 and idx['original_collected_exit_code']==1 and idx['invocations']==1,'actual partial-batch index')
 need(idx['accepted_targets']==oldC['fixed_order'][:2] and set(reg)==set(idx['accepted_targets']) and idx['successful_required_actions']==8,'exact two actual accepted targets')
 need(idx['completion'] is None and idx['failure']['module']==SATURATED and idx['failure']['accepted_object'] is None,'failed saturated and absent batch completion retained')
 need([r['status'] for r in idx['targets']]==['SCOPED_RESEARCH_ACCEPTANCE','SCOPED_RESEARCH_ACCEPTANCE','FAILED_PRESERVED'],'whole original target statuses')
 t=oldC['targets'][0];p=P['providers'][SELECTED];r=reg[SELECTED]
 need(out['module']==SELECTED and out['status']=='SCOPED_RESEARCH_ACCEPTANCE' and out['all_actions']==4,'actual Selected acceptance')
 for key in ('source','audit','object'):
  need(norm(out[key])==norm(idx['targets'][0][key])==norm(p[key]) and out[key]==r[key],'whole Selected '+key+' join')
 for key in ('source','audit'):need(norm(out[key])==norm(t[key]),'original selected target '+key)
 need(out['source']['git_blob']=='ff40e34ac001152890949641a9828b258d73bce7' and out['object']['git_blob']=='55817e34b1f6f01bc6405283969d4dac947bcb81','exact original Selected source/object')
 need(out['imports']==p['imports']==t['imports'] and out['endpoints']==t['endpoints'],'complete Selected API/import contract')
 need(out['theorem_endpoints']==t['theorem_endpoints'] and out['definition_endpoints']==t['definition_endpoints'],'Selected theorem/predicate inventories')
 need(out['full_theorem_assertions']==out['definition_signatures']==1 and out['axiom_endpoint_count']==2,'full1 and one predicate')
 for key,filekey in [('contract','config'),('input_closure','providers'),('control_manifest','manifest'),('runner','runner'),('runtime_readiness','runtime_readiness')]:
  need(norm(out[key])==norm(C['inherited132']['files'][filekey]),'actual original Selected control '+key)
 need(out['runtime']==C['runtime'] and out['accepted_dependency_compilation'] is False and out['accepted_dependency_replay'] is False,'literal runtime and no provider-native action')
 need(out['axioms']==r['axioms']==idx['targets'][0]['axioms'],'whole Selected axiom join')
 attempt=O/'stage/attempts/BSixEightSevenSelectedGrowing/attempt01';ram=oldC['ram_stage']
 need(r['outcome']==str(attempt/'outcome.json'),'actual Selected outcome path retained')
 names=['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']
 commands=[[str(L),'-j1','-DwarningAsError=true','-o',out['object']['path'],ram+'/sources/'+SELECTED.replace('.','/')+'.lean'],[str(K),SELECTED],[str(L),'-j1','-DwarningAsError=true',str(attempt/'ImportedAudit.lean')],[str(L),'-j1','-DwarningAsError=true',str(attempt/'selected_audit.lean')]]
 need([x['name'] for x in out['actions']]==names,'four original Selected gate names')
 spec=importlib.util.spec_from_file_location('selected_actual_axiom_parser',W/'controls/reference_gate_utility.py');gate=importlib.util.module_from_spec(spec);spec.loader.exec_module(gate)
 for i,(action,cmd) in enumerate(zip(out['actions'],commands)):
  D=A/'selected/attempt';need(json.loads((D/(action['name']+'.json')).read_bytes())==action,'whole actual Selected action JSON')
  need(action['status']=='passed' and action['exit_code']==0 and not action['wall_timeout'],'actual Selected gate passed')
  need(action['command']==cmd and action['cwd']==ram+'/sources' and action['LEAN_PATH']==ram+'/lib' and action['cpu_affinity']==[7],'original Selected command/context/CPU')
  need(action['cpu_limit_seconds']==action['wall_limit_seconds']==1200 and action['address_space_limit_bytes']==8589934592 and action['LEAN_NUM_THREADS']=='1','original Selected resource limits')
  log=D/(action['name']+'.log');need(sha(log)==action['log_sha256'],'whole actual Selected gate log')
  if i in (0,2,3):need(gate.audit_axioms(log.read_text(),t['endpoints'])==out['axioms'],'Selected full printed axiom contract')
 for ep in t['definition_endpoints']:need(out['axioms'][ep]==[],'Selected predicate axiom-free')
 authority=dict(kind='ORIGINAL_FOUR_GATE_ACCEPTANCE_IN_PARTIAL_BATCH',original_session=18673,outcome=a['files']['selected/attempt/outcome.json'],registry=a['files']['batch/accepted.json'],completion=None,manifest=norm(C['inherited132']['files']['manifest']),historical_qualifications_unchanged=True,accepted_provider_compilations=0,accepted_provider_replays=0)
 need(p==dict(module=SELECTED,imports=t['imports'],source=out['source'],audit=out['audit'],object=out['object'],verification_status='SCOPED_RESEARCH_ACCEPTANCE',authority=authority),'whole additive Selected provider row')
 retained=C['retained_acceptances'][SELECTED]
 need(retained['original_session']==18673 and retained['recorded_actions']==4 and retained['completion'] is None,'retained Selected partial-batch qualification')
 for key in ('source','audit','object'):need(norm(retained[key])==norm(out[key]),'retained Selected '+key)
 joins=json.loads((W/'input/current_pending_parent_acceptance_joins.json').read_bytes())
 oldjoins=json.loads((O/'input/current_pending_parent_acceptance_joins.json').read_bytes())
 historical=[x for x in oldjoins['actual_parent_joins'] if x['consumer']=='saturated']
 earlier=[x for x in oldjoins['earlier_target_joins'] if x['consumer']=='saturated']
 need(len(earlier)==1 and earlier[0]['module']==SELECTED,'only original pending Selected target join')
 need(joins['frozen_plans_modified'] is False and joins['historical_actual_parent_joins']==historical and joins['original_earlier_target_join']==earlier[0],'all original pending-plan joins retained literally')
 need(joins['resolved_selected_provider']==p and joins['selected_acceptance']==retained and joins['source_delta_peer']=='565e11a4daf98286c6c02e597d9620fe2ea7adeb','additive actual Selected plus new proof-only delta')
 need(C['accepted_proof_replays']==0 and C['fixed_order']==[SATURATED] and SELECTED not in C['fixed_order'],'only unaccepted Saturated executes')
