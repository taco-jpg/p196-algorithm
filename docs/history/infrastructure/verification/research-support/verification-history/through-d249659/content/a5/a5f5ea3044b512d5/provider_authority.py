"""Literal accepted128 authority plus three actual original four-gate acceptances."""
from pathlib import Path
import importlib.util,json,re
def norm(p):
 return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
 a=C['provider_authority'];O=Path(a['base128_root']);base={}
 need(str(O)=='/workspace/library-files/p196-research-scratch-5c8c105226cc/root121-independent-three-native-v2','exact original128 authority root')
 for name,p in a['base128_files'].items():
  b=(O/p['relative_path']).read_bytes();exact(b,p);base[name]=b
 oldC=json.loads(base['config']);oldP=json.loads(base['providers']);oldM=json.loads(base['manifest'])
 need(len(oldP['providers'])==128 and len(P['providers'])==131,'exact128 plus three actual suppliers')
 for item in oldM['files']:exact((O/item['relative_path']).read_bytes(),item)
 need((W/'reference/provider128.original.py').read_bytes()==base['helper'],'literal complete128 authority helper')
 need(all(P['providers'][n]==row for n,row in oldP['providers'].items()),'all128 original provider rows literal')
 for key in ('runtime','limits','allowed_axioms','historical_boundaries'):
  need(C[key]==oldC[key],'unchanged original policy '+key)
 for n,row in oldC['retained_acceptances'].items():need(C['retained_acceptances'][n]==row,'unchanged original retained acceptance '+n)
 spec=importlib.util.spec_from_file_location('literal_verified_base128_authority',O/a['base128_files']['helper']['relative_path'])
 helper=importlib.util.module_from_spec(spec);spec.loader.exec_module(helper)
 helper.verify_provider_authority(oldC,oldP,O,R,L,K,exact,need,sha,pin)
 for name,p in a['base128_files'].items():need((O/p['relative_path']).read_bytes()==base[name],'base128 metadata unchanged '+name)
 A=W/'input/accepted_new3';idx=json.loads((A/'acceptance_index.json').read_bytes());reg=json.loads((A/'accepted.json').read_bytes());done=json.loads((A/'completion.json').read_bytes())
 exact((A/'acceptance_index.json').read_bytes(),a['actual_index']);exact((A/'accepted.json').read_bytes(),a['actual_registry']);exact((A/'completion.json').read_bytes(),a['actual_completion'])
 expected=[t['module'] for t in oldC['targets']]
 need(idx['original_session']==24775 and idx['original_collected_exit_code']==0 and idx['invocations']==1,'original24775 single collected successful invocation')
 need(idx['successful_required_actions']==12 and idx['accepted_provider_compilations']==idx['accepted_provider_replays']==0,'original three targets twelve actions with no supplier replay')
 need([t['module'] for t in idx['targets']]==done['targets']==expected and set(reg)==set(expected),'complete original registry and completion')
 need(done['status']=='SCOPED_RESEARCH_ACCEPTANCE' and done['successful_proof_actions']==12,'actual terminal completion')
 need(done['accepted_dependency_compilations']==done['accepted_dependency_replays']==0,'original completion no accepted provider execution')
 need(norm(done['accepted_registry'])==norm(a['actual_registry']) and norm(done['control_manifest'])==norm(a['base128_files']['manifest']),'completion original registry and manifest identities')
 need(set(P['providers'])==set(oldP['providers'])|set(expected),'no extra provider or pending supplier')
 spec=importlib.util.spec_from_file_location('literal_gate_axiom_parser',W/'controls/reference_gate_utility.py');gate=importlib.util.module_from_spec(spec);spec.loader.exec_module(gate)
 names=['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']
 for t,ix in zip(oldC['targets'],idx['targets']):
  n=t['module'];D=A/t['short'];body=(D/'outcome.json').read_bytes();exact(body,ix['outcome']);out=json.loads(body);r=reg[n];p=P['providers'][n]
  need(out['status']=='SCOPED_RESEARCH_ACCEPTANCE' and out['all_actions']==4 and out['module']==n,'original individual four-gate acceptance '+n)
  for key in ('source','audit','object'):
   need(norm(out[key])==norm(ix[key])==norm(p[key]),'new accepted original '+key+' '+n)
   need(r[key]==out[key],'whole original registry '+key)
  exact((D/'source.lean.txt').read_bytes(),out['source']);exact((D/'audit.lean.txt').read_bytes(),out['audit'])
  need(out['imports']==p['imports']==t['imports'],'accepted supplier full imports')
  need(out['endpoints']==t['endpoints'] and out['theorem_endpoints']==t['theorem_endpoints'] and out['definition_endpoints']==t['definition_endpoints'],'original complete public contract')
  need(out['full_theorem_assertions']==t['full_theorem_assertions'] and out['definition_signatures']==t['definition_signatures'] and out['axiom_endpoint_count']==len(t['endpoints']),'original full theorem and predicate totals')
  for outkey,filekey in [('contract','config'),('input_closure','providers'),('control_manifest','manifest'),('runner','runner'),('runtime_readiness','runtime_readiness')]:
   need(norm(out[outkey])==norm(a['base128_files'][filekey]),'original retained '+outkey)
  need(out['runtime']==C['runtime'] and out['accepted_dependency_compilation'] is False and out['accepted_dependency_replay'] is False,'original runtime and no supplier replay')
  need(out['axioms']==r['axioms']==ix['axioms'] and r['outcome']==str(O/'stage/attempts'/n.rsplit('.',1)[1]/'attempt01/outcome.json'),'whole original outcome and axiom join')
  need([x['name'] for x in out['actions']]==names,'four literal original action names')
  sourcepath=out['source']['path'];ram=str(Path(out['object']['path']).parents[3]);original_attempt=Path(r['outcome']).parent
  expected_commands=[
   [str(L),'-j1','-DwarningAsError=true','-o',out['object']['path'],ram+'/sources/'+n.replace('.','/')+'.lean'],
   [str(K),n],
   [str(L),'-j1','-DwarningAsError=true',str(original_attempt/'ImportedAudit.lean')],
   [str(L),'-j1','-DwarningAsError=true',str(original_attempt/'selected_audit.lean')]]
  for i,(action,cmd) in enumerate(zip(out['actions'],expected_commands)):
   need(json.loads((D/(action['name']+'.json')).read_bytes())==action,'whole original action record')
   need(action['status']=='passed' and action['exit_code']==0 and action['wall_timeout'] is False,'original required action passed')
   need(action['command']==cmd and action['cpu_affinity']==[7] and action['LEAN_PATH']==ram+'/lib' and action['cwd']==ram+'/sources','exact original command and location')
   need(action['cpu_limit_seconds']==action['wall_limit_seconds']==1200 and action['address_space_limit_bytes']==8589934592 and action['LEAN_NUM_THREADS']=='1','unchanged original action limits')
   log=D/(action['name']+'.log');need(sha(log)==action['log_sha256'],'whole original action log')
   if i in (0,2,3):need(gate.audit_axioms(log.read_text(),t['endpoints'])==out['axioms'],'complete original printed axiom records')
  for ep in t['definition_endpoints']:need(out['axioms'][ep]==[],'accepted predicate is axiom free')
  need(C['retained_acceptances'][n]['recorded_actions']==4 and C['retained_acceptances'][n]['original_session']==24775,'additive retained original authority')
 joins=json.loads((W/'input/pending_parent_acceptance_joins.json').read_bytes());need(joins['frozen_plans_modified'] is False and joins['native_actions']==0,'explicit additive source-plan join only')
 need(len(joins['actual_parent_joins'])==7 and len(joins['earlier_target_joins'])==3,'seven now accepted and three earlier-target frozen joins')
 current={t['module']:t for t in C['targets']};seen=set(P['providers']);actualrows=[];earlierrows=[]
 for target in C['targets']:
  plan=json.loads((W/target['source_plan_path']).read_bytes());exact((W/target['source_plan_path']).read_bytes(),target['plan'])
  for n,row in plan['providers'].items():
   if n in oldP['providers']:
    need(row==oldP['providers'][n],'whole frozen original128 row')
   elif n in expected:
    need(row['object'] is None and row['verification_status']=='SOURCE_ONLY_UNCOMPILED','frozen external supplier pending label preserved')
    for key in ('source','audit'):need(norm(row[key])==norm(P['providers'][n][key]),'frozen source/audit equals actual accepted bytes')
    need(row['imports']==P['providers'][n]['imports'],'frozen actual supplier imports')
    actualrows.append(dict(consumer=target['short'],module=n,frozen_provider_record=row,selected_provider_record=P['providers'][n]))
   else:
    need(n in seen and n in current and row['object'] is None,'only an earlier fixed target is pending')
    for key in ('source','audit'):need(norm(row[key])==norm(current[n][key]),'earlier target selected '+key)
    need(row['imports']==current[n]['imports'],'earlier target literal imports')
    earlierrows.append(dict(consumer=target['short'],module=n,frozen_provider_record=row,selected_target=current[n]['short'],activation='ONLY_AFTER_EARLIER_TARGET_ALL_FOUR_ACTUAL_GATES'))
  seen.add(target['module'])
 need(joins['actual_parent_joins']==actualrows and joins['earlier_target_joins']==earlierrows,'entire additive join ledger')
 need(C['accepted_proof_replays']==0,'accepted supplier proofs never replayed')
