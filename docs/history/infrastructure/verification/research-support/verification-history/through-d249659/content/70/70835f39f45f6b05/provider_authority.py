"""Literal original131 authority plus the actual generic15915 four-gate result."""
from pathlib import Path
import importlib.util,json

GENERIC='P196.Direct196Overflow.BOneFiveNineFifteenReturn'
def norm(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def load(path,name):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def original_context(C,W,exact,need):
 a=C['prior131_authority'];O=Path(a['root']);data={}
 need(str(O)=='/workspace/library-files/p196-research-scratch-5c8c105226cc/root125-next687-four-native-retry-v2','exact original51536 context')
 for k,p in a['files'].items():
  b=(O/p['relative_path']).read_bytes();exact(b,p);data[k]=b
 need(a['files']['manifest']['git_blob']=='fe76b50eedb971c697200213d9bb19f0296bd86e','original frozen v2 manifest')
 M=json.loads(data['manifest'])
 for p in M['files']:exact((O/p['relative_path']).read_bytes(),p)
 need((W/'controls/source_repair.py').read_bytes()==data['source_repair'],'literal prior generic repair verifier')
 return O,json.loads(data['config']),json.loads(data['providers']),M

def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
 O,oldC,oldP,M=original_context(C,W,exact,need)
 need(len(oldP['providers'])==131 and len(P['providers'])==132 and set(P['providers'])==set(oldP['providers'])|{GENERIC},'exact131 plus one actual generic supplier')
 need(all(P['providers'][n]==p for n,p in oldP['providers'].items()),'all original131 whole provider rows literal')
 for k in ('runtime','limits','allowed_axioms','historical_boundaries'):
  need(C[k]==oldC[k],'original authority policy '+k)
 for n,p in oldC['retained_acceptances'].items():need(C['retained_acceptances'][n]==p,'original six retained acceptances literal')
 load(O/'controls/provider_authority.py','original_v2_provider_authority').verify_provider_authority(oldC,oldP,O,R,L,K,exact,need,sha,pin)
 from source_alpha import verify_alpha_peers
 verify_alpha_peers(C,W,exact,need)
 A=W/'input/accepted_generic';a=C['accepted_generic'];files=a['files']
 for rel,p in files.items():exact((A/rel).read_bytes(),p)
 out=json.loads((A/'generic15915/attempt/outcome.json').read_bytes())
 idx=json.loads((A/'acceptance_index.json').read_bytes());reg=json.loads((A/'batch/accepted.json').read_bytes())
 fm=json.loads((A/'remote_map.json').read_bytes());t=oldC['targets'][0];p=P['providers'][GENERIC];r=reg[GENERIC]
 need(out['status']=='SCOPED_RESEARCH_ACCEPTANCE' and out['module']==GENERIC and out['all_actions']==4,'actual original generic acceptance')
 need(idx['original_session']==51536 and idx['original_collected_exit_code']==1 and idx['invocations']==1,'original partial-batch invocation collected')
 need(idx['status']=='PARTIAL_NATIVE_RESULT_PRESERVED' and idx['accepted_targets']==[GENERIC] and set(reg)=={GENERIC} and idx['successful_required_actions']==4,'exact one accepted target in original partial batch')
 need(idx['completion'] is None and fm['completion'] is None and fm['failed_targets']==['P196.Direct196Overflow.BSixEightSevenSelectedGrowing'] and len(fm['not_run_targets'])==2,'no original full-batch completion or later acceptance imputed')
 need([x['status'] for x in idx['targets']]==['SCOPED_RESEARCH_ACCEPTANCE','FAILED_PRESERVED','NOT_RUN_NO_ATTEMPT','NOT_RUN_NO_ATTEMPT'],'literal original target statuses')
 for key in ('source','audit','object'):
  need(norm(out[key])==norm(idx['targets'][0][key])==norm(p[key]) and out[key]==r[key],'original accepted '+key+' binding')
 for key in ('source','audit'):need(norm(out[key])==norm(t[key]),'original accepted target '+key)
 need(out['source']['git_blob']=='d83a50ccb5999647363575300ba2e90314354fa0' and out['object']['git_blob']=='e730f80d98ead016b0e45b3c504b04552dbf6828','selected actual source/object identities')
 need(out['imports']==p['imports']==t['imports'] and out['endpoints']==t['endpoints'] and out['theorem_endpoints']==t['theorem_endpoints'] and out['definition_endpoints']==t['definition_endpoints'],'actual complete generic API')
 need(out['full_theorem_assertions']==out['definition_signatures']==1 and out['axiom_endpoint_count']==2,'one accepted theorem and one predicate')
 for key,filekey in [('contract','config'),('input_closure','providers'),('control_manifest','manifest'),('runner','runner'),('runtime_readiness','runtime_readiness')]:
  need(norm(out[key])==norm(C['prior131_authority']['files'][filekey]),'actual original control '+key)
 need(out['runtime']==C['runtime'] and out['accepted_dependency_compilation'] is False and out['accepted_dependency_replay'] is False,'runtime and original no accepted provider action')
 need(out['axioms']==r['axioms']==idx['targets'][0]['axioms'] and r['outcome']==str(O/'stage/attempts/BOneFiveNineFifteenReturn/attempt01/outcome.json'),'whole actual registry and axiom join')
 original_attempt=Path(r['outcome']).parent;ram=oldC['ram_stage'];names=['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']
 commands=[
  [str(L),'-j1','-DwarningAsError=true','-o',out['object']['path'],ram+'/sources/'+GENERIC.replace('.','/')+'.lean'],
  [str(K),GENERIC],
  [str(L),'-j1','-DwarningAsError=true',str(original_attempt/'ImportedAudit.lean')],
  [str(L),'-j1','-DwarningAsError=true',str(original_attempt/'selected_audit.lean')]]
 need([x['name'] for x in out['actions']]==names,'four original literal gate names')
 gate=load(W/'controls/reference_gate_utility.py','generic_actual_axiom_parser')
 for i,(action,cmd) in enumerate(zip(out['actions'],commands)):
  D=A/'generic15915/attempt';need(json.loads((D/(action['name']+'.json')).read_bytes())==action,'whole actual action JSON')
  need(action['status']=='passed' and action['exit_code']==0 and not action['wall_timeout'],'actual original action passed')
  need(action['command']==cmd and action['cwd']==ram+'/sources' and action['LEAN_PATH']==ram+'/lib' and action['cpu_affinity']==[7],'actual command, context and CPU7')
  need(action['cpu_limit_seconds']==action['wall_limit_seconds']==1200 and action['address_space_limit_bytes']==8589934592 and action['LEAN_NUM_THREADS']=='1','actual original four gate resource limits')
  log=D/(action['name']+'.log');need(sha(log)==action['log_sha256'],'whole actual gate log')
  if i in (0,2,3):need(gate.audit_axioms(log.read_text(),t['endpoints'])==out['axioms'],'actual full printed axiom contract')
 for ep in t['definition_endpoints']:need(out['axioms'][ep]==[],'accepted generic predicate axiom-free')
 authority=dict(kind='ORIGINAL_FOUR_GATE_ACCEPTANCE_IN_PARTIAL_BATCH',original_session=51536,outcome=files['generic15915/attempt/outcome.json'],registry=files['batch/accepted.json'],completion=None,manifest=norm(C['prior131_authority']['files']['manifest']),historical_qualifications_unchanged=True,accepted_provider_compilations=0,accepted_provider_replays=0)
 expected=dict(module=GENERIC,imports=t['imports'],source=out['source'],audit=out['audit'],object=out['object'],verification_status='SCOPED_RESEARCH_ACCEPTANCE',authority=authority)
 need(p==expected,'whole additive132nd supplier authority row')
 cr=C['retained_acceptances'][GENERIC]
 need(cr['recorded_actions']==4 and cr['original_session']==51536 and cr['completion'] is None and cr['status']=='SCOPED_RESEARCH_ACCEPTANCE','retained partial-batch qualification')
 for key in ('source','audit','object'):need(norm(cr[key])==norm(out[key]),'retained generic '+key)
 oldTargets={x['module']:x for x in oldC['targets']};current={x['module']:x for x in C['targets']};seen=set(P['providers']);actual=[];earlier=[]
 for target in C['targets']:
  plan=json.loads((W/target['source_plan_path']).read_bytes());exact((W/target['source_plan_path']).read_bytes(),target['plan'])
  for n,row in plan['providers'].items():
   if n in P['providers']:
    if row.get('object') is not None:need(row==P['providers'][n],'whole unchanged frozen accepted row')
    else:
     need(row['verification_status']=='SOURCE_ONLY_UNCOMPILED' and row['imports']==P['providers'][n]['imports'],'frozen pending accepted supplier retains status/imports')
     need(norm(row['audit'])==norm(P['providers'][n]['audit']),'frozen pending supplier audit literal')
     if n==GENERIC:
      need(row['source']['git_blob']=='0a944bde0bef3bb96a0cb46d6d15f4622ae7cccb' and norm(P['providers'][n]['source'])==norm(out['source']),'original generic pending source joined through exact prior two-hunk repair')
      repair='60a09206ec4f702d0e85da06c13822c33e0c90ea'
     else:need(norm(row['source'])==norm(P['providers'][n]['source']),'original now accepted pending source literal');repair=None
     actual.append(dict(consumer=target['short'],module=n,frozen_provider_record=row,selected_provider_record=P['providers'][n],source_repair_record=repair))
   else:
    need(n in seen and n in current and row['object'] is None and row['verification_status']=='SOURCE_ONLY_UNCOMPILED','only an earlier fixed unaccepted target')
    need(norm(row['source'])==norm(oldTargets[n]['source']) and norm(row['audit'])==norm(current[n]['audit']) and row['imports']==current[n]['imports'],'earlier pending old source and literal audit/imports')
    earlier.append(dict(consumer=target['short'],module=n,frozen_provider_record=row,selected_source=current[n]['source'],alpha_repair_record='b291b24417a09c397a57387ff6d60c391ff5bfcc',activation='ONLY_AFTER_EARLIER_TARGET_ALL_FOUR_ACTUAL_GATES'))
  seen.add(target['module'])
 joins=json.loads((W/'input/current_pending_parent_acceptance_joins.json').read_bytes())
 need(joins['frozen_plans_modified'] is False and joins['actual_parent_joins']==actual and joins['earlier_target_joins']==earlier and len(actual)==8 and len(earlier)==2,'complete eight actual and two repaired earlier-target joins')
 need(C['accepted_proof_replays']==0 and GENERIC not in C['fixed_order'],'accepted generic is never replayed as target')
