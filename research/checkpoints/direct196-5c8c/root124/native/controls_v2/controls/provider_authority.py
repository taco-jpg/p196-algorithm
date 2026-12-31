"""Exact128 authority: literal old124 metadata plus three historical pairs and accepted687."""
from pathlib import Path
import importlib.util,json
def norm(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
 a=C['provider_authority'];q=a['immutable_621_context'];O=Path(q['root'])
 need(str(O)=='/workspace/library-files/p196-research-scratch-5c8c105226cc/root105-six-two-one-native-v1','literal124 metadata root')
 old={}
 for key,p in q['files'].items():
  b=(O/p['relative_path']).read_bytes();exact(b,p);old[key]=b
 oldC=json.loads(old['config']);oldP=json.loads(old['providers'])
 need(len(oldP['providers'])==124 and len(P['providers'])==128,'exact124 plus4')
 need(all(P['providers'][n]==p for n,p in oldP['providers'].items()),'all old124 whole rows literal')
 for k in ('limits','runtime','allowed_axioms','historical_boundaries'):need(C[k]==oldC[k],'literal original policy '+k)
 for n,p in oldC['retained_acceptances'].items():need(C['retained_acceptances'][n]==p,'literal original retained acceptance '+n)
 metadata=json.loads((W/'input/recovery/metadata_inventory.json').read_bytes())
 need(len(metadata['roots'])==2 and sum(len(x['files']) for x in metadata['roots'])==247,'entire historical metadata inventory')
 for root in metadata['roots']:
  for p in root['files']:
   f=Path(root['root'])/p['relative_path'];need(f.is_file() and not f.is_symlink(),'actual historical metadata file');exact(f.read_bytes(),p)
 s=importlib.util.spec_from_file_location('literal_old124_authority',O/q['files']['helper']['relative_path']);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
 result=m.verify_provider_authority(oldC,oldP,O,R,L,K,exact,need,sha,pin)
 need(result['provider_count']==124 and result['native_actions']==0,'unchanged old124 authority passed')
 for key,p in q['files'].items():need((O/p['relative_path']).read_bytes()==old[key],'old124 metadata stayed literal')
 CP=Path(a['cp162_root']);ib=(CP/'index.json').read_bytes();rb=(CP/'restoration_report.json').read_bytes();exact(ib,a['cp162_index']);exact(rb,a['cp162_report'])
 idx=json.loads(ib);report=json.loads(rb);need(report['status']=='EXACT_THREE_ORIGINAL_PAIRS_RESTORED' and report['original_gate_count']==9 and report['new_gate_count']==0,'original three-gate restoration')
 for p in idx['input_files']:
  f=CP/p['relative_path'];need(f.is_file() and not f.is_symlink(),'CP162 immutable input');exact(f.read_bytes(),p)
 extras=[]
 for row in idx['additional_providers']:
  n=row['module'];extras.append(n);selected=P['providers'][n]
  for kind in ('source','object'):need(norm(selected[kind])==norm(row[kind]),'CP162 selected '+kind)
  need(selected['imports']==row['imports'],'CP162 imports')
  auth=row['original_authority'];res=json.loads((CP/idx['input_keys'][auth['result_input_key']]).read_bytes())
  need(res['status']=='PASSED' and res['proof_invocations']==3 and res['provider_compilations']==res['provider_replays']==0 and res['same_object_unchanged'] is True,'original three actual stages')
  need(norm(res['object'])==norm(row['object']) and len(res['stages'])==3,'original CP162 object and stages')
  for stage,original in zip(res['stages'],auth['stages']):
   need(stage==original,'whole original stage record')
   need(stage['status']=='passed' and stage['exit_code']==0 and stage['wall_timeout'] is False,'original stage pass')
   need(stage['limits']==dict(address_space_bytes=8589934592,cpu_seconds=1200,wall_seconds=1210,threads=1),'original1210 qualification')
  need(auth['qualification']=='ORIGINAL_RESEARCH_THREE_GATES_1210S' and auth['fourth_gate_imputed'] is False,'no fourth historical gate')
 N='P196.Direct196Overflow.BSixEightSevenFourthBound';extras.append(N)
 need(set(P['providers'])==set(oldP['providers'])|set(extras),'no additional supplier')
 A=W/a['accepted687_root'];attempt=A/'stage/attempts/BSixEightSevenFourthBound/attempt01'
 body=(attempt/'outcome.json').read_bytes();exact(body,a['accepted687_outcome']);out=json.loads(body)
 need(out['status']=='SCOPED_RESEARCH_ACCEPTANCE' and out['module']==N and out['all_actions']==4,'actual accepted687')
 for kind in ('source','object'):need(norm(out[kind])==norm(P['providers'][N][kind]),'accepted687 '+kind)
 source=A/'sources/P196/Direct196Overflow/BSixEightSevenFourthBound.lean';audit=A/'audits/BSixEightSevenFourthBound.full3.audit.lean'
 exact(source.read_bytes(),out['source']);exact(audit.read_bytes(),out['audit'])
 exact((A/'controls/config.json').read_bytes(),out['contract']);exact((A/'controls/manifest.json').read_bytes(),out['control_manifest'])
 registry=json.loads((A/'stage/accepted.json').read_bytes());need(list(registry)==[N],'only one accepted target in partial batch')
 need(registry[N]['source']==out['source'] and registry[N]['object']==out['object'] and registry[N]['axioms']==out['axioms'],'complete original687 registry')
 names=['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit'];need([x['name'] for x in out['actions']]==names,'original687 four gates')
 for action in out['actions']:
  need(action['status']=='passed' and action['exit_code']==0 and action['wall_timeout'] is False,'687 original pass')
  need(action['cpu_limit_seconds']==action['wall_limit_seconds']==1200 and action['address_space_limit_bytes']==8589934592 and action['LEAN_NUM_THREADS']=='1','687 original limits')
  need(json.loads((attempt/(action['name']+'.json')).read_bytes())==action,'whole687 action JSON')
  need(sha(attempt/Path(action['log']).name)==action['log_sha256'],'whole687 original log')
 need(C['retained_acceptances'][N]['completion_for_partial_batch_imputed'] is False,'no partial batch completion invented')
 union=json.loads((W/a['union_record']['relative_path']).read_bytes());need(union['status']=='RESTORED_EXACT128_WITH_NO_PROOF_EXECUTION' and union['providers']==128 and union['native_actions']==0,'new actual128 byte restoration')
 need(len(a['selected_plans'])==3,'three selected plans')
 for target,p in zip(C['targets'],a['selected_plans']):
  b=(W/p['relative_path']).read_bytes();exact(b,p);plan=json.loads(b)
  need(plan['pending_provider_count']==0 and all(P['providers'][n]==row for n,row in plan['providers'].items()),'literal accepted source-plan subset')
  for kind in ('source','audit'):need(norm(target[kind])==norm(plan['target'][kind]),'unchanged selected '+kind)
 need(C['accepted_proof_replays']==0,'no accepted proof replay')
