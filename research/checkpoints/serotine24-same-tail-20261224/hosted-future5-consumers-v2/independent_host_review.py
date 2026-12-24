#!/usr/bin/env python3
"""Source-only independent host-route review; no native entry or network."""
from pathlib import Path
from collections import Counter
import ast, contextlib, hashlib, importlib.util, io, json, os, re, subprocess, sys, tempfile, zipfile
import yaml
sys.dont_write_bytecode=True
ROOT=Path('/workspace/scratch/ee28969dc423')
BASE=ROOT/'evidence/future5_hosted'
CONTROLS=ROOT/'evidence/future5_controls_v2'
REFERENCE=ROOT/'evidence/future5_reconstruction/host_reference'
PINS={'physical':'1375fdee7297c33c9087e178d95d95cca037a6fb13d5a269b1efe6323454ff4f','forced':'fb4089d4a056b1c697570a287a3f984bdd8734bda2db506ee7d312fd25af83ca'}
GATES={'physical':'d0f383783fa5abe27c878438759a26281594a26df43b79332f4199fbd7fb482d','forced':'5779e511a746b63e819c606b1c91c9ea27eeadb5c9b7f6b82ad5e918883c0e34'}
REVIEWS={'physical':'a564e81cb7849e3c53132906cb5fbb0291650f6ba84f62724abd682b859d6dbf','forced':'673f57ced2493a0c3d069647733351e635ca922f96b0f0f07cad4d03a83da40d'}
LIMITS={'address_space_bytes':3221225472,'cpu_seconds':1200,'threads':1,'wall_seconds':1200}
attempts=[]
def forbidden(*a,**k):
 attempts.append(True);raise RuntimeError('Native/process entry forbidden by independent reviewer')
subprocess.Popen=forbidden;subprocess.run=forbidden
def need(ok,msg):
 if not ok:raise RuntimeError(msg)
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_bytes())
def pin(p,h=None):
 p=Path(p);actual=sha(p)
 if h is not None:need(actual==h,'File identity differs: '+str(p))
 return {'path':str(p),'bytes':p.stat().st_size,'sha256':actual}
def definitions(text):
 lines=text.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def module(path,name):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);sys.modules[name]=m;spec.loader.exec_module(m);return m

baseline=REFERENCE/'host_runner.py'
pin(baseline,'f6acc60fa887e3a4aa2b5b40fd227429e5ecb3ea86a2097ff71179d4209256f4')
old=definitions(baseline.read_text())
old_restore=definitions((REFERENCE/'restore.py').read_text())
new_restore=definitions((BASE/'restore.py').read_text())
for name in ['SafeRedirect','download_artifact','member','restore_runtime']:
 need(new_restore[name]==old_restore[name],'Runtime restoration helper changed: '+name)
need('subprocess' not in (BASE/'restore.py').read_text(),'Restorer must not start subprocesses')
need('plan,config,inputs,specs = runner.prepared(gate)' in new_restore['main'],'Full current prepare required by restore')
need("not gate.state_check(config,inputs)" in new_restore['main'] and "not Path(config['target']['object']).exists()" in new_restore['main'],'Fresh target gates required')
need("not host.ROOT.exists() and not RUNTIME_PARENT.exists()" in new_restore['main'],'Fresh isolated roots')

manifests={key:read(BASE/(key+'_manifest.json')) for key in PINS}
for key,m in manifests.items():
 pin(BASE/(key+'_manifest.json'),PINS[key])
 need(m['limits']==LIMITS and (m['input_pair_count'],m['stage_count'],m['endpoint_count'])==(113,3,2 if key=='physical' else 3),'Host limits/scope')
 need(m['controller_sha256']==GATES[key] and m['independent_gate_review_sha256']==REVIEWS[key],'Frozen controller/review')
 for item in m['host_files']:
  p=BASE/item['path'];pin(p,item['sha256']);need(p.stat().st_size==item['bytes'],'Host-file size')
 pin(CONTROLS/key/'gate.py',GATES[key]);pin(CONTROLS/key/'delta_review.json',REVIEWS[key])
 current=definitions((BASE/(key+'_runner.py')).read_text())
 need(set(current)==set(old)-{'collect'},'Supervisor function inventory')
 for n in ['need','sha','read','save','load_gate']:need(current[n]==old[n],'Supervisor unchanged helper: '+n)
 need(current['execute_stage']==old['execute_stage'].replace('0<=index<13','0<=index<3'),'Stage invocation/journal body has only bound delta')
 need(current['authorization']==old['authorization'].replace('AUTHORIZED_ISOLATED_HOSTED_DEPTH2','AUTHORIZED_ISOLATED_HOSTED_FUTURE5'),'Authorization guard delta')
 need(current['prepared']==old['prepared'].replace('range(11)','range(1)').replace('[8,0]+[3]*10+[1]','[ENDPOINT_COUNT,0,ENDPOINT_COUNT]'),'Full prepare/stage-count guard delta')
 expected_check=old['check_manifest'].replace('p196-isolated-hosted-depth2-v1','p196-isolated-hosted-consumer-v2').replace('(31,103,13)','(ENDPOINT_COUNT,113,3)').replace("path.parent/'hosted_review.json'","path.parent/(CAPSULE+'_hosted_review.json')")
 need(current['check_manifest']==expected_check,'Packet/review/workflow identity guard delta')
 expected_complete=old['assert_complete'].replace('p196-isolated-hosted-depth2-acceptance-v1','p196-isolated-hosted-consumer-acceptance-v2').replace("'accepted_stage_count':13","'accepted_stage_count':3").replace("'accepted_audit_groups':11","'accepted_audit_groups':1").replace("'physical_return_consumer_included':False","'physical_return_consumer_included':CAPSULE=='physical','forced_inlet_consumer_included':CAPSULE=='forced'")
 need(current['assert_complete']==expected_complete,'Same-object/full acceptance guard delta')

inventory=read(BASE/'artifact_inventory.json')
locators=read(BASE/'input_byte_locators.json')
need(len(locators['files'])==452 and len({r['destination'] for r in locators['files']})==452,'452 distinct accepted overlay paths')
need(set(inventory['providers'])=={'runtime_artifact','e8_artifact'},'Only existing runtime and E8 artifacts')
need(set(inventory['repository_carriers'])=={'controls','additional13','accepted_width2'},'Exact existing carriers')
need(inventory['repository_carriers']['controls']['commit']=='5d48bb99bb54de2694d597937a309b17e2010f0d','Published reviewed controls')
need(inventory['repository_carriers']['accepted_width2']['commit']=='41e3e67fadd0669251b840f6ae17c0d42856887f','Actual accepted certificate publication')
need(inventory['runtime']==read(REFERENCE/'artifact_inventory.json')['runtime'],'Entire runtime inventory unchanged')
control_zip=ROOT/'evidence/future5_control_checkpoint/reviewed_controls.zip'
pin(control_zip,inventory['repository_carriers']['controls']['sha256'])
with zipfile.ZipFile(control_zip) as z:
 expected={x['path']:x for x in inventory['control_files']}
 need(len(expected)==35 and set(z.namelist())==set(expected),'Exact35 control carrier members')
 for name,item in expected.items():
  data=z.read(name);need(len(data)==item['bytes'] and hashlib.sha256(data).hexdigest()==item['sha256'],'Control carrier member identity')
  pin(CONTROLS/name,item['sha256'])
actual99_path=BASE/'actual99_provider_readback.json'
pin(actual99_path,'0bc12aae7ab68dc7e94514fc4a922b0d39cf2c2e0577ab9f4524ea4decf7e614')
actual99=read(actual99_path)
need(actual99['input_locator_sha256']==sha(BASE/'input_byte_locators.json'),'Actual99 readback binds current locators')
e8={(r['module'],r['role']):r for r in actual99['verified_members']}
need(len(e8)==198,'Actual198 member inventory')
for key in PINS:
 inp=read(CONTROLS/key/'input_manifest.json');by={r['module']:r for r in inp['imports']}
 rows=[r for r in locators['files'] if r['capsule']==key]
 need(len(rows)==226 and len(by)==113,'113 pairs per independent overlay')
 counts=Counter()
 for r in rows:
  pair=by[r['module']];role=r['role'];loc=r['locator']
  need(role in ['source','object'] and r['destination']==pair[role] and r['expected_sha256']==pair[role+'_sha256'],'Exact overlay destination/hash')
  need(loc['repository']=='taco-jpg/p196-algorithm' and len(loc['archive_member_chain'])==1,'Exact one-member input locator')
  if loc['provider']=='github_actions_artifact':
   need(loc['artifact_id']==17787307302,'Accepted library artifact')
   counts['e8']+=1;v=e8[(r['module'],role)]
   need(v['member']==loc['archive_member_chain'][0] and v['sha256']==r['expected_sha256'] and v['bytes']==r['expected_bytes'],'Actual E8 readback/route equality')
  else:
   need(loc['provider']=='github_repository' and loc['carrier_key'] in ['additional13','accepted_width2'],'Accepted repository provider')
   counts[loc['carrier_key']]+=1
   carrier=inventory['repository_carriers'][loc['carrier_key']]
   need(loc.get('commit',carrier['commit'])==carrier['commit'] and loc.get('path',carrier['path'])==carrier['path'],'Pinned repository provider equality, including explicit carrier aliases')
   if loc['carrier_key']=='accepted_width2':
    item=next(x for x in inventory['certificate_carrier_members'] if x['path']==loc['archive_member_chain'][0])
    need(item['sha256']==r['expected_sha256'] and item['bytes']==r['expected_bytes'],'Accepted actual object/source route')
 need(counts=={'e8':198,'additional13':26,'accepted_width2':2},'99/13/1 partition')
 need(inp['target']['object'] not in {r['destination'] for r in rows},'New target object excluded')

workflow=yaml.safe_load((BASE/'workflow.yml.txt').read_text())
trigger=workflow.get('on',workflow.get(True))
need(set(trigger)=={'push'} and trigger['push']['branches']==['research/serotine24-width2-consumers-hosted-5-20261224'],'Exact single branch push trigger')
need(trigger['push']['paths']==['research/checkpoints/serotine24-same-tail-20261224/hosted-future5-consumers-v2/activation.json'],'Exact activation path')
need(workflow['permissions']=={'contents':'read','actions':'read'},'Read-only token')
need(len(workflow['jobs'])==1 and workflow['concurrency']['cancel-in-progress'] is False,'One serialized job')
job=next(iter(workflow['jobs'].values()));need(job['runs-on']=='ubuntu-24.04','Runner pin')
steps=job['steps'];expected_stages=['physical0','physical1','physical2','forced0','forced1','forced2']
native=[s for s in steps if s.get('id') in expected_stages]
need([s['id'] for s in native]==expected_stages,'Six stages in one sequence')
for s in native:
 need(s['if']=='${{ success() }}' and s['timeout-minutes']==23 and 'set -euo pipefail' in s['run'],'Stop-first-failure and outer timeout')
 need(s['run'].count(' stage --index ')==1,'One native-stage invocation')
 if s['id'].endswith('2'):need(' assert-complete ' in s['run'],'Each target actual acceptance check')
collect_steps=[s for s in steps if s.get('id','').startswith('collect_')]
upload_steps=[s for s in steps if s.get('id','').startswith('upload_')]
need(len(collect_steps)==len(upload_steps)==8,'Eight preservation pairs')
for s in collect_steps+upload_steps:need('always()' in s['if'],'Preservation on failures')
need(next(s for s in collect_steps if s['id']=='collect_final')['if']=='${{ always() }}','Final unconditional collection')
for s in steps:
 if 'uses' in s:need(re.fullmatch(r'.+@[0-9a-f]{40}',s['uses']) is not None,'Pinned action')
need('workflow_dispatch' not in trigger,'No extra manual dispatch path')

pin(BASE/'collect.py','b8eb185d1b38a82f198ad63ca8ecd83be81bf0064d3a479fedd570a078bfb5cd')
collector=module(BASE/'collect.py','independent_future5_repaired_collector')
old_argv=sys.argv[:];old_temp=os.environ.get('RUNNER_TEMP')
with tempfile.TemporaryDirectory(prefix='p196-future5-collector-check-',dir='/tmp') as td:
 f=Path(td);collector.ROOT=f/'restored';collector.BASE=collector.ROOT/'evidence/future5_controls_v2';collector.ACCEPTED=collector.ROOT/'evidence/depth2_run_51668827495'
 (collector.BASE/'physical').mkdir(parents=True);collector.ACCEPTED.mkdir(parents=True)
 fixtures={collector.BASE/'physical/input_manifest.json':b'{"target":',collector.BASE/'dependencies.json':b'{"acceptance_files":',collector.ACCEPTED/'actual_protocol_review.json':b'{"status":'}
 for p,b in fixtures.items():p.write_bytes(b)
 packet=f/'packet';packet.mkdir();(packet/'fixture.txt').write_text('ISOLATED SOURCE REVIEW FIXTURE\n')
 temp=f/'runner-temp';temp.mkdir();os.environ['RUNNER_TEMP']=str(temp)
 sys.argv=['collect.py','--packet',str(packet),'--destination',str(temp/'evidence')]
 with contextlib.redirect_stdout(io.StringIO()):collector.main()
 artifact=read(temp/'evidence/artifact_manifest.json');copied={x['original']:x for x in artifact['files']}
 for p,b in fixtures.items():
  need(str(p) in copied,'Partial metadata omitted')
  need((temp/'evidence'/copied[str(p)]['snapshot']).read_bytes()==b,'Partial metadata altered')
 fixture_result={'status':'PASS_RAW_COLLECTION_WITH_THREE_INCOMPLETE_JSON_FILES','artifact_manifest_created':True,'partial_metadata_files_preserved':3}
sys.argv=old_argv
if old_temp is None:os.environ.pop('RUNNER_TEMP',None)
else:os.environ['RUNNER_TEMP']=old_temp
need(not attempts,'No native/process entry attempted')

reports=[]
for key,m in manifests.items():
 review={'schema':'p196-future5-independent-host-route-review-v2','status':'PASS',
  'reviewer':'/root/fullwidth_boundary/hosted_artifact_inventory','manifest_sha256':PINS[key],
  'native_processes_launched':0,'native_processes_attempted':0,'review_scope':'SOURCE_ROUTE_ONLY',
  'module':m['module'],'source_sha256':m['source_sha256'],'controller_sha256':GATES[key],
  'input_manifest_sha256':m['input_manifest_sha256'],'independent_gate_review_sha256':REVIEWS[key],
  'host_files':m['host_files'],'limits':LIMITS,'accepted_pairs_per_capsule':113,
  'whole_route_native_stages':6,'whole_route_typed_endpoints':5,
  'checks':{'exact_current_manifest_and_host_file_hashes_and_sizes':True,
   'd0_and_577_stage_engines_unchanged':True,'reviewed_22_native_execution_functions_retained':True,
   'supervisor_stage_call_and_durable_observation_journal_only_stage_bound_changed':True,
   'full_prepare_and_original_actual41e3_protocol_check_required_before_native':True,
   'same_object_full_acceptance_guard_preserved_for_each_three_stage_target':True,
   'runtime_download_archive_identity_and_extraction_helpers_byte_identical':True,
   'exact_35_reviewed_control_carrier_members_checked':True,
   '452_unique_overlay_destinations_match_exact_113_pairs_twice':True,
   '99_13_1_provider_partition_and_198_actual_E8_member_readback_routes_match':True,
   'accepted41e3_15_member_carrier_and243_member_snapshot_required':True,
   'new_consumer_objects_excluded_from_restoration':True,
   'one_explicit_branch_activation_path_read_only_single_job':True,
   'six_ordered_success_guarded_native_steps_and_eight_always_preservation_pairs':True,
   'source_gate_and_host_review_and_actual_authorization_guards_required':True},
  'collector_regression':fixture_result,
  'corrected_collector_sha256':'b8eb185d1b38a82f198ad63ca8ecd83be81bf0064d3a479fedd570a078bfb5cd',
  'rejected_prior_collector_sha256':'b680c915100efe0a60d1ed647ff814059dd6f74145d3a5077fbd135f8060a7b7',
  'prior_collector_failure':'An incomplete restored input_manifest.json produced JSONDecodeError and no artifact_manifest.json in an actual isolated Python fixture.',
  'provider_readback_evidence_sha256':sha(actual99_path),'review_program_sha256':sha(__file__),
  'current_full_runtime_or_library_restoration_performed':False,'full_prepare_executed_by_reviewer':False,
  'actual_prior_protocol_validator_reexecuted_by_reviewer':False,
  'limitations':['PASS covers this frozen source route only. Fresh hosted runtime/library restoration, the existing actual-certificate protocol validator and both full prepares remain mandatory.',
   'This review grants no native acceptance or dispatch authorization. The actual reviewed activation references and exclusive lane must be supplied separately.'],
  'defects':[]}
 out=BASE/(key+'_hosted_review.json');encoded=(json.dumps(review,indent=2,sort_keys=True)+'\n').encode()
 if out.exists():need(out.read_bytes()==encoded,'Different existing hosted review')
 else:out.write_bytes(encoded)
 reports.append(pin(out))
for key in PINS:
 runner=module(BASE/(key+'_runner.py'),'independent_host_'+key)
 runner.check_manifest(BASE/(key+'_manifest.json'))
print(json.dumps({'status':'PASS_SOURCE_ROUTE_ONLY','reviews':reports,'collector_fixture':fixture_result,'native_processes_attempted':len(attempts),'program':pin(__file__)},indent=2))
