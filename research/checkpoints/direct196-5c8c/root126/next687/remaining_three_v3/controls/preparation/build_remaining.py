#!/usr/bin/env python3
"""Prepare only the three unaccepted targets, reusing original51536 generic acceptance."""
from pathlib import Path
import copy,difflib,hashlib,json,os,re
B=Path(__file__).resolve().parent
O=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root125-next687-four-native-retry-v2')
W=O.parent/'root125-next687-remaining-three-native-v3'
R=Path('/dev/shm/p196-root125-next687-remaining-three-5c8c105226cc-v3')
X=Path('/workspace/library-files/p196-root125-next687-four-evidence-5c8c105226cc')
E=Path('/workspace/library-files/p196-root125-next687-controls-export-5c8c105226cc')
H=Path('/workspace/library-files/p196-root125-next687-alpha-helper-5c8c105226cc/source_alpha.py')
GENERIC='P196.Direct196Overflow.BOneFiveNineFifteenReturn'
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def write(rel,b):
 p=W/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);return dict(relative_path=rel,**pin(b))
def dump(rel,x):return write(rel,(json.dumps(x,indent=2)+'\n').encode())
def desc(rel):return dict(relative_path=rel,**pin((W/rel).read_bytes()))
def blob(g):
 b=(B/'blobs'/g).read_bytes();assert pin(b)['git_blob']==g;return b
def replace(s,a,b):
 assert s.count(a)==1,(a,s.count(a));return s.replace(a,b,1)
assert os.sched_getaffinity(0)=={6} and H.is_file()
assert pin(H.read_bytes())['git_blob']=='387694732ec0edbf3daecf014c204279c4991c10'
assert not W.exists() and not R.exists()
mb=(O/'controls/manifest.json').read_bytes();assert pin(mb)['git_blob']=='fe76b50eedb971c697200213d9bb19f0296bd86e'
M=json.loads(mb);oldC=json.loads((O/'controls/config.json').read_bytes());oldP=json.loads((O/'input/providers.json').read_bytes())
omit={'readiness.json','readiness_attempt01.json','stage/restoration.json','adaptation_diff.json','build_result.json'}
for p in M['files']:
 b=(O/p['relative_path']).read_bytes();assert pin(b)==norm(p)
 if p['relative_path'] not in omit:write(p['relative_path'],b)
for f in ['config.json','manifest.json']:
 write('reference/original_v2_'+f,(O/'controls'/f).read_bytes())
write('reference/original_v2_providers.json',(O/'input/providers.json').read_bytes())
write('reference/original_v2_graph_plan.json',(O/'input/source_graph_plan.json').read_bytes())
write('reference/original_v2_adaptation_diff.json',(O/'adaptation_diff.json').read_bytes())
record=json.loads(blob('b291b24417a09c397a57387ff6d60c391ff5bfcc'))
peer=json.loads(blob('de27213810023a7f88bc6be35af17ddf04c5e8ee'))
write('input/alpha/repair.json',blob('b291b24417a09c397a57387ff6d60c391ff5bfcc'))
write('peers/alpha/path_map.json',blob('de27213810023a7f88bc6be35af17ddf04c5e8ee'))
for p in peer['files']:
 b=blob(p['git_blob']);assert pin(b)==norm(p);write('peers/alpha/'+p['relative_path'],b)
for old,r in zip(oldC['targets'][1:],record['rows']):
 assert old['module']==r['module'] and old['source']==r['original_source'] and old['audit']==r['unchanged_audit']
 write('input/alpha/original/'+old['short']+'.lean.txt',(O/old['source_path']).read_bytes())
 write('input/alpha/diffs/'+old['short']+'.diff',blob(r['diff']['git_blob']))
 write(old['source_path'],blob(r['selected_source']['git_blob']))
write('controls/source_alpha.py',H.read_bytes())
for f in ['provider_authority.py','source_peer.py']:write('controls/'+f,(B/f).read_bytes())

em=(X/'remote_map.json').read_bytes();assert pin(em)['git_blob']=='e89452d5556a4c6a46ec3d1fc2a2358cf03a7310'
actual_files={'remote_map.json':pin(em)};write('input/accepted_generic/remote_map.json',em)
for p in json.loads(em)['files']:
 rel=p['relative_path'];src=E/rel.split('/',1)[1] if rel.startswith('capture_tools/') else X/rel
 b=src.read_bytes();assert pin(b)==norm(p);write('input/accepted_generic/'+rel,b);actual_files[rel]=pin(b)
out=json.loads((X/'generic15915/attempt/outcome.json').read_bytes());reg=json.loads((X/'batch/accepted.json').read_bytes());idx=json.loads((X/'acceptance_index.json').read_bytes())
assert out['status']=='SCOPED_RESEARCH_ACCEPTANCE' and out['all_actions']==4 and set(reg)=={GENERIC}
assert idx['original_session']==51536 and idx['completion'] is None and idx['original_collected_exit_code']==1
P=copy.deepcopy(oldP)
P['schema']='p196.next687.existing132.original-acceptance-union.v1';P['status']='EXACT_EXISTING132_NO_PENDING_PROVIDER'
authority=dict(kind='ORIGINAL_FOUR_GATE_ACCEPTANCE_IN_PARTIAL_BATCH',original_session=51536,outcome=actual_files['generic15915/attempt/outcome.json'],registry=actual_files['batch/accepted.json'],completion=None,manifest=pin(mb),historical_qualifications_unchanged=True,accepted_provider_compilations=0,accepted_provider_replays=0)
P['providers'][GENERIC]=dict(module=GENERIC,imports=out['imports'],source=out['source'],audit=out['audit'],object=out['object'],verification_status='SCOPED_RESEARCH_ACCEPTANCE',authority=authority)
P['topological_order'].append(GENERIC)
dump('input/providers.json',P)
C=copy.deepcopy(oldC)
C['schema']='p196.next687.remaining-three-native.v3'
C['targets']=copy.deepcopy(oldC['targets'][1:])
for t,r in zip(C['targets'],record['rows']):t['source']=r['selected_source']
C['source_peers']=copy.deepcopy(oldC['source_peers'][1:])
C['fixed_order']=[t['module'] for t in C['targets']]
C['full_theorem_assertions']=C['definition_signatures']=C['definition_body_assertions']=3
C['axiom_endpoint_count']=6
C['closure']=dict(existing_accepted_providers=132,targets=3,nodes=135,project_provider_edges=204,project_total_edges=210)
C['ram_stage']=str(R);C['persistent_evidence_root']=str(W/'stage')
for n,root in C['retained_provider_reference_roots'].items():
 if root.startswith(str(O)+'/'):C['retained_provider_reference_roots'][n]=str(W)+root[len(str(O)):]
C['retained_provider_reference_roots'][GENERIC]=str(W/'input/accepted_generic')
C['retained_acceptances'][GENERIC]=dict(module=GENERIC,original_session=51536,status='SCOPED_RESEARCH_ACCEPTANCE',recorded_actions=4,source=norm(out['source']),audit=norm(out['audit']),object=norm(out['object']),outcome=actual_files['generic15915/attempt/outcome.json'],registry=actual_files['batch/accepted.json'],completion=None,full_theorem_assertions=1,definition_signatures=1,original_source_plan=oldC['targets'][0]['plan'],original_partial_batch_status='EXIT1_AFTER_ONE_ACCEPTED_TARGET',old_provider_qualifications_retained=True)
C['local_recovery']['accepted_extra_source_paths'][GENERIC]=str(O/oldC['targets'][0]['source_path'])
C['local_recovery']['accepted_extra_object_paths'][GENERIC]=str(X/'generic15915/raw/BOneFiveNineFifteenReturn.olean')
C.pop('source_successor',None)
prior={}
for key,rel in [('config','controls/config.json'),('manifest','controls/manifest.json'),('providers','input/providers.json'),('helper','controls/provider_authority.py'),('source_peer','controls/source_peer.py'),('source_repair','controls/source_repair.py'),('runner','controls/run_pair.py'),('runtime_readiness','input/runtime_readiness.json')]:prior[key]=dict(relative_path=rel,**pin((O/rel).read_bytes()))
C['prior131_authority']=dict(root=str(O),files=prior,native_replay=False)
C['accepted_generic']=dict(original_session=51536,files=actual_files,complete_batch=False,accepted_provider_replays=0)
C['alpha_repair']=dict(record=desc('input/alpha/repair.json'),peer_map=desc('peers/alpha/path_map.json'))
C['repair_authorities']={t['module']:desc('input/alpha/repair.json') for t in C['targets']}
C['original_whole_review']={t['module']:p for t,p in zip(C['targets'],C['source_peers'])}
graph=json.loads((W/'input/dependency_graph.json').read_bytes())
gp=json.loads((O/'input/source_graph_plan.json').read_bytes());gp['provider_order']=P['topological_order'];gp['target_order']=C['fixed_order'];gp['closure']=C['closure'];gp['schema']='p196.next687.remaining-three.actual-graph.v1'
C['source_graph_plan']=dump('input/source_graph_plan.json',gp)
actual=[];earlier=[];current={t['module']:t for t in C['targets']}
for t in C['targets']:
 plan=json.loads((W/t['source_plan_path']).read_bytes())
 for n,row in plan['providers'].items():
  if n in P['providers'] and row.get('object') is None:
   actual.append(dict(consumer=t['short'],module=n,frozen_provider_record=row,selected_provider_record=P['providers'][n],source_repair_record='60a09206ec4f702d0e85da06c13822c33e0c90ea' if n==GENERIC else None))
  elif n in current:
   earlier.append(dict(consumer=t['short'],module=n,frozen_provider_record=row,selected_source=current[n]['source'],alpha_repair_record='b291b24417a09c397a57387ff6d60c391ff5bfcc',activation='ONLY_AFTER_EARLIER_TARGET_ALL_FOUR_ACTUAL_GATES'))
assert len(actual)==8 and len(earlier)==2
dump('input/current_pending_parent_acceptance_joins.json',dict(schema='p196.next687.remaining-three.original-plan-joins.v1',frozen_plans_modified=False,actual_parent_joins=actual,earlier_target_joins=earlier,native_actions=0,accepted_provider_replays=0))
C['authority_inputs']=[desc(str(p.relative_to(W))) for root in ['input','peers'] for p in sorted((W/root).rglob('*')) if p.is_file()]
cp=dump('controls/config.json',C)

common=(O/'controls/common.py').read_text()
common=replace(common,repr(tuple(t['module'] for t in oldC['targets'])),repr(tuple(C['fixed_order'])))
common=replace(common,repr(tuple(oldC['retained_acceptances'])),repr(tuple(C['retained_acceptances'])))
common=replace(common,pin((O/'controls/config.json').read_bytes())['sha256'],cp['sha256'])
common=replace(common,"len(P['providers'])==131","len(P['providers'])==132")
common=common.replace('Four reviewed687 histories over the exact131 accepted supplier union.','Three remaining687 histories over the exact132 accepted supplier union.').replace('fixed four/131 scope changed','fixed three/132 scope changed')
write('controls/common.py',common.encode())
ram=(O/'controls/ram_guard.py').read_text();ram=replace(ram,oldC['ram_stage'],str(R));write('controls/ram_guard.py',ram.encode())
runner=(O/'controls/run_pair.py').read_text()
runner=replace(runner,'for index in range(4):','for index in range(3):')
runner=replace(runner,'retained_native_provider_count=6,active_provider_count=131+index','retained_native_provider_count=7,active_provider_count=132+index')
runner=replace(runner,'full_theorem_assertions=4,definition_signatures=4,definition_body_assertions=4,axiom_endpoint_count=8,successful_proof_actions=16','full_theorem_assertions=3,definition_signatures=3,definition_body_assertions=3,axiom_endpoint_count=6,successful_proof_actions=12')
runner=runner.replace('Four reviewed687 targets, exact131 accepted suppliers, four full theorems and four predicates','Three remaining687 targets, exact132 accepted suppliers, three full theorems and three predicates')
write('controls/run_pair.py',runner.encode())
scope=(O/'controls/scope_authority.py').read_text()
scope=scope.replace('(4,4,4,8)','(3,3,3,6)').replace('full4 plus four complete predicates','full3 plus three complete predicates')
scope=scope.replace("len(P['providers'])==131","len(P['providers'])==132").replace('existing_accepted_providers=131,targets=4,nodes=135,project_provider_edges=203','existing_accepted_providers=132,targets=3,nodes=135,project_provider_edges=204')
scope=scope.replace('four-target API and exact minimal131/135','three-target API and exact minimal132/135').replace('minimal131 providers','minimal132 providers').replace('fixed four-target order','fixed three-target order').replace('four history results','three history results')
write('controls/scope_authority.py',scope.encode())
prep=(O/'prepare_ram.py').read_text().replace("==131 and len(list((R/'sources').rglob('*.lean')))==135","==132 and len(list((R/'sources').rglob('*.lean')))==135")
prep=prep.replace('EXACT131_PAIRS_PLUS_FOUR_UNCOMPILED_SOURCES','EXACT132_PAIRS_PLUS_THREE_UNCOMPILED_SOURCES').replace('existing_provider_count=131,new_target_count=4,source_count=135,object_count=131','existing_provider_count=132,new_target_count=3,source_count=135,object_count=132')
write('prepare_ram.py',prep.encode())
pre=(O/'preflight.py').read_text().replace('EXACT131_PAIRS_PLUS_FOUR_UNCOMPILED_SOURCES','EXACT132_PAIRS_PLUS_THREE_UNCOMPILED_SOURCES').replace("restoration['object_count']==131","restoration['object_count']==132").replace('for index in range(4):','for index in range(3):')
pre=pre.replace("for t in m.C['targets'])==4","for t in m.C['targets'])==3").replace("for t in m.C['targets'])==8","for t in m.C['targets'])==6").replace('full4/four predicates/eight endpoint totals','full3/three predicates/six endpoint totals')
write('preflight.py',pre.encode())
seal=(O/'seal_controls.py').read_text().replace('existing_accepted_providers=131,new_targets=4','existing_accepted_providers=132,new_targets=3').replace('full_theorem_assertions=4,definition_signatures=4,definition_body_assertions=4,axiom_endpoint_count=8,new_required_actions=16','full_theorem_assertions=3,definition_signatures=3,definition_body_assertions=3,axiom_endpoint_count=6,new_required_actions=12')
write('seal_controls.py',seal.encode())
readme='''# Remaining three687 targets after actual generic acceptance

Original51536 established generic15915 through all four gates, then failed selected687
at its reserved prefix binder. High687 and saturated68715 were NOT_RUN. The partial
registry, every original gate/log, raw carrier and failed selected attempt are retained.

The accepted generic object is the132nd existing supplier. It is copied and hashed,
never rebuilt or replayed. Current targets are selected687, high687 and saturated68715,
each with its three/four exact prefix-to-sourcePrefix alpha replacements and unchanged
full audit. Original source plans and whole peers remain unchanged. Eight actual-parent
joins and two earlier-target alpha joins are explicit, including generic's previous
two-hunk proof repair. Later targets activate only after each prior target passes4gates.

The entire original131 provider authority and all original whole-source checks run
read-only on their immutable original metadata. A separate actual51536 check binds its
one accepted result without inventing batch completion. All historical3-gate limits
and qualifications remain. Four literal gates,1200s/8GiB/one-thread/CPU7 are unchanged.
Env alone invokes; CPU6 prepares. Original8810 remains HOST_LOSS_UNKNOWN.
'''
write('README.md',readme.encode())
changes=[]
for p in M['files']:
 rel=p['relative_path'];q=W/rel
 if q.is_file() and pin(q.read_bytes())!=norm(p):
  before=(O/rel).read_bytes();after=q.read_bytes()
  changes.append(dict(relative_path=rel,original=pin(before),selected=pin(after),diff=''.join(difflib.unified_diff(before.decode().splitlines(True),after.decode().splitlines(True),fromfile='original/'+rel,tofile='remaining/'+rel))))
block=lambda s:s[s.index("     text=action('strict-build'"):s.index('    except BaseException')]
assert block(runner)==block((O/'controls/run_pair.py').read_text())
assert common[common.index('def check_inputs('):]==(O/'controls/common.py').read_text()[(O/'controls/common.py').read_text().index('def check_inputs('):]
dump('adaptation_diff.json',dict(schema='p196.next687.remaining-three-controller-delta.v1',original_manifest=pin(mb),changed=changes,accepted_generic_replay=False,original51536='ONE_ACCEPTED_ONE_FAILED_TWO_NOT_RUN',original_plans_modified=False,literal_gate_and_registration_block=block(runner)==block((O/'controls/run_pair.py').read_text()),literal_check_inputs=common[common.index('def check_inputs('):]==(O/'controls/common.py').read_text()[(O/'controls/common.py').read_text().index('def check_inputs('):],native_actions=0))
for p in M['files']:assert pin((O/p['relative_path']).read_bytes())==norm(p)
dump('build_result.json',dict(status='FRESH_REMAINING3_INPUTS_PREPARED_NO_NATIVE',workspace=str(W),ram_stage=str(R),config=cp,existing_accepted_providers=132,new_targets=3,nodes=135,changed_original_paths=[x['relative_path'] for x in changes],original_generic_acceptance_replayed=False,native_actions=0))
print((W/'build_result.json').read_text())
