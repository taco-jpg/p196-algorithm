"""Prepare a fresh Fourth retry using only existing132 accepted pairs."""
from pathlib import Path
import ast,copy,difflib,hashlib,json,shutil,sys
sys.dont_write_bytecode=True
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
OLD=B/'root103-six-fourteen-fifteen-fourth-native-v1'
W=B/'root103-six-fourteen-fifteen-fourth-native-retry-v2'
D=Path('/workspace/library-files/p196-root103-61415-fourth-redundant-simp-v2-5c8c105226cc')
MODULE='P196.Direct196Overflow.BSixFourteenFifteenFourth'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def put(p,b):p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists();p.write_bytes(b)
def js(p,v):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,indent=2)+'\n')
def rel(n,k):return ('sources/' if k=='source' else 'lib/')+n.replace('.','/')+('.lean' if k=='source' else '.olean')
assert not W.exists()
oldM=json.loads((OLD/'controls/manifest.json').read_bytes());oldC=json.loads((OLD/'controls/config.json').read_bytes());oldP=json.loads((OLD/'input/providers.json').read_bytes())
assert dig((OLD/'controls/manifest.json').read_bytes())['sha256']=='621f287dc62c8c5799a44b7bb62177462135aaf3b994d751d241158d88ebbeff'
for f in oldM['files']:
 p=OLD/f['relative_path'];assert not p.is_symlink() and dig(p.read_bytes())==normal(f)
outcome=json.loads((OLD/'stage/attempts/BSixFourteenFifteenFourth/attempt01/outcome.json').read_bytes())
assert outcome['status']=='FAILED_PRESERVED' and len(outcome['actions'])==1 and outcome['actions'][0]['exit_code']==1
assert not (OLD/'stage/accepted.json').exists() and not (OLD/'stage'/rel(MODULE,'object')).exists()
root_review=json.loads((D/'root_narrow_review.json').read_bytes())
assert dig((D/'root_narrow_review.json').read_bytes())['sha256']=='ba8469f18cecf1a678f0c08b9d59e8184f0ce7338959d27f1c056e2ca17a4a2a'
assert root_review['status']=='PASS_SOURCE_DELTA_NATIVE_PENDING' and root_review['new_source']=='d3e531390061181cdfee9404608ae94a219caa8f'
skip={'readiness.json','controls/config.json','controls/common.py','controls/control_delta.json','input/providers.json','input/selected_dependency_plan.json','input/selected_targets.json','input/source_graph_plan.json','input/runtime_readiness.json','input/peer_selection.json','stage/restoration.json','materialize_inputs.py','adapt_controls.py','write_final_controls.py','prepare_recovery.py','README.md'}
for f in oldM['files']:
 r=f['relative_path']
 if r not in skip and r not in (oldC['targets'][0]['source_path'],'stage/'+rel(MODULE,'source')):
  put(W/r,(OLD/r).read_bytes())
for name,source in [('failed_v1.manifest.json',OLD/'controls/manifest.json'),('failed_v1.config.json',OLD/'controls/config.json'),('failed_v1.path_map.json',OLD/'path_map.json'),('failed_v1.readiness.json',OLD/'readiness.json'),('failed_v1.common.py',OLD/'controls/common.py'),('source_peer.original.py',OLD/'controls/source_peer.py'),('failed_v1.provider_authority.py',OLD/'controls/provider_authority.py')]:
 put(W/'reference'/name,source.read_bytes())
for p in D.rglob('*'):
 if p.is_file():put(W/'input/source_repair'/p.relative_to(D),p.read_bytes())
put(W/'prepare_recovery.py',Path(__file__).read_bytes())
new_source=(D/'BSixFourteenFifteenFourth.lean').read_bytes();assert dig(new_source)['git_blob']==root_review['new_source']
put(W/oldC['targets'][0]['source_path'],new_source);put(W/'stage'/rel(MODULE,'source'),new_source)
auditpath=oldC['targets'][0]['audit_path'];assert (W/auditpath).read_bytes()==(OLD/auditpath).read_bytes()
selected=json.loads((OLD/'input/selected_dependency_plan.json').read_bytes())
old_target=copy.deepcopy(selected['target']);selected['target']['source']=pin(W/oldC['targets'][0]['source_path'])
selected['source_repair_compatibility']=dict(original_target=old_target,selected_source=selected['target']['source'],repair=rec(W/'input/source_repair/repair.json'),root_review=rec(W/'input/source_repair/root_narrow_review.json'),original_frozen_pending_labels_unchanged=True)
js(W/'input/selected_dependency_plan.json',selected)
P=copy.deepcopy(oldP);P['source_plan']=rec(W/'input/selected_dependency_plan.json');js(W/'input/providers.json',P)
assert P['providers']==oldP['providers'] and len(P['providers'])==132
records=[]
for n in P['topological_order']:
 row=dict(module=n,record=P['providers'][n],origin='literal existing132 accepted pair copied from preserved v1 stage; no provider proof')
 for k in ('source','object'):
  src=OLD/'stage'/rel(n,k);raw=src.read_bytes();assert not src.is_symlink() and dig(raw)==normal(P['providers'][n][k])
  dst=W/'stage'/rel(n,k)
  if dst.exists():assert dst.read_bytes()==raw
  else:put(dst,raw)
  row[k]=dict(original=pin(src),staged=pin(dst))
 records.append(row)
js(W/'stage/restoration.json',dict(schema='p196.61415fourth.exact-stage-copy.v2',status='STAGED_EXACT_EXISTING_132_PROVIDERS',provider_count=132,records=records,new_provider_restorations=0,new_compilations=0,new_replays=0,native_actions=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False))
js(W/'input/source_graph_plan.json',json.loads((OLD/'input/source_graph_plan.json').read_bytes()))
js(W/'input/runtime_readiness.json',json.loads((OLD/'input/runtime_readiness.json').read_bytes()))
C=copy.deepcopy(oldC);C['schema']='p196.61415fourth.portable-native-contract.v2';C['status']='PREPARED_UNEXECUTED'
C['targets'][0]['source']=pin(W/C['targets'][0]['source_path']);C['targets'][0]['audit']=pin(W/auditpath)
for k in ('runtime_manifest','runtime_report','utility','source_graph_plan'):
 p=Path(C[k]['path']);assert p.is_relative_to(OLD);C[k]=pin(W/p.relative_to(OLD))
C['closure']['combined_inventory']=pin(W/'input/providers.json')
C['source_repair']={key:rec(W/name) for key,name in {
 'old_source':'input/source_repair/original_source.lean',
 'selected_source':C['targets'][0]['source_path'],
 'unchanged_audit':auditpath,
 'repair_record':'input/source_repair/repair.json',
 'root_narrow_review':'input/source_repair/root_narrow_review.json',
 'original_peer_binding':'reference/source_peer.original.py',
 'failed_outcome':'input/source_repair/failed_v1/outcome.json',
 'failed_record':'input/source_repair/failed_v1/strict-build.json',
 'failed_log':'input/source_repair/failed_v1/strict-build.log'}.items()}
C['source_peers'].append(rec(W/'input/source_repair/root_narrow_review.json'))
C['source_peer_payloads'].append(rec(W/'input/source_repair/root_narrow_review.json'))
js(W/'input/selected_targets.json',C['targets'])
peer_selection=json.loads((OLD/'input/peer_selection.json').read_bytes());peer_selection['selected_delta_review']=rec(W/'input/source_repair/root_narrow_review.json');peer_selection['original_whole_peer_not_relabelled']=True
js(W/'input/peer_selection.json',peer_selection)
(W/'controls/source_peer.py').write_bytes((D/'retry_source_peer.py').read_bytes())
helper=(OLD/'controls/provider_authority.py').read_text()
start=helper.index("ANCHORS = json.loads(r'''")+len("ANCHORS = json.loads(r'''")
end=helper.index("''')",start)
anchors=json.loads(helper[start:end]);anchors['plan']=dig((W/'input/selected_dependency_plan.json').read_bytes())
helper=helper[:start]+json.dumps(anchors,indent=2)+helper[end:]
old_clause='and plan["target"]==frozen["target"] and plan["graph"]==frozen["graph"]'
new_clause='''and {k:v for k,v in plan["target"].items() if k!="source"}
                =={k:v for k,v in frozen["target"].items() if k!="source"}
            and plan["source_repair_compatibility"]["original_target"]==frozen["target"]
            and plan["source_repair_compatibility"]["selected_source"]==plan["target"]["source"]
            and plan["source_repair_compatibility"]["original_frozen_pending_labels_unchanged"] is True
            and plan["graph"]==frozen["graph"]'''
assert helper.count(old_clause)==1
helper=helper.replace(old_clause,new_clause,1)
ast.parse(helper);(W/'controls/provider_authority.py').write_text(helper)
oldhelper=(W/'reference/provider130.original.py').read_text()
authority_delta=json.loads((OLD/'controls/provider_authority_delta.json').read_bytes())
authority_delta['schema']='p196.61415fourth.provider-authority-adaptation.v2'
authority_delta['original']=pin(W/'reference/provider130.original.py')
authority_delta['selected']=pin(W/'controls/provider_authority.py')
authority_delta['whole_diff']=''.join(difflib.unified_diff(oldhelper.splitlines(True),helper.splitlines(True),fromfile='original130.py',tofile='selected132.py'))
authority_delta['retry_delta']={
 'original_v1_helper':pin(W/'reference/failed_v1.provider_authority.py'),
 'selected_plan':rec(W/'input/selected_dependency_plan.json'),
 'old_target_clause':old_clause,'new_target_clause':new_clause,
 'whole_v1_to_v2_diff':''.join(difflib.unified_diff((OLD/'controls/provider_authority.py').read_text().splitlines(True),helper.splitlines(True),fromfile='failed_v1/provider_authority.py',tofile='retry_v2/provider_authority.py')),
 'scope':'Only selected-plan pin and explicit source-repair compatibility differ. All132 provider records, historical qualifications and completed parent evidence remain literal.'}
js(W/'controls/provider_authority_delta.json',authority_delta)
C['authority_inputs']=[rec(p) for p in sorted((W/'input').rglob('*')) if p.is_file() and not p.is_symlink()]
js(W/'controls/config.json',C)
template=(W/'controls/common.template.py').read_text();assert template.count('__CONFIG_SHA__')==1
common=template.replace('__CONFIG_SHA__',dig((W/'controls/config.json').read_bytes())['sha256'])
oldcommon=(W/'reference/common.original.py').read_text()
assert common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):]
(W/'controls/common.py').write_text(common)
runner=(W/'controls/run_six_fourteen_fifteen_fourth.py').read_text()
assert runner==(OLD/'controls/run_six_fourteen_fifteen_fourth.py').read_text()
delta=json.loads((OLD/'controls/control_delta.json').read_bytes())
delta['schema']='p196.61415fourth.controller-adaptation.v2'
for key,name in [('original_runner','reference/runner.original.py'),('selected_runner','controls/run_six_fourteen_fifteen_fourth.py'),('original_common','reference/common.original.py'),('selected_common','controls/common.py'),('common_template','controls/common.template.py'),('provider_authority','controls/provider_authority.py'),('provider_authority_delta','controls/provider_authority_delta.json'),('source_peer_binding','controls/source_peer.py')]:
 delta[key]=pin(W/name)
delta['config_sha256']=dig((W/'controls/config.json').read_bytes())['sha256']
delta['common_diff']=''.join(difflib.unified_diff(oldcommon.splitlines(True),common.splitlines(True),fromfile='original99/common.py',tofile='selected132/common.py'))
delta['source_repair_compatibility']=C['source_repair']
delta['original_v1_manifest']=rec(W/'reference/failed_v1.manifest.json')
delta['complete_retry_runner_literal_to_failed_v1']=True
js(W/'controls/control_delta.json',delta)
readme='''# BSixFourteenFifteenFourth: exact source repair, fresh singleton retry

This fresh context contains132 literal accepted provider rows and one unexecuted target. The original v1 failed strict build is preserved under its original directory and in owned source-repair evidence. The measured diagnostic was `simp made no progress` at line200; no target object or accepted registry was produced.

The selected source deletes exactly one48-byte redundant simplifier line. All six public theorem signatures, both complete predicates, imports, options and the full6/two-predicate audit remain literal. Root completed the independent narrow source-delta review; the historical580-check whole peer remains bound to its original source, with the selected bytes connected only by that exact reviewed inverse.

All132 accepted source/object/import records remain byte-for-byte literal to v1. The frozen131 author inventory and its original pending61415 row remain preserved; actual61415 acceptance is joined separately. The original126 historical qualifications remain unchanged, including three original gates and1210-second historical wall qualification. No historical fourth gate or canonical adoption is imputed.

The entire shared check_inputs suffix, gate utility, runtime selection, one-thread1200-second8GiB limits and four-action runner block are unchanged. This preparation only copies and hashes existing accepted pairs and validates metadata. It runs no Lean compiler, checker, proof replay or transition query. Root alone may review and invoke the runner on CPU7 after sealing.

The existing full failed-v1 control/evidence export is a separate immutable transport. Accepted provider binary payloads are represented by their exact existing custody pins; no failed target object exists.
'''
put(W/'README.md',readme.encode())
for p in sorted((W/'controls').glob('*.py')):ast.parse(p.read_text())
for n in ('prepare_recovery.py','preflight.py','seal_controls.py'):ast.parse((W/n).read_text())
assert not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists() and not (W/'stage'/rel(MODULE,'object')).exists()
for f in oldM['files']:assert dig((OLD/f['relative_path']).read_bytes())==normal(f)
print(json.dumps(dict(status='PREPARED_UNEXECUTED',context=str(W),providers=132,graph=133,config=pin(W/'controls/config.json'),selected_source=pin(W/C['targets'][0]['source_path']),audit=pin(W/auditpath),root_review=rec(W/'input/source_repair/root_narrow_review.json'),native_actions=0,provider_replays=0,original_v1_unchanged=True),indent=2))
