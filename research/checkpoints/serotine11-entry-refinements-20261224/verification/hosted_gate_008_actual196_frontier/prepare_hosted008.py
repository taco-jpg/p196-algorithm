"""Reconstructed unsealed hosted008 text preparation; never execute proof tools."""
from pathlib import Path
from datetime import datetime, timezone
import ast, copy, difflib, hashlib, json, os
HERE=Path(__file__).resolve().parent
CP=HERE.parent.parent
V=CP/'verification'
OLD=V/'hosted_gate_006_lean_environment'
PREFIX='research/checkpoints/serotine11-entry-refinements-20261224/'
PACKET=PREFIX+'verification/hosted_gate_008_actual196_frontier'
def digest(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def pin(p):
 p=Path(p);return {'path':str(p),'sha256':digest(p),'bytes':p.stat().st_size}
def load(p): return json.loads(Path(p).read_text())
def save(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb') as f:f.write(b)
def jsave(p,a): save(p,(json.dumps(a,indent=2,sort_keys=True)+'\n').encode())
oldboot=OLD/'hosted_short_bundle_006.py'
oldcfg=OLD/'hosted-config.json.txt'
oldwf=OLD/'research-serotine11-short-bundle-006.yml.txt'
np=V/'native008-selfcontained-text-payload.json.txt'
rp=CP/'review/native008_independent_reviews_publication_payload_actual196_frontier_001.json.txt'
nm=V/'short-bundle-008-manifest.json'
ns=V/'short-bundle-008-seal.json'
nr=V/'run_short_bundle_008.py'
na=V/'short-bundle-008-imported-audit.lean.txt'
recovery=HERE/'hosted008-text-recovery-001.json.txt'
pins={
 oldboot:'fd33762e6f723043f334d47f61bf8994cd7964ef70efaaa4515c00122920136c',
 oldcfg:'8c1a0ab20e6fd8eb9d64762813d3b444045b79f4230129c4c46bc5b5c43de055',
 oldwf:'ea4442413a70e8f0da458997515d3c24e3898bdbc13431e138262329790b95f4',
 np:'f1cebdff8056d3346261e0d80dd7189edcd7baf88a840e8bda5e24d435d1a18a',
 rp:'dc62119e0eeafb47652d260c4893ced561d52282fe7eff7fda2b2e48efabc54f',
 nm:'97f9401c53f4c9b8629263825b0c5019e21cc1cc74eff0075cd75f212d1db5e4',
 ns:'60e3b7384c68cf6dc2042f88b2333b00f18954ebb1a9821dee657000beaf5a60',
 nr:'32a676c07771068186ce12d3a136e7c9384839c4893a483d540a8afe37bce48d',
 na:'2bd1f10d9209d542ed61f078a0bc7b677e99609b738a708d32dd5e54a57c1c17',
 V/'short-bundle-006-manifest.json':'ae1df74e9a7fd1e22815dbbd85d7c31f174f900d238693abc156f0a9ba6089bd',
 V/'run_short_bundle_006.py':'12bacabbe2c245fcd11f4f24a5a678a5e34a30afdc62a2844d14aa0ea6bf5874',
 V/'short-bundle-006-seal.json':'9cb417dfcf30fb1ebc0c7dd1d87b708363b2a0de3d394cc47605072863c291f2'}
for p,h in pins.items():assert digest(p)==h,str(p)
assert recovery.is_file()
native=load(nm);baseline=load(V/'short-bundle-006-manifest.json');old=load(oldcfg)
assert native['dependencies']==baseline['dependencies']
assert len(native['dependencies'])==154
assert len(native['targets'])==1 and len(native['endpoint_inventory'])==3
assert native['expected_maximum_native_process_count']==3
module='P196.Direct196Nongrowth.FourZero13EarlierPredecessor'
assert native['targets'][0]['module']==module
assert native['targets'][0]['source_sha256']=='4de1d0d6ba4634c36b85bda63969539dd5d965e4522071c501ea312313dde98f'
assert native['targets'][0]['imports']==['P196.Direct196Nongrowth.FourZero13DoubleGrowth']
entries=[]
for p in [np,rp]:
 for e in load(p)['entries']:
  e=copy.deepcopy(e);b=e['content'].encode()
  assert hashlib.sha256(b).hexdigest()==e['sha256'] and len(b)==e['bytes']
  entries.append(e)
assert len(entries)==len({e['path'] for e in entries})==21
carriers={e['path']:e for e in entries}
oldtext=oldboot.read_text();newtext=oldtext
changes=[
 ('len(plan["targets"]) != 1 or len(plan["endpoint_inventory"]) != 1','len(plan["targets"]) != 1 or len(plan["endpoint_inventory"]) != 3'),
 ('"accepted_dependencies": len(plan["dependencies"]), "targets": 1, "endpoints": 1','"accepted_dependencies": len(plan["dependencies"]), "targets": 1, "endpoints": 3'),
 ('"p196-hosted-short-bundle-006"','"p196-hosted-short-bundle-008"')]
for a,b in changes:assert newtext.count(a)==1;newtext=newtext.replace(a,b)
oa,nb=ast.parse(oldtext),ast.parse(newtext)
for name in ['Inputs','NoRedirect','restore_runtime','export_attempt']:
 x=next(n for n in oa.body if getattr(n,'name',None)==name)
 y=next(n for n in nb.body if getattr(n,'name',None)==name)
 assert ast.get_source_segment(oldtext,x)==ast.get_source_segment(newtext,y)
assert 'result["native_process_count"] != 3' in newtext
paths={k:HERE/n for k,n in {
 'bootstrap':'hosted_short_bundle_008.py','config':'hosted-config.json.txt',
 'workflow':'research-serotine11-short-bundle-008.yml.txt',
 'bootstrap_diff':'bootstrap-diff-from006.txt','workflow_diff':'workflow-diff-from006.txt',
 'carriers':'native008-carrier-file-index.json.txt','providers':'unchanged-accepted-provider-bindings.json.txt',
 'static':'static-preparation-008.json.txt','readme':'README.md',
 'index':'frozen-hosted-file-index-008.json.txt','handoff':'handoff.json.txt',
 'entries':'prepared-publication-entries.json.txt'}.items()}
assert all(not p.exists() for p in paths.values()),'Refusing existing hosted008 output'
save(paths['bootstrap'],newtext.encode())
cfg=copy.deepcopy(old)
cfg.update({'schema':'p196-isolated-hosted-short-bundle-008-v1','packet_path':PACKET,
 'workflow_path':'.github/workflows/research-serotine11-short-bundle-008.yml',
 'attempt_directory_prefix':'short-bundle-008-attempt-','hosted_runner_sha256':digest(paths['bootstrap'])})
for role,p in [('manifest',nm),('runner',nr),('seal',ns),('audit',na)]:
 carrier=PREFIX+'verification/'+p.name
 assert carriers[carrier]['sha256']==digest(p)
 cfg['frozen_bundle'][role]={'path':carrier,'sha256':digest(p),'installed_name':p.name}
target=PREFIX+'verification/short-bundle-008-sources/'+module.replace('.','/')+'.lean.txt'
assert carriers[target]['sha256']==native['targets'][0]['source_sha256']
cfg['targets']={module:{'kind':'carrier_file','path':target}}
cfg['coverage']={'accepted_dependency_count':154,'unchanged_hosted006_pairs':154,'new_dependency_pairs':0,
 'reachable_project_imports':153,'intentionally_unused_accepted_pair':'P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion',
 'native007_target_imports':[],'R90SecondGrowth2_imported':False}
cfg['provenance']={'prior_hosted_config_sha256':pins[oldcfg],'prior_hosted_bootstrap_sha256':pins[oldboot],
 'original006_source_commit':'4d7bbb2920ac2b2db44d4dff74dd188ed3f11856','original006_run_id':51668595631,
 'previously_accepted006_intake_sha256':'e12cfa7f9ba9208a1d32ef981d5f293f9bd4b6b091cf3ccbafde4159befc46a2',
 'immutable_control_recovery_commit':'3c7616a67dde810ff0e0406a8b3c55670f410d71',
 'all154_input_rows_and_providers_unchanged':True,'all7_archives_and_record_carriers_unchanged':True,
 'native008_manifest_sha256':pins[nm],
 'native008_independent_preparation_review_sha256':'ba5b088405ef39e27d3fb966416253a738b9ca131d8482b2147c44bee5a713ad',
 'earlier_predecessor_source_sha256':native['targets'][0]['source_sha256'],
 'native008_new_target_acceptance':False}
for k in ['dependencies','archives','acceptance_records','runtime','activation_branch','repository']:assert cfg[k]==old[k],k
assert set(cfg['dependencies'])=={r['module'] for r in native['dependencies']}
assert len(cfg['archives'])==len(cfg['acceptance_records'])==7
assert {r['acceptance_record_sha256'] for r in native['dependencies']}=={r['sha256'] for r in cfg['acceptance_records']}
jsave(paths['config'],cfg)
oldyaml=oldwf.read_text()
newyaml=oldyaml.replace('short-bundle-006','short-bundle-008').replace('hosted_short_bundle_006.py','hosted_short_bundle_008.py')
newyaml=newyaml.replace('hosted_gate_006_lean_environment','hosted_gate_008_actual196_frontier').replace('gate 006','gate 008')
assert newyaml.count(pins[oldcfg])==2 and newyaml.count(pins[oldboot])==1
newyaml=newyaml.replace(pins[oldcfg],digest(paths['config'])).replace(pins[oldboot],digest(paths['bootstrap']))
assert 'single-target-only:' in newyaml and 'if: github.run_attempt == 1' in newyaml
assert 'PASSED_SINGLE_TARGET_AND_EXACT_IMPORTED_AUDIT' in newyaml
assert 'continue-on-error' not in newyaml and newyaml.count('if: always()')==2
save(paths['workflow'],newyaml.encode())
for k,a,b,oldname,newname in [
 ('bootstrap_diff',oldtext,newtext,'accepted006/hosted_short_bundle_006.py','prepared008/hosted_short_bundle_008.py'),
 ('workflow_diff',oldyaml,newyaml,'accepted006/research-serotine11-short-bundle-006.yml.txt','prepared008/research-serotine11-short-bundle-008.yml.txt')]:
 save(paths[k],''.join(difflib.unified_diff(a.splitlines(True),b.splitlines(True),fromfile=oldname,tofile=newname)).encode())
stamp=datetime.now(timezone.utc).isoformat()
jsave(paths['carriers'],{'schema':'p196-hosted008-carrier-index-v1','prepared_at_utc':stamp,
 'native_payload':pin(np),'review_payload':pin(rp),'original_entry_count':21,'carrier_path_changes':[],
 'entries':[{k:e[k] for k in ['path','sha256','bytes','mode','type']} for e in entries],
 'frozen_native_role_carriers':cfg['frozen_bundle'],'target_carrier':cfg['targets']})
jsave(paths['providers'],{'schema':'p196-hosted008-unchanged-providers-v1','prepared_at_utc':stamp,
 'baseline_config':pin(oldcfg),'native006_manifest':pin(V/'short-bundle-006-manifest.json'),
 'native008_manifest':pin(nm),'input_rows_identical':True,'provider_maps_identical':True,
 'accepted_dependency_count':154,'reachable_import_count':153,'archives_identical':True,
 'archive_count':7,'acceptance_record_carriers_identical':True,'acceptance_record_count':7,
 'runtime_unchanged':True,'new_pairs':[],'new_record_copies':[],'object_cache_restored':False,
 'native_commands_run':[],'scope':'Exact metadata equality to the successful006 restoration setup; no archive/runtime/object recovery.'})
jsave(paths['static'],{'schema':'p196-hosted008-static-preparation-v1','prepared_at_utc':stamp,
 'status':'SOURCE_PREPARATION_ONLY_NOT_EXECUTED','bootstrap':pin(paths['bootstrap']),
 'config':pin(paths['config']),'inactive_workflow':pin(paths['workflow']),'frozen_native_roles':cfg['frozen_bundle'],
 'target_count':1,'endpoint_count':3,'accepted_dependency_count':154,'expected_native_process_count':3,
 'exact_bootstrap_replacements':[{'before':a,'after':b} for a,b in changes],
 'unchanged_components':['Inputs','NoRedirect','restore_runtime','export_attempt'],
 'native008_controller_changed':False,'serial_environment':{'LEAN_NUM_THREADS':'1','KERNEL_REPLAY_JOBS':'1'},
 'address_space_limit_bytes':2147483648,'aggregate_native_wall_seconds':60.0,
 'strict_compilation':True,'official_same_object_replay':True,'full_type_axiom_audit':True,
 'first_failure_stop':True,'automatic_retry':False,'dependency_rebuild':False,
 'native_commands_run':[],'network_calls_during_text_preparation':0,'git_ref_changes':0,
 'syntax_check':'Python ast.parse only; bootstrap/controller never imported or executed.',
 'recovery_record':pin(recovery),'unsealed_builder_reconstruction':'New source version after loss of an unhashed, never-executed builder.',
 'native008_preparation_receipt':pin(V/'short-bundle-008-preparation-command-result.json'),
 'native008_preparation_raw_log':pin(V/'short-bundle-008-preparation-command.log')})
readme="""# Hosted008 inactive source package

Status: text preparation only. EarlierPredecessor source4de1 remains a new target until its own strict gate passes.

The sole module has three public endpoints. The original source, argument, source status, audit, all native008 frozen controls, independent source/API review, independent native preparation review, supporting checks, 和 genuine preparation receipts/logs are preserved in the selfcontained publication packet.

All154 accepted input rows 和 source/object providers, seven original archives, seven original acceptance-record carriers, 和 runtime are unchanged from accepted006. The logical closure uses153 rows; the unused accepted Forward3 row is retained unchanged. No007 target or optional R90SecondGrowth2 input is included.

Only three bootstrap lines change: endpoint guard1→3, recorded endpoint count1→3, 和 output directory006→008. Process guard3 remains unchanged. The exact native008 controller retains strict compilation, official same-object replay, a complete imported type/axiom audit,2GiB/process,60s aggregate, serial settings, exclusive attempts, 和 first-failure stopping.

The inactive workflow uses the same finite publisher branch 和 a separate008 filename. Activation remains a parent-owned action after review. Failure outcomes, raw logs, original/relocated controls, exact sources, receipts, 和 produced objects are retained. No retry or accepted dependency rebuild is enabled.

All16 native008 carrier paths 和 all5 review-packet paths are preserved exactly. Native manifest/seal carriers end in .json as in the original packet; review carriers retain their .json.txt names. No input path rewrite is required before publication. Runtime relocation creates a separate seal without changing mathematical bytes or the native controller.

A filesystem reset lost the first unsealed preparation script before it was executed or hashed. This is an honestly identified reconstructed script. Six accepted006 text controls were recovered from immutable3c7616a; five exact review entries were restored from preserved text. No archive, object cache, proof process, commit, or ref was restored or run by that text recovery. Its actual read-only recovery record is included.
"""
save(paths['readme'],readme.encode())
core=[Path(__file__),recovery]+[paths[k] for k in ['bootstrap','config','workflow','bootstrap_diff','workflow_diff','carriers','providers','static','readme']]
jsave(paths['index'],{'schema':'p196-hosted008-frozen-file-index-v1','prepared_at_utc':stamp,
 'status':'FROZEN_SOURCE_PREPARATION_ONLY','files':[pin(p) for p in core],'file_count':len(core),'native_commands_run':[]})
jsave(paths['handoff'],{'schema':'p196-hosted008-handoff-v1','prepared_at_utc':stamp,
 'status':'READY_FOR_PARENT_INDEPENDENT_REVIEW_NOT_EXECUTED',
 'bootstrap':pin(paths['bootstrap']),'config':pin(paths['config']),'inactive_workflow':pin(paths['workflow']),
 'index':pin(paths['index']),'native_payload':pin(np),'review_payload':pin(rp),
 'target_count':1,'endpoint_count':3,'accepted_dependency_count':154,'native_process_count':3,
 'packet_path':PACKET,'inactive_workflow_carrier':PACKET+'/'+paths['workflow'].name,
 'future_active_path':cfg['workflow_path'],'activation_branch':cfg['activation_branch'],
 'carrier_path_changes':[],'native_commands_run':[],'ref_changes':0,'commit_created':False})
for p in [*core,paths['index'],paths['handoff']]:
 entries.append({'path':PACKET+'/'+p.name,'mode':'100644','type':'blob','sha256':digest(p),'bytes':p.stat().st_size,'content':p.read_text()})
assert len({e['path'] for e in entries})==len(entries)
for p,h in pins.items():assert digest(p)==h,str(p)
jsave(paths['entries'],{'schema':'p196-hosted008-prepared-entries-v1','prepared_at_utc':stamp,
 'status':'SOURCE_ONLY_NOT_NATIVE_ACCEPTANCE','entries':entries,'native_commands_run':[]})
print(json.dumps({'controls':{k:pin(paths[k]) for k in ['bootstrap','config','workflow','index','handoff']},
 'prepared_entries':pin(paths['entries']),'entry_count':len(entries),'native_commands_run':[]}))
