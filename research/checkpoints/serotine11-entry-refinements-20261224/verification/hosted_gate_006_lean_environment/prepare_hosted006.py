from pathlib import Path
import ast,copy,difflib,hashlib,json
CP=Path('/workspace/scratch/5c34843965bc/p196-r11/research/checkpoints/serotine11-first-hit');V=CP/'verification';B=V/'hosted_gate_005_lean_environment';O=V/'hosted_gate_006_lean_environment'
P='research/checkpoints/serotine11-entry-refinements-20261224';PACKET=P+'/verification/hosted_gate_006_lean_environment'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def rd(p):return json.loads(Path(p).read_text())
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb') as f:f.write(b)
def jp(p,x):put(p,(json.dumps(x,indent=2,sort_keys=True)+'\n').encode())
assert sha(B/'hosted_short_bundle_005.py')=='da9b5e7fc435584fd6d39f50867856e44a2a08f13ab8d3f78a2fe0db9a1abeb1'
assert sha(B/'hosted-config.json.txt')=='8ca558df87a6fc29ac88e6e0d36aa467c110cefdeac62efffb2941005a5b3dc9'
assert sha(B/'research-serotine11-short-bundle-005.yml.txt')=='bd595cf006456afd876e3d6b5f91575d83dfae0ee4105d836773b8b76b9ed136'
O.mkdir(exist_ok=False)
original=(B/'hosted_short_bundle_005.py').read_text();script=original
changes=[('len(plan["targets"]) != 3 or len(plan["endpoint_inventory"]) != 6','len(plan["targets"]) != 1 or len(plan["endpoint_inventory"]) != 1'),('Three-target endpoint scope changed','Single-target endpoint scope changed'),('p196-hosted-short-bundle-005','p196-hosted-short-bundle-006'),('"targets": 3, "endpoints": 6','"targets": 1, "endpoints": 1'),('result["native_process_count"] != 7','result["native_process_count"] != 3'),('PASSED_THREE_TARGETS_AND_EXACT_IMPORTED_AUDIT','PASSED_SINGLE_TARGET_AND_EXACT_IMPORTED_AUDIT')]
for old,new in changes:assert old in script;script=script.replace(old,new)
ast.parse(script);put(O/'hosted_short_bundle_006.py',script.encode())
put(O/'bootstrap-diff-from005.txt',''.join(difflib.unified_diff(original.splitlines(True),script.splitlines(True),fromfile='reviewed-hosted005',tofile='source-only-hosted006')).encode())
pins={'manifest':('short-bundle-006-manifest.json','ae1df74e9a7fd1e22815dbbd85d7c31f174f900d238693abc156f0a9ba6089bd'),'runner':('run_short_bundle_006.py','12bacabbe2c245fcd11f4f24a5a678a5e34a30afdc62a2844d14aa0ea6bf5874'),'seal':('short-bundle-006-seal.json','9cb417dfcf30fb1ebc0c7dd1d87b708363b2a0de3d394cc47605072863c291f2'),'audit':('short-bundle-006-imported-audit.lean.txt','4452c193fb9edd72027ebc4296edac1db0af633fe39de39d4786a32c4ce4e9ec')}
for n,h in pins.values():assert sha(V/n)==h
m=rd(V/pins['manifest'][0]);prior=rd(V/'short-bundle-005-manifest.json');c5=rd(B/'hosted-config.json.txt')
assert m['dependencies']==prior['dependencies'] and len(m['dependencies'])==154
assert len(m['targets'])==len(m['endpoint_inventory'])==1
t=m['targets'][0];assert t['module']=='P196.Direct196Nongrowth.FourZero13IndexFourTen' and t['source_sha256']=='e06f79dd2d4e3d22514e9c7103291f9d496c6cb30f3b27f8dffc27bd28098572'
assert not set(t['imports'])&{x['module'] for x in prior['targets']}
c=copy.deepcopy(c5)
c.update({'schema':'p196-isolated-hosted-short-bundle-006-v1','packet_path':PACKET,'workflow_path':'.github/workflows/research-serotine11-short-bundle-006.yml','attempt_directory_prefix':'short-bundle-006-attempt-','hosted_runner_sha256':sha(O/'hosted_short_bundle_006.py'),'targets':{},'coverage':{'accepted_dependency_count':154,'unchanged_hosted005_pairs':154,'new_dependency_pairs':0,'pending005_target_imports':[]},'provenance':{'reviewed_hosted005_control_commit':'73da3f9a64fc047d2ffd2b5c7f4eeb6c103de03d','prior_hosted_config_sha256':sha(B/'hosted-config.json.txt'),'native006_manifest_sha256':pins['manifest'][1],'original006_source_checkpoint_commit':'73da3f9a64fc047d2ffd2b5c7f4eeb6c103de03d','source006_sha256':t['source_sha256'],'root_source_review_sha256':'dcb7dfa008220abf6fe6323491e39831eaf854ece9e18fd683b8b00dbea17cbc','permanent004_and_r90_original_evidence_commit':'c53a84732cf0ce231f8e65cff10c4592be4d9db4','original_accepted_record_carriers_reused_without_copy':True,'accepted_native005_results_required':False}})
assert c['dependencies']==c5['dependencies'] and c['archives']==c5['archives'] and c['runtime']==c5['runtime'] and c['acceptance_records']==c5['acceptance_records']
assert len(c['acceptance_records'])==len(c['archives'])==7
for r in c['acceptance_records']:
 p=B/'accepted-records'/(r['sha256']+'.json.txt');assert sha(p)==r['sha256'] and p.stat().st_size==r['bytes']
rel='verification/short-bundle-006-sources/'+t['module'].replace('.','/')+'.lean.txt';assert sha(CP/rel)==t['source_sha256'];c['targets'][t['module']]={'kind':'carrier_file','path':P+'/'+rel}
c['frozen_bundle']={role:{'installed_name':n,'path':P+'/verification/'+(n+'.txt' if n.endswith('.json') else n),'sha256':h} for role,(n,h) in pins.items()}
jp(O/'hosted-config.json.txt',c)
oldwf=(B/'research-serotine11-short-bundle-005.yml.txt').read_text()
wf=oldwf.replace('short-bundle-005','short-bundle-006').replace('hosted_gate_005','hosted_gate_006').replace('hosted_short_bundle_005.py','hosted_short_bundle_006.py').replace('three-targets-only','single-target-only').replace('three-target','single-target').replace('gate 005','gate 006').replace('PASSED_THREE_TARGETS_AND_EXACT_IMPORTED_AUDIT','PASSED_SINGLE_TARGET_AND_EXACT_IMPORTED_AUDIT').replace(sha(B/'hosted-config.json.txt'),sha(O/'hosted-config.json.txt')).replace(sha(B/'hosted_short_bundle_005.py'),sha(O/'hosted_short_bundle_006.py'))
assert 'research/serotine11-short-bundle-002-hosted-20261224' in wf and c['workflow_path'] in wf
assert 'single-target-only:' in wf and 'if: github.run_attempt == 1' in wf
assert 'result["native_process_count"] != 3' in script
put(O/'research-serotine11-short-bundle-006.yml.txt',wf.encode())
put(O/'workflow-diff-from005.txt',''.join(difflib.unified_diff(oldwf.splitlines(True),wf.splitlines(True),fromfile='reviewed-inactive005',tofile='source-only-inactive006')).encode())
put(O/'prepare_hosted006.py',Path(__file__).read_bytes())
put(O/'README.md','''# Hosted006: separate single-target source proposal

This packet prepares only `P196.Direct196Nongrowth.FourZero13IndexFourTen` 和 its sole endpoint `Direct196Nongrowth.FourZero13IndexFourTen.actual196_four_run_zero13_index_four_ten_source`. The source remains uncompiled. It is outside the unchanged005 gate.

The source imports only the accepted original004 double-growth module 和 researcher90 carry completion. All154 accepted source/object pairs, seven immutable archives, seven original acceptance-record carriers, standard imports, 和 toolchain/runtime pins are identical to hosted005. No pending005 target is imported. The seven record files are reused from their published hosted005 paths without copying them as new mathematical results.

The isolated execution has at most three native processes: compile the sole source, replay that same object with the official checker, then run the imported audit. The inherited audit receipt label remains `04-full-imported-audit`; it is the third actual process. The audit prints the explicit theorem type 和 its named axioms. The standard-axiom whitelist 和 exact one-endpoint parser remain unchanged.

The60second aggregate native budget,2GiB process cap, serial environment, warnings-as-errors, exclusive attempt creation, 和 first-failure termination are retained. The bootstrap requires one target, one endpoint, 和 three successful native processes. Partial evidence is exported on failure; no retry or dependency rebuild is enabled.

The same finite publisher is `research/serotine11-short-bundle-002-hosted-20261224`. The prospective active filename is `.github/workflows/research-serotine11-short-bundle-006.yml`; only its inactive `.yml.txt` proposal is present here. Preparation changes no005 file, active workflow, or ref 和 executes no native process.

The original006 source/argument/audit/recovery/root review are published at `73da3f9a64fc047d2ffd2b5c7f4eeb6c103de03d`. Original accepted input artifacts remain at `c53a84732cf0ce231f8e65cff10c4592be4d9db4`. This source-only gate needs its own preparation review 和 genuine execution receipts before a Lean acceptance claim. P196 remains unresolved.
'''.encode())
summary={'schema':'p196-hosted006-static-preparation-v1','status':'SOURCE_ONLY_NO_NATIVE_EXECUTION','target_count':1,'endpoint_count':1,'accepted_dependency_count':154,'original_acceptance_record_count':7,'remote_archive_count':7,'expected_native_process_count':3,'reused_005_dependency_provider_count':154,'original_record_carriers_reused':True,'prior005_controls_changed':False,'same_finite_publisher':c['activation_branch'],'new_prospective_workflow_path':c['workflow_path'],'native006_pins':{role:h for role,(n,h) in pins.items()},'frozen_files':{n:{'sha256':sha(O/n),'bytes':(O/n).stat().st_size} for n in ['hosted_short_bundle_006.py','hosted-config.json.txt','research-serotine11-short-bundle-006.yml.txt','bootstrap-diff-from005.txt','workflow-diff-from005.txt','prepare_hosted006.py','README.md']},'syntax_check':'ast.parse only; no controller/bootstrap import or execution.','native_commands_run':[],'network_requests':[],'runtime_or_object_cache_restored':False,'api_mutations':[]}
jp(O/'static-preparation-006.json.txt',summary);print(json.dumps(summary,indent=2))
