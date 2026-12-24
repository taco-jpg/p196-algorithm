"""Prepare only the fixed three-target hosted gate. No native execution."""
from pathlib import Path
from datetime import datetime, timezone
import argparse, ast, copy, difflib, hashlib, json, os, re, sys
ROOT=Path(__file__).resolve().parent.parent
V=ROOT/'verification'
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def check(p,h):assert digest(p)==h,str(p)
def save(p,data):
 p.parent.mkdir(parents=True,exist_ok=True)
 t=p.with_name(p.name+'.new')
 with t.open('xb') as f:f.write(data);f.flush();os.fsync(f.fileno())
 try:os.link(t,p)
 finally:t.unlink()
def jsave(p,d):save(p,(json.dumps(d,indent=2)+'\n').encode())
pa=argparse.ArgumentParser(description=__doc__)
pa.add_argument('--zero13-review',required=True)
args=pa.parse_args()
priorpath=V/'short-bundle-003-manifest.json'
runnerpath=V/'run_short_bundle_003.py'
seal003=V/'short-bundle-003-seal.json'
actualpath=V/'hosted003-run51658663634/accepted-cache-intake.json'
reviewzero=Path(args.zero13_review)
reviewcontrols=ROOT/'review/fixed_second_controls_source_review_long_nongrowth_entry_001.json'
pins={priorpath:'bd6c9d1b801aafe9a60ffce2f98d5a8100f0d276d37e9c4343d902ea23b530a0',runnerpath:'a34db5b816a2d2e38faa7bd247ba155fe1a5b9341916b2a77afba1da7abce464',seal003:'fba423ae27fa63de86476f1716e509fcd2729ab2675790fcf95682eb510c0ad0',actualpath:'df374c79b86ef03210d607cbbb52c555ed8c89e6dbe83c246101767c40dae8fa',reviewzero:'635b5bb99a909c8c8c422994123dad7009c9e8a1049101dfd11bc67e9f14bda9',reviewcontrols:'196957bf7b1a87859c5297de26ca354a055f1852974735509bff212e8d28bf71'}
for p,h in pins.items():check(p,h)
prior=load(priorpath);actual=load(actualpath)
assert actual['status']=='EXACT_SOURCE_OBJECT_INTAKE_OF_ORIGINAL_PASSED_GATE'
assert actual['original_frozen_manifest_sha256']==pins[priorpath]
assert actual['original_controller_sha256']==pins[runnerpath]
assert actual['source_commit']=='dd7e4c724003270a568657e489eaad1923d8496b'
assert actual['artifact_sha256']=='24bb0088024a3b73ce25bbb724fd2c3b2f12727198de27a8f0ad44afe88fe982'
assert actual['endpoint_count']==28 and actual['original_native_process_count']==11 and actual['original_native_wall_seconds']<=60
assert actual['native_commands_run_by_intake']==[] and actual['imported_audit']['exit_code']==0
assert set(actual['imported_audit']['endpoint_axioms'])==set(prior['endpoint_inventory'])
assert all(set(ax)<=set(prior['policy']['allowed_axioms']) for ax in actual['imported_audit']['endpoint_axioms'].values())
assert load(reviewzero)['status']=='PASS_SOURCE_ONLY_SEMANTIC_API_REVIEW_RECONSTRUCTED_AFTER_RESET'
recover=V/'fixed-second-controls-recovery-001'
specs=[('FourZero13DoubleGrowth',ROOT/'P196/Direct196Nongrowth/FourZero13DoubleGrowth.lean.txt','a2bd8b3a998938736b19267f0dfb50f1b9573976355cd9f82572b6c794bbf145',3),('IncomingFourSecondZeroControl',recover/'second-zero/P196/Direct196Nongrowth/IncomingFourSecondZeroControl.lean.txt','a7e0741219b0d44f5e9212c850da6d9309e6c2a98b85010aa9f86a7f47f7c17d',6),('IncomingFourSecondOneControl',recover/'second-one/P196/Direct196Nongrowth/IncomingFourSecondOneControl.lean.txt','a8de782c52d1beaffbfe039e31571cbd7bfe0825f7ecc248b8e035403e162f59',6)]
assert load(reviewzero)['source_sha256']==specs[0][2]
for row in specs[1:]:assert row[2] in reviewcontrols.read_text()
targets=[];endpoints=[];snapshots=[]
for name,src,sha,count in specs:
 check(src,sha);text=src.read_text();mod='P196.Direct196Nongrowth.'+name
 names=re.findall(r'^theorem\s+(\w+)',text,re.M)
 assert names==re.findall(r'^#print axioms\s+(\w+)',text,re.M) and len(names)==count
 assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',text)
 eps=['Direct196Nongrowth.'+name+'.'+n for n in names]
 path=V/'short-bundle-004-sources'/(mod.replace('.','/')+'.lean')
 targets.append({'module':mod,'source_path':str(path),'source_sha256':sha,'source_bytes':src.stat().st_size,'imports':re.findall(r'^import\s+(\S+)',text,re.M),'object_relative_path':mod.replace('.','/')+'.olean','endpoints':eps,'verification_status':'NOT_COMPILED_NOT_REPLAYED_NOT_AUDITED'})
 snapshots.append((src,path));endpoints+=eps
assert len(endpoints)==len(set(endpoints))==15
catalog={d['module']:d for d in prior['dependencies']};std={d['module'] for d in prior['standard_imports']};seen=set()
def walk(n):
 if n in seen or n in std:return
 assert n in catalog,n
 seen.add(n)
 for c in catalog[n]['imports']:walk(c)
for t in targets:
 for n in t['imports']:walk(n)
assert len(seen)==153 and all(n.startswith('P196.') for n in seen)
deps=[copy.deepcopy(catalog[n]) for n in sorted(seen)]
# END_PART_ONE
old=runnerpath.read_text();runner=old.replace('short-bundle-003','short-bundle-004')
runner=runner.replace('sealed five-target bundle','sealed three-target bundle')
block="    'FourEntryStrong', 'StrongEntryFrontier', 'IncomingFourPredecessorControl',\n    'Original1000Mod11Control', 'Original1000PredecessorControl']]"
assert runner.count(block)==1
runner=runner.replace(block,"    'FourZero13DoubleGrowth', 'IncomingFourSecondZeroControl',\n    'IncomingFourSecondOneControl']]")
for before,after in [('06-full-imported-audit','04-full-imported-audit'),('06-endpoint-inventory-validation','04-endpoint-inventory-validation'),("len(plan['endpoint_inventory']) == 28","len(plan['endpoint_inventory']) == 15"),("len(plan['dependencies']) == 184","len(plan['dependencies']) == 153"),('Only these five targets;','Only these three targets;')]:
 assert before in runner
 runner=runner.replace(before,after)
ast.parse(runner)
audit='\n'.join('import '+t['module'] for t in targets)+'\n\n'+'\n'.join('#print axioms '+n for n in endpoints)+'\n'
paths={k:V/v for k,v in {'runner':'run_short_bundle_004.py','audit':'short-bundle-004-imported-audit.lean.txt','diff':'short-bundle-004-controller-diff.txt','sources':'short-bundle-004-source-preparation.json','manifest':'short-bundle-004-manifest.json','static':'short-bundle-004-static-preparation.json','seal':'short-bundle-004-seal.json','handoff':'short-bundle-004-handoff.json'}.items()}
outputs=list(paths.values())+[q for _,dst in snapshots for q in [dst,Path(str(dst)+'.txt')]]
assert all(not p.exists() for p in outputs),'Refusing existing preparation outputs'
for src,dst in snapshots:
 save(dst,src.read_bytes());save(Path(str(dst)+'.txt'),src.read_bytes())
save(paths['runner'],runner.encode());save(paths['audit'],audit.encode())
diff=''.join(difflib.unified_diff(old.splitlines(True),runner.splitlines(True),fromfile='accepted-original/run_short_bundle_003.py',tofile='prepared/run_short_bundle_004.py'))
save(paths['diff'],diff.encode());now=datetime.now(timezone.utc).isoformat()
reviews=[{'path':str(p),'sha256':pins[p]} for p in [reviewzero,reviewcontrols]]
jsave(paths['sources'],{'status':'THREE_TARGET_SOURCES_ONLY_NO_NATIVE_ACCEPTANCE','prepared_at_utc':now,'targets':targets,'original_sources':[{'path':str(p),'sha256':h,'endpoints':n} for _,p,h,n in specs],'source_reviews':reviews,'endpoint_count':15,'native_commands_run':[]})
manifest={'schema':'p196-fixed-short-native-bundle-v4','status':'PINNED_NOT_ALLOCATED_NOT_RUN','target_verification_status':'ALL_THREE_NEW_TARGETS_NOT_YET_COMPILED','prepared_at_utc':now,'allocation_request':None,'checkpoint_root':str(ROOT),'execution_route':'HOSTED_EXACT_ACCEPTED_BYTES_RESTORATION','targets':targets,'endpoint_inventory':endpoints,'dependencies':deps,'standard_imports':copy.deepcopy(prior['standard_imports']),'toolchain':copy.deepcopy(prior['toolchain']),'toolchain_version':prior['toolchain_version'],'native_environment':{'LEAN_NUM_THREADS':'1','KERNEL_REPLAY_JOBS':'1'},'project_namespaces':['P196.','P196Research13.'],'unbound_imports_permitted':False,'policy':copy.deepcopy(prior['policy']),'audit_source':{'path':str(paths['audit']),'sha256':digest(paths['audit'])},'prepared_source_snapshot_record':{'path':str(paths['sources']),'sha256':digest(paths['sources'])},'accepted_dependency_provenance':{'exact_logical_subset_of_original003_inputs':{'manifest_path':str(priorpath),'sha256':pins[priorpath],'selected_module_count':153,'original_dependency_count':184},'original003_actual_gate':{'intake_path':str(actualpath),'sha256':pins[actualpath],'run_id':actual['run_id'],'source_commit':actual['source_commit'],'native_process_count':11,'original_full_gate_endpoint_count':28,'new003_targets_imported_by_this_plan':[]}},'local_dependency_materialization':'NOT_ATTEMPTED. Inherited paths are binding metadata only until hosted path-only relocation restores exact accepted bytes.','native_commands_run':[]}
jsave(paths['manifest'],manifest)
jsave(paths['static'],{'schema':'p196-native004-static-preparation-v1','status':'PREPARED_ONLY_NO_NATIVE_EXECUTION','prepared_at_utc':now,'manifest_sha256':digest(paths['manifest']),'controller_sha256':digest(paths['runner']),'audit_sha256':digest(paths['audit']),'controller_diff_sha256':digest(paths['diff']),'syntax_check':'Python ast.parse only; controller not imported or executed.','preparation_command':[sys.executable,*sys.argv],'target_count':3,'endpoint_count':15,'logical_accepted_dependency_count':153,'expected_native_process_count_after_allocation':7,'dependency_pins_equal_original003_subset':True,'source_and_archive_snapshots_equal':True,'complete_theorem_print_axioms_inventory':True,'new_targets_accepted':False,'local_dependency_cache_rebuilt_or_materialized':False,'native_commands_run':[],'arithmetic_experiments_run':[],'preserved_original003_manifest_sha256':pins[priorpath],'preserved_original003_runner_sha256':pins[runnerpath],'preserved_original003_seal_sha256':pins[seal003]})
jsave(paths['seal'],{'schema':'p196-short-bundle-seal-v4','prepared_at_utc':now,'manifest_path':str(paths['manifest']),'manifest_sha256':digest(paths['manifest']),'runner_path':str(paths['runner']),'runner_sha256':digest(paths['runner']),'audit_sha256':digest(paths['audit']),'preparation_script_sha256':digest(Path(__file__)),'source_preparation_sha256':digest(paths['sources']),'static_preparation_sha256':digest(paths['static']),'controller_diff_sha256':digest(paths['diff']),'preserved_prior_plan_seal_sha256':pins[seal003],'accepted_input_receipts':[{'sha256':pins[actualpath],'scope':'Original003 completed gate binding inherited accepted inputs; no newly accepted004 target.'}],'targets':3,'endpoints':15,'accepted_dependencies':153,'new_targets_accepted':False,'native_commands_run':[],'status':'PREPARED_NO_ALLOCATION_NO_NATIVE_EXECUTION_HOSTED_RESTORATION_REQUIRED'})
for p,h in pins.items():check(p,h)
jsave(paths['handoff'],{'schema':'p196-native004-handoff-v1','status':'SOURCE_ONLY_SEALED_NOT_RUN','targets':[{'module':t['module'],'source_sha256':t['source_sha256'],'endpoint_count':len(t['endpoints'])} for t in targets],'endpoint_count':15,'accepted_dependency_count':153,'files':[{'path':str(p),'sha256':digest(p),'bytes':p.stat().st_size} for p in outputs if p!=paths['handoff']],'source_reviews':reviews,'original003_input_manifest_sha256':pins[priorpath],'actual003_intake_sha256':pins[actualpath],'execution_route':manifest['execution_route'],'native_commands_run':[]})
print(json.dumps({k:{'path':str(p),'sha256':digest(p)} for k,p in paths.items()}))
