"""Source-only native004 preparation audit; no runner import, native, or network."""
from pathlib import Path
import ast, hashlib, json, re

R=Path(__file__).resolve().parent.parent;V=R/'verification'
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
J=lambda p:json.loads(Path(p).read_text())
checks,errors=0,[]
def ck(ok,label):
 global checks
 checks+=1
 if not ok:errors.append(label)

pins={
 'short-bundle-004-manifest.json':'8e545d68fc9985fd2cbc0c74d91d524e88b6976d14ddd088274543445fa1770b',
 'run_short_bundle_004.py':'a3ffe9b925a214b399b86873ebba006893fe6a0ff56c2640be424e08474742be',
 'short-bundle-004-seal.json':'92c2dccb87cdb5529896d79c41b99ac74953711e82cc8c0c653a96f7c8d6f19a',
 'short-bundle-004-imported-audit.lean.txt':'dc8116e6da3f969daef59769a9300a4505a2d0eb1e7c58e6653206435344ce76',
 'short-bundle-004-handoff.json':'973a3c15648922ca0aed8c8691576dbfc5a59677d717401b2edf3054c91b3712',
 'short-bundle-004-controller-diff.txt':'a929dc10d31a8a4ae7b4e91c9b88682b1c10c16771fd8026fbb44ec7b82a43f1',
}
for p,h in pins.items():ck(H(V/p)==h,'Frozen004 pin '+p)
base=V/'hosted003-run51658663634/artifact/original'
old=J(base/'short-bundle-003-manifest.json.txt');new=J(V/'short-bundle-004-manifest.json')
seal=J(V/'short-bundle-004-seal.json');handoff=J(V/'short-bundle-004-handoff.json')
ck(H(base/'short-bundle-003-manifest.json.txt')=='bd6c9d1b801aafe9a60ffce2f98d5a8100f0d276d37e9c4343d902ea23b530a0','Actually exercised003 original manifest')
ck(H(base/'run_short_bundle_003.py')=='a34db5b816a2d2e38faa7bd247ba155fe1a5b9341916b2a77afba1da7abce464','Actually exercised003 controller')
text=(base/'run_short_bundle_003.py').read_text()
replacements=[('sealed five-target bundle','sealed three-target bundle'),('short-bundle-003','short-bundle-004'),("    'FourEntryStrong', 'StrongEntryFrontier', 'IncomingFourPredecessorControl',\n    'Original1000Mod11Control', 'Original1000PredecessorControl']]","    'FourZero13DoubleGrowth', 'IncomingFourSecondZeroControl',\n    'IncomingFourSecondOneControl']]"),('06-full-imported-audit','04-full-imported-audit'),('06-endpoint-inventory-validation','04-endpoint-inventory-validation'),("len(plan['endpoint_inventory']) == 28","len(plan['endpoint_inventory']) == 15"),("len(plan['dependencies']) == 184","len(plan['dependencies']) == 153"),('Only these five targets;','Only these three targets;')]
for a,b in replacements:
 ck(a in text,'Declared limited delta '+a);text=text.replace(a,b)
controller=(V/'run_short_bundle_004.py').read_text()
ck(text==controller,'No other controller change');ast.parse(controller)
for field in ['policy','toolchain','toolchain_version','standard_imports','native_environment','project_namespaces','unbound_imports_permitted']:
 ck(new[field]==old[field],'Unchanged policy/runtime/import guard '+field)
od={x['module']:x for x in old['dependencies']};deps={x['module']:x for x in new['dependencies']};targets={x['module']:x for x in new['targets']}
ck(len(od)==184 and len(deps)==153 and set(deps)<=set(od),'Exact153 subset of184 accepted inputs')
for name,item in deps.items():ck(item==od[name],'Entire inherited dependency row unchanged '+name)
expected_modules=['P196.Direct196Nongrowth.'+x for x in ['FourZero13DoubleGrowth','IncomingFourSecondZeroControl','IncomingFourSecondOneControl']]
expected_hashes=['a2bd8b3a998938736b19267f0dfb50f1b9573976355cd9f82572b6c794bbf145','a7e0741219b0d44f5e9212c850da6d9309e6c2a98b85010aa9f86a7f47f7c17d','a8de782c52d1beaffbfe039e31571cbd7bfe0825f7ecc248b8e035403e162f59']
ck(list(targets)==expected_modules and [x['source_sha256'] for x in targets.values()]==expected_hashes,'Exact three requested targets in order')
all_names=[];counts=[]
for name,item in targets.items():
 p=Path(item['source_path']);source=p.read_text();code=re.sub(r'/\-.*?\-/',' ',source,flags=re.S)
 ck(H(p)==H(Path(str(p)+'.txt'))==item['source_sha256'] and p.stat().st_size==item['source_bytes'],'Frozen source and snapshot '+name)
 public=re.findall(r'^theorem\s+(\w+)',source,re.M);printed=re.findall(r'^#print axioms\s+(\w+)',source,re.M)
 full=['Direct196Nongrowth.'+name.split('.')[-1]+'.'+n for n in public]
 ck(public==printed and full==item['endpoints'],'Every public theorem audited '+name)
 ck(re.findall(r'^import (\S+)$',source,re.M)==item['imports'],'Actual direct source imports '+name)
 ck(not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',code,re.M),'No source proof escapes '+name)
 ck(item['verification_status']=='NOT_COMPILED_NOT_REPLAYED_NOT_AUDITED','Honest source-only status '+name)
 all_names.extend(full);counts.append(len(full))
audit=(V/'short-bundle-004-imported-audit.lean.txt').read_text()
ck(counts==[3,6,6] and len(all_names)==len(set(all_names))==15 and all_names==new['endpoint_inventory'],'Exact fifteen unique endpoints')
ck(re.findall(r'^import (\S+)$',audit,re.M)==expected_modules and re.findall(r'^#print axioms (\S+)$',audit,re.M)==all_names,'Exact combined imported audit')
known=set(deps)|set(targets)|{x['module'] for x in new['standard_imports']};seen=set()
for name,item in {**deps,**targets}.items():
 for dep in item['imports']:ck(dep in known,'Closed imported module '+name+' '+dep)
def visit(m):
 if m in seen or m not in deps and m not in targets:return
 seen.add(m)
 for dep in (deps[m] if m in deps else targets[m])['imports']:visit(dep)
for m in targets:visit(m)
ck(seen==set(deps)|set(targets),'Exact logical153-input/three-target closure')
for role,name in [('manifest','short-bundle-004-manifest.json'),('runner','run_short_bundle_004.py'),('audit','short-bundle-004-imported-audit.lean.txt')]:ck(seal[role+'_sha256']==pins[name],'Sealed '+role)
for p,key in [('prepare_short_bundle_004.py','preparation_script_sha256'),('short-bundle-004-source-preparation.json','source_preparation_sha256'),('short-bundle-004-static-preparation.json','static_preparation_sha256'),('short-bundle-004-controller-diff.txt','controller_diff_sha256')]:ck(H(V/p)==seal[key],'Sealed preparation artifact '+p)
ck(seal['targets']==3 and seal['endpoints']==handoff['endpoint_count']==15 and seal['accepted_dependencies']==handoff['accepted_dependency_count']==153,'Sealed target/endpoint/dependency counts')
for item in handoff['files']:ck(H(item['path'])==item['sha256'] and Path(item['path']).stat().st_size==item['bytes'],'Exact handoff file '+Path(item['path']).name)
prep=J(V/'short-bundle-004-source-preparation.json');static=J(V/'short-bundle-004-static-preparation.json')
ck(prep['targets']==new['targets'],'Source-preparation target bindings')
for item in prep['original_sources']:ck(H(item['path'])==item['sha256'],'Reviewed original source preserved')
ck(prep['source_reviews']==handoff['source_reviews'],'Same two source-review references')
for item in handoff['source_reviews']:ck(H(item['path'])==item['sha256'],'Exact source-review receipt '+Path(item['path']).name)
ck(handoff['source_reviews'][0]['sha256']=='635b5bb99a909c8c8c422994123dad7009c9e8a1049101dfd11bc67e9f14bda9' and handoff['source_reviews'][1]['sha256']=='196957bf7b1a87859c5297de26ca354a055f1852974735509bff212e8d28bf71','Specified independent source-review identities')
intake_path=V/'hosted003-run51658663634/accepted-cache-intake.json';intake=J(intake_path)
ck(H(intake_path)==handoff['actual003_intake_sha256']=='df374c79b86ef03210d607cbbb52c555ed8c89e6dbe83c246101767c40dae8fa','Recovered original003 intake identity')
ck(intake['status']=='EXACT_SOURCE_OBJECT_INTAKE_OF_ORIGINAL_PASSED_GATE' and intake['run_id']==51658663634 and intake['source_commit']=='dd7e4c724003270a568657e489eaad1923d8496b','Original003 acceptance scope')
ck(intake['original_bundle_result_sha256']==H(base.parent/'attempt/bundle-result.json') and intake['original_hosted_result_sha256']==H(base.parent/'hosted-result.json'),'Original actual-result binding')
provenance=new['accepted_dependency_provenance']['original003_actual_gate']
ck(provenance['sha256']==H(intake_path) and provenance['new003_targets_imported_by_this_plan']==[],'No newly accepted003 target silently imported')
ck(seal['new_targets_accepted'] is False and static['new_targets_accepted'] is False and new['native_commands_run']==seal['native_commands_run']==handoff['native_commands_run']==prep['native_commands_run']==static['native_commands_run']==[],'No premature004 acceptance or execution claim')
ck(new['execution_route']=='HOSTED_EXACT_ACCEPTED_BYTES_RESTORATION' and 'NOT_ATTEMPTED' in new['local_dependency_materialization'] and static['local_dependency_cache_rebuilt_or_materialized'] is False,'Explicit hosted restoration requirement')
ck(static['expected_native_process_count_after_allocation']==7,'Three compiles plus three replays plus one audit')
print(json.dumps({'status':'PASS_SOURCE_ONLY_NATIVE004_PREPARATION_REVIEW' if not errors else 'FAILED_NATIVE004_PREPARATION_REVIEW','checks':checks,'errors':errors,'frozen_pins':pins,'target_modules':expected_modules,'target_endpoint_counts':counts,'endpoint_inventory':all_names,'logical_dependency_count':153,'all153_dependency_rows_unchanged':True,'expected_native_stages':7,'controller_changes':replacements,'original003_intake_sha256':H(intake_path),'source_reviews':handoff['source_reviews'],'local_dependency_objects_opened_or_reconstructed':[],'native_commands_run':[],'arithmetic_experiments_run':[],'network_requests_run':[],'ref_or_workflow_actions':[]},indent=2))
raise SystemExit(0 if not errors else 1)
