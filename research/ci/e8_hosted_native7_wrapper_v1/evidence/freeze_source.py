from pathlib import Path
import subprocess,json,hashlib
r=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native/repo');root=r.parent
base='7ead1da10229488343804ec8431b1a69921286b9';bundlebase='d788998ed6ac44d7ec5c3549ab48990e47ec417d';name='e8-native-0007';branch='e8-native-source/'+name
plan=r/'research/ci/e8_prefix_certificate_recovery/native7_source_pins.json'
assert hashlib.sha256(plan.read_bytes()).hexdigest()=='213e10f52c29a9035778366bec8ca7cd2816ae711d5a77f8bfd1dd7697a66583'
j=json.loads(plan.read_text());assert len(j['target_order'])==33 and j['native_input']['pairs']==249
checks={}
for rel in ['validation/native7-source-metadata-final/catalog-write.receipt.json','validation/native7-source-metadata-final/catalog-check.receipt.json','validation/native7-source/maintenance-tests.receipt.json','validation/native7-source-metadata-final/canonical-changed.receipt.json']:
 p=root/rel;d=json.loads(p.read_text());assert d['exit_code']==0;checks[rel]={'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size}
for item in list(j['modules'].values())+j['evidence']+j['support_files']:
 p=r/item['path'];assert p.is_file() and not p.is_symlink();assert p.stat().st_size==item['bytes'];assert hashlib.sha256(p.read_bytes()).hexdigest()==item['sha256']
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=r,text=True).strip()==base
paths=sorted(set(subprocess.check_output(['git','diff','--name-only','HEAD'],cwd=r,text=True).splitlines()+subprocess.check_output(['git','ls-files','--others','--exclude-standard'],cwd=r,text=True).splitlines()))
allowed=['docs/FILE_INDEX.md','docs/FORMALIZATION_BACKLOG.md','docs/catalog/','docs/ARCHIVE_CONTENTS.md','research/checkpoints/e8-prefix-certificate-recovery/','research/ci/e8_prefix_certificate_recovery/']
assert paths and all(any(x==a or (a.endswith('/') and x.startswith(a)) for a in allowed) for x in paths),paths
assert subprocess.run(['git','show-ref','--verify','--quiet','refs/heads/'+branch],cwd=r).returncode==1
subprocess.run(['git','switch','-c',branch],cwd=r,check=True,capture_output=True)
subprocess.run(['git','add','--',*paths],cwd=r,check=True)
c=subprocess.run(['git','commit','-m','research: prepare next32 source ranges and closed-inverse depth3 leaf'],cwd=r,text=True,capture_output=True,check=True)
assert not subprocess.check_output(['git','status','--porcelain'],cwd=r,text=True).strip()
commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=r,text=True).strip();tree=subprocess.check_output(['git','rev-parse','HEAD^{tree}'],cwd=r,text=True).strip()
o=root/'source-freezes'/name;o.mkdir(parents=True,exist_ok=False)
bundle=o/(name+'.bundle');subprocess.run(['git','bundle','create','--version=2',str(bundle),'refs/heads/'+branch,'^'+bundlebase],cwd=r,check=True,capture_output=True)
bsha=hashlib.sha256(bundle.read_bytes()).hexdigest()
(o/'changed_paths.json').write_text(json.dumps(paths,indent=2)+'\n')
result={'schema':'e8-unexecuted-source-freeze-v1','status':'SOURCE_FROZEN_PROOF_GATE_NOT_RUN','planned_run_label':name,'local_branch':branch,'source_commit':commit,'source_tree':tree,'source_plan_path':'research/ci/e8_prefix_certificate_recovery/native7_source_pins.json','source_plan_sha256':hashlib.sha256(plan.read_bytes()).hexdigest(),'source_plan_bytes':plan.stat().st_size,'bundle_base_commit':bundlebase,'bundle_path':str(bundle),'bundle_sha256':bsha,'bundle_bytes':bundle.stat().st_size,'changed_paths':paths,'prelaunch_validation_receipts':checks,'prior_failed_maintenance_attempts':[],'native_context_status':'NOT_CREATED_REQUIRES_ACTUAL_HOST_JOB_AND_PATHS','new_targets':33,'new_printed_endpoints':33,'reused_pairs':249,'new_proof_modules':33,'original_literal_modules':0,'Lean_proof_calls':0,'checker_calls':0,'graph_queries':0,'commit_output':c.stdout}
(o/'freeze_receipt.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ['changed_paths','commit_output']}))
print('changed_path_count',len(paths))

