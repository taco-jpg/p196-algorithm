from pathlib import Path
import hashlib,json,os
R=Path('/workspace/scratch/41adaf5a294f');D=R/'third_preimage_minimization_0001/explicit_private_recursion_repair_0001/first_compile';P=D/'compile_preparation';B=R/'anchored_successor_normalization/native/lean';target=B/'P196/FoldedDFAMonitor/NativeRefinements/ThirdPreimageMinimization0001.lean'
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
contract_path=P/'first_compile_contract.json';contract_raw=contract_path.read_bytes();assert hashlib.sha256(contract_raw).hexdigest()=='10f41fa50028d8fa22f9fc1b38d9473e3f833586d3d37560afe944b09a934b66';contract=json.loads(contract_raw)
assert contract['schema']=='p196-third-preimage-minimization-0001-explicit-private-recursion-repair1-first-compile-new-compile-contract-v1' and contract['status']=='BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION' and contract['source_boundary_commit']=='c44126c416f171ceb0ec03395534def734c4a187'
assert isinstance(contract['source_review_sha256'],str) and len(contract['source_review_sha256'])==64 and contract['source_review_status']=='PASS_THIRD_PREIMAGE_MINIMIZATION0001_EXPLICIT_PRIVATE_RECURSION_REPAIR1_SOURCE_API' and type(contract['protected_paths']) is int and contract['protected_paths']==35
for name,key in [('harness/compile_new_module.py','harness_sha256'),('harness/execution_inputs.json','execution_inputs_sha256'),('harness/import_inventory.json','inventory_sha256'),('harness/endpoint_plan.json','endpoint_plan_sha256')]:assert sha(P/name)==contract[key]
assert sha(P/'ThirdPreimageMinimization0001.lean.txt')==contract['source_sha256']=='7accdf39580a6f53b3d9eab3c4ab25504aac6a64357cbe646351ec1e40b91c44'
assert sha(P/'independent_source_API_review.json')==contract['source_review_sha256']
assert not target.exists() and not target.with_suffix('.olean').exists() and not (D/'compile_history').exists() and not (D/'harness').exists()
inputs=json.loads((P/'harness/execution_inputs.json').read_bytes());before={row['path']:sha(Path(row['path'])) for row in inputs['protected_files']};assert len(before)==contract['protected_paths'] and all(before[row['path']]==row['sha256'] for row in inputs['protected_files'])
lean=R/'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean';checker=R/'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker';live=[]
for proc in Path('/proc').iterdir():
 if proc.name.isdigit():
  try:args=(proc/'cmdline').read_bytes().split(b'\x00')
  except (FileNotFoundError,PermissionError,ProcessLookupError):continue
  if args and args[0].decode(errors='replace') in [str(lean),str(checker)]:live.append(int(proc.name))
assert not live,live
copies=[(P/'ThirdPreimageMinimization0001.lean.txt',target)]+[(P/'harness'/name,D/'harness'/name) for name in ['compile_new_module.py','execution_inputs.json','endpoint_plan.json','import_inventory.json']]+[(contract_path,D/'first_compile_contract.json'),(P/'independent_source_API_review.json',D/'source_api_review.json')]
installed=[]
for src,dst in copies:
 raw=src.read_bytes();dst.parent.mkdir(parents=True,exist_ok=True)
 if dst==D/'source_api_review.json':
  assert dst.is_file() and not dst.is_symlink() and dst.read_bytes()==raw
 else:
  with dst.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
 assert dst.read_bytes()==raw;installed.append({'path':str(dst.relative_to(R)),'bytes':len(raw),'sha256':sha(dst)})
after={name:sha(Path(name)) for name in before};assert before==after
receipt={'schema':'p196-third-preimage-minimization-0001-explicit-private-recursion-repair1-first-compile-first-compile-installation-v1','status':'EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL','compile_contract_sha256':sha(D/'first_compile_contract.json'),'prepared_commit':contract['source_boundary_commit'],'source_sha256':contract['source_sha256'],'harness_sha256':contract['harness_sha256'],'inputs_sha256':contract['execution_inputs_sha256'],'installed':installed,'old_protected_rows':len(before),'old_protected_inputs_unchanged':True,'old_import_pairs_copied':0,'old_import_compiles':0,'old_import_replays':0,'compiler_calls':0,'checker_calls':0,'live_owned_proof_processes_before':live}
p=D/'first_compile_installation.json';raw=(json.dumps(receipt,indent=2)+'\n').encode()
with p.open('xb')as f:f.write(raw)
print(json.dumps({'status':receipt['status'],'installation_receipt_sha256':sha(p),'installed_files':len(installed),'protected_rows':len(before),'compiler_calls':0}))
