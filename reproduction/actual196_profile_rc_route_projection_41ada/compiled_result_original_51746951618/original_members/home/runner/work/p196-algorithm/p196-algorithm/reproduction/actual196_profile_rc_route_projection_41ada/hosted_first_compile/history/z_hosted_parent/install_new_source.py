from pathlib import Path
import hashlib,json,os
R=Path('/workspace/scratch/41adaf5a294f');D=R/'profile_output_support';P=D/'compile_preparation';B=R/'anchored_successor_normalization/native/lean';target=B/'P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileOutputSupport.lean'
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
review_path=Path('/tmp/p196_z_compile_operations_independent_review/final_independent_review.json');review_raw=review_path.read_bytes();assert hashlib.sha256(review_raw).hexdigest()=='fb9a4350e39d69a85c273f75fe0e3218f0f47ec071196553dcdc57d7f1c2c7aa';review=json.loads(review_raw)
assert review['status']=='PASS_PROFILE_OUTPUT_SUPPORT_FIRST_COMPILE_OPERATIONS_REVIEW' and review['reviewed_commit']=='02be708e2ed4100c90bc82d783350ec95fa63d8e'
for name,key in [('first_compile_plan.json','plan_sha256'),('compile_new_module.py','harness_sha256'),('execution_inputs.json','execution_inputs_sha256'),('import_inventory.json','inventory_sha256')]:assert sha(P/name)==review[key]
assert sha(D/'source_packet/ProfileOutputSupport.lean.txt')==review['source_sha256']=='9a258782c2da703bf5d4ee077015375af9e9f63dec34d34c52317ae2ec07c6d9'
assert sha(D/'source_packet/independent_source_review.json')==review['source_review_sha256']
assert not target.exists() and not target.with_suffix('.olean').exists() and not (D/'compile_history').exists() and not (D/'harness').exists()
inputs=json.loads((P/'execution_inputs.json').read_bytes());before={row['path']:sha(Path(row['path'])) for row in inputs['protected_files']};assert len(before)==820 and all(before[row['path']]==row['sha256'] for row in inputs['protected_files'])
lean=R/'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean';checker=R/'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker';live=[]
for proc in Path('/proc').iterdir():
 if proc.name.isdigit():
  try:args=(proc/'cmdline').read_bytes().split(b'\x00')
  except (FileNotFoundError,PermissionError,ProcessLookupError):continue
  if args and args[0].decode(errors='replace') in [str(lean),str(checker)]:live.append(int(proc.name))
assert not live,live
copies=[(D/'source_packet/ProfileOutputSupport.lean.txt',target)]+[(P/name,D/'harness'/name) for name in ['compile_new_module.py','execution_inputs.json','endpoint_plan.json','import_inventory.json']]+[(review_path,D/'first_compile_operations_review.json'),(D/'source_packet/independent_source_review.json',D/'source_api_review.json')]
installed=[]
for src,dst in copies:
 raw=src.read_bytes();dst.parent.mkdir(parents=True,exist_ok=True)
 with dst.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
 assert dst.read_bytes()==raw;installed.append({'path':str(dst.relative_to(R)),'bytes':len(raw),'sha256':sha(dst)})
after={name:sha(Path(name)) for name in before};assert before==after
receipt={'schema':'p196-profile-output-support-first-compile-installation-v1','status':'EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL','review_sha256':sha(D/'first_compile_operations_review.json'),'prepared_commit':review['reviewed_commit'],'source_sha256':review['source_sha256'],'harness_sha256':review['harness_sha256'],'inputs_sha256':review['execution_inputs_sha256'],'installed':installed,'old_protected_rows':len(before),'old_protected_inputs_unchanged':True,'old_import_pairs_copied':0,'old_import_compiles':0,'old_import_replays':0,'compiler_calls':0,'checker_calls':0,'live_owned_proof_processes_before':live}
p=D/'first_compile_installation.json';raw=(json.dumps(receipt,indent=2)+'\n').encode()
with p.open('xb')as f:f.write(raw)
print(json.dumps({'status':receipt['status'],'installation_receipt_sha256':sha(p),'installed_files':len(installed),'protected_rows':len(before),'compiler_calls':0}))
