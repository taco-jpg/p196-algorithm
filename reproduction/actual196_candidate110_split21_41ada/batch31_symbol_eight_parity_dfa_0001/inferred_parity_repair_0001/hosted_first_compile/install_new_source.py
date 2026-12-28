from pathlib import Path
import hashlib,json,os
R=Path('/workspace/scratch/41adaf5a294f');D=R/'batch31_symbol_eight_parity_dfa_0001/inferred_parity_repair_0001/first_compile';P=D/'compile_preparation';B=R/'anchored_successor_normalization/native/lean';target=B/'P196/FoldedDFAMonitor/NativeRefinements/Batch31SymbolEightParityDFA0001.lean'
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
contract_path=P/'first_compile_contract.json';contract_raw=contract_path.read_bytes();assert hashlib.sha256(contract_raw).hexdigest()=='666b834f361922b96ea6293f835506dda9cd94e83fd618149d223ad47aa51019';contract=json.loads(contract_raw)
assert contract['schema']=='p196-batch31-symbol-eight-parity-dfa-0001-inferred-parity-repair1-first-compile-new-compile-contract-v1' and contract['status']=='BOUND_16_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION' and contract['source_boundary_commit']=='f05b6396897d672ffce0e9e92943f281b5148c9b'
assert isinstance(contract['source_review_sha256'],str) and len(contract['source_review_sha256'])==64 and contract['source_review_status']=='PASS_CANONICAL_INFERRED_PARITY_REPAIR1_SOURCE_API' and type(contract['protected_paths']) is int and contract['protected_paths']==44
for name,key in [('harness/compile_new_module.py','harness_sha256'),('harness/execution_inputs.json','execution_inputs_sha256'),('harness/import_inventory.json','inventory_sha256'),('harness/endpoint_plan.json','endpoint_plan_sha256')]:assert sha(P/name)==contract[key]
assert sha(P/'Batch31SymbolEightParityDFA0001.lean.txt')==contract['source_sha256']=='5462ede18c30957088ae63486b332afc5db5e1377b6f732e14e21b7fba0f1418'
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
copies=[(P/'Batch31SymbolEightParityDFA0001.lean.txt',target)]+[(P/'harness'/name,D/'harness'/name) for name in ['compile_new_module.py','execution_inputs.json','endpoint_plan.json','import_inventory.json']]+[(contract_path,D/'first_compile_contract.json'),(P/'independent_source_API_review.json',D/'source_api_review.json')]
installed=[]
for src,dst in copies:
 raw=src.read_bytes();dst.parent.mkdir(parents=True,exist_ok=True)
 if dst==D/'source_api_review.json':
  assert dst.is_file() and not dst.is_symlink() and dst.read_bytes()==raw
 else:
  with dst.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
 assert dst.read_bytes()==raw;installed.append({'path':str(dst.relative_to(R)),'bytes':len(raw),'sha256':sha(dst)})
after={name:sha(Path(name)) for name in before};assert before==after
receipt={'schema':'p196-batch31-symbol-eight-parity-dfa-0001-inferred-parity-repair1-first-compile-first-compile-installation-v1','status':'EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL','compile_contract_sha256':sha(D/'first_compile_contract.json'),'prepared_commit':contract['source_boundary_commit'],'source_sha256':contract['source_sha256'],'harness_sha256':contract['harness_sha256'],'inputs_sha256':contract['execution_inputs_sha256'],'installed':installed,'old_protected_rows':len(before),'old_protected_inputs_unchanged':True,'old_import_pairs_copied':0,'old_import_compiles':0,'old_import_replays':0,'compiler_calls':0,'checker_calls':0,'live_owned_proof_processes_before':live}
p=D/'first_compile_installation.json';raw=(json.dumps(receipt,indent=2)+'\n').encode()
with p.open('xb')as f:f.write(raw)
print(json.dumps({'status':receipt['status'],'installation_receipt_sha256':sha(p),'installed_files':len(installed),'protected_rows':len(before),'compiler_calls':0}))
