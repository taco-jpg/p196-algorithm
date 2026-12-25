from pathlib import Path
import hashlib,json,os
R=Path('/workspace/scratch/41adaf5a294f');D=R/'profile_rank_soundness/first_compile';P=D/'prepared_source';B=R/'anchored_successor_normalization/native/lean';target=B/'P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileRankSoundness.lean'
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
REVIEW_SHA = '15de2bad1dcb9657db30a941a1fb77ae334214b4e65d27fca4aa933af89ac553'
if not isinstance(REVIEW_SHA, str) or len(REVIEW_SHA) != 64 or any(c not in '0123456789abcdef' for c in REVIEW_SHA):
 raise RuntimeError('Independent rank-soundness compile operations review is unbound')
review_path=Path('/tmp/p196_rank_soundness_compile_operations_independent_review/final_independent_review.json');review_raw=review_path.read_bytes();assert hashlib.sha256(review_raw).hexdigest()==REVIEW_SHA;review=json.loads(review_raw)
assert review['status']=='PASS_PROFILE_RANK_SOUNDNESS_FIRST_COMPILE_SOURCE' and review['reviewed_commit']=='7d2fa2c064c4f7082c0c0a1454931c265c4205dc'
for name,key in [('first_compile_plan.json','plan_sha256'),('harness/compile_new_module.py','harness_sha256'),('harness/execution_inputs.json','execution_inputs_sha256'),('harness/import_inventory.json','inventory_sha256')]:assert sha(P/name)==review[key]
assert sha(P/'ProfileRankSoundness.lean.txt')==review['source_sha256']=='273cd6adcdad1ceb9dbf75d4834998d6422757011621a0e611b613490a6cb059'
assert sha(P/'independent_source_review.json')==review['source_review_sha256']
assert not target.exists() and not target.with_suffix('.olean').exists() and not (D/'compile_history').exists() and not (D/'harness').exists()
inputs=json.loads((P/'harness/execution_inputs.json').read_bytes());before={row['path']:sha(Path(row['path'])) for row in inputs['protected_files']};assert len(before)==819 and all(before[row['path']]==row['sha256'] for row in inputs['protected_files'])
lean=R/'anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean';checker=R/'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker';live=[]
for proc in Path('/proc').iterdir():
 if proc.name.isdigit():
  try:args=(proc/'cmdline').read_bytes().split(b'\x00')
  except (FileNotFoundError,PermissionError,ProcessLookupError):continue
  if args and args[0].decode(errors='replace') in [str(lean),str(checker)]:live.append(int(proc.name))
assert not live,live
copies=[(P/'ProfileRankSoundness.lean.txt',target)]+[(P/'harness'/name,D/'harness'/name) for name in ['compile_new_module.py','execution_inputs.json','endpoint_plan.json','import_inventory.json']]+[(review_path,D/'first_compile_operations_review.json'),(P/'independent_source_review.json',D/'source_api_review.json')]
installed=[]
for src,dst in copies:
 raw=src.read_bytes();dst.parent.mkdir(parents=True,exist_ok=True)
 with dst.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
 assert dst.read_bytes()==raw;installed.append({'path':str(dst.relative_to(R)),'bytes':len(raw),'sha256':sha(dst)})
after={name:sha(Path(name)) for name in before};assert before==after
receipt={'schema':'p196-profile-rank-soundness-first-compile-installation-v1','status':'EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL','review_sha256':sha(D/'first_compile_operations_review.json'),'prepared_commit':review['reviewed_commit'],'source_sha256':review['source_sha256'],'harness_sha256':review['harness_sha256'],'inputs_sha256':review['execution_inputs_sha256'],'installed':installed,'old_protected_rows':len(before),'old_protected_inputs_unchanged':True,'old_import_pairs_copied':0,'old_import_compiles':0,'old_import_replays':0,'compiler_calls':0,'checker_calls':0,'live_owned_proof_processes_before':live}
p=D/'first_compile_installation.json';raw=(json.dumps(receipt,indent=2)+'\n').encode()
with p.open('xb')as f:f.write(raw)
print(json.dumps({'status':receipt['status'],'installation_receipt_sha256':sha(p),'installed_files':len(installed),'protected_rows':len(before),'compiler_calls':0}))
