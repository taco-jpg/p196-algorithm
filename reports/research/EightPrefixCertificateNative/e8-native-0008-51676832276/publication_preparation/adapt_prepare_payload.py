from pathlib import Path
import ast,difflib,hashlib,json
N=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native');T=N/'tooling/native8_result_publication_v1'
old=(N/'tooling/native7_result_publication_v1/prepare_payload.py').read_text();s=old
for a,b in [('native7','native8'),('0007','0008'),('51669797786','51676832276'),('1614fb348bec39d07a529f778e5b98355080436e2aee5d0c465d32daa62c30ab','8dad429d9a251b95f5e41b3e065da905d017397fedfa3e12787ad8a1659a689a'),("==33","==34"),('ORIGINAL_FILES_17801698486.host_restore_02_fresh.json','ORIGINAL_FILES_17805870790.json'),('accepted249','accepted282'),('baseline249','baseline282'),('befe49e5038977e6d1394a6130e2a66271dabe4edafd31f630199f51e4d41746','76f4d8dc145d000e4561946b258f562bacffdf5537b2fd8563d4df4ffce265a4'),('7165010','7771755'),('aae27ae9600fe32621f4ff6393fe3946e45fd9ff','fbd1e03fdad844e29ccdc5f978cf1bbca7ab2c12'),('e36935425d4cdc0a6aacba67baa6edb7d4d12280','6735a97182069e8efd1fbcf5a3f63014d566e112')]:
 assert a in s,a;s=s.replace(a,b)
start=s.index("copy(N/'tooling/native8_result_audit_v1/COMPACT_CONTINUITY_RECORD.json'");end=s.index('for name in [',start)
s=s[:start]+"copy(N/'tooling/native8_result_audit_v1/ORIGINAL_RESULT_AUDIT.json',Path('reviews/periodic_gluing_actual_result_audit.json'),'9dbf09e2b8aeec7ea797ff64773591bba52329ef0fa40e817e944aeea723e20f')\n"+s[end:]
start=s.index('for name in [',s.index("copy(N/'tooling/native8_result_audit_v1/ORIGINAL_RESULT_AUDIT.json'"));end=s.index("copy(R/'original_upload_receipt",start)
names=['ACTUAL_RESULT_INSPECTION.json','RECOVERY_RECEIPT.json','RECOVERY_HANDOFF.json','RECOVERY_EXPECTATIONS.json','INITIAL_TERMINAL_HANDOFF.json','TRANSPORT_CROSSCHECK.json','RECOVERY_SOURCE_FREEZE.json','PREPARATION_RECEIPT.json','PREPARATION_FAILURE_01.json','PRE_TERMINAL_READER_PREPARATION.json','RECOVERY_STARTED.json','DOWNLOAD_STARTED_17805022991.json','DOWNLOAD_STARTED_17805870790.json','DOWNLOAD_RECEIPT_17805022991.json','DOWNLOAD_RECEIPT_17805870790.json','ORIGINAL_FILES_17805022991.json','ORIGINAL_FILES_17805870790.json','terminal_run.json','terminal_jobs.json','terminal_artifacts.json','terminal_job.log','recover_original_artifacts.py','recover_original_artifacts.TEMPLATE_ONLY.py','inspect_original_result.py']
s=s[:start]+'for name in '+repr(names)+":\n copy(R/name,Path('recovery')/name)\nfor src in sorted((R/'polls').iterdir()):\n if src.is_file():copy(src,Path('recovery/polls')/src.name)\n"+s[end:]
start=s.index("copy(N/'tooling/native8_publication_parent_restore_v1");end=s.index("archive=O/",start)
extra="""copy(O/'native_context.json',Path('native_context.json'),master['native_context_sha256'])
for src in sorted((N/'tooling/native8_activation_v1').iterdir()):
 if src.is_file():copy(src,Path('activation')/src.name)
for name in ['PUBLICATION_RECEIPT.json','FINAL_RECEIPT.json','CANDIDATE_TREE.json']:
 copy(N/'tooling/native8_publication_validation_v1'/name,Path('source_publication')/name)
for name in ['CLOUD_PRESERVATION.json','FIRST_UPLOAD_READ_FAILURE.json','INVOCATION.json','PREPARATION.json','stdout.log','stderr.log']:
 copy(N/'tooling/native8_source_freeze_v1'/name,Path('source_freeze_execution')/name)
for name in ['freeze_receipt.json','changed_paths.json']:
 copy(N/'source-freezes/e8-native-0008'/name,Path('source_freeze')/name)
for name in ['CHECKOUT_RECEIPT.json','PREPARE_SOURCE_RECONCILIATION.json','prepare_payload.py','native7_to_native8_prepare.diff','adapt_prepare_payload.py']:
 copy(T/name,Path('publication_preparation')/name)
copy(T/'baseline/prepare_payload.native7.py',Path('publication_preparation/prepare_payload.native7.py'))
"""
s=s[:start]+extra+s[end:]
s=s.replace("'COPY_INVENTORY.json'","'INITIAL_COPY_INVENTORY.json'")
s=s.replace("'RAW_PAYLOAD_PREPARED_PENDING_README_CATALOG'","'RAW_PAYLOAD_PREPARED_PENDING_ACTUAL316_INTAKE_README_CATALOG'")
s=s.replace("'actual_root_owned_metadata_intake_pairs':282","'pending_root_owned_metadata_intake_pairs':316")
s=s.replace("'PREPARED_PAYLOAD.json'","'PREPARED_BASE_PAYLOAD.json'")
s=s.replace("h=hashlib.sha256();size=0","h=hashlib.sha256();git=hashlib.sha1(b'blob '+str(src.stat().st_size).encode()+b'\\0');size=0")
s=s.replace('h.update(b);size+=len(b);out.write(b)','h.update(b);git.update(b);size+=len(b);out.write(b)')
s=s.replace("'sha256':h.hexdigest(),'mode'","'sha256':h.hexdigest(),'git_blob':git.hexdigest(),'mode'")
ast.parse(s);assert "intakes/native282_host3" not in s
(T/'baseline').mkdir(exist_ok=True)
assert (T/'baseline/prepare_payload.native7.py').read_text()==old
with (T/'prepare_payload.py').open('x') as f:f.write(s)
diff=''.join(difflib.unified_diff(old.splitlines(True),s.splitlines(True),fromfile='native7/prepare_payload.py',tofile='native8/prepare_payload.py'))
(T/'native7_to_native8_prepare.diff').write_text(diff)
rec={'schema':'native8-publication-copy-source-reconciliation-v1','status':'AST_ONLY_NOT_EXECUTED','baseline_sha256':hashlib.sha256(old.encode()).hexdigest(),'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'source_bytes':len(s.encode()),'diff_sha256':hashlib.sha256(diff.encode()).hexdigest(),'scope':'Exact native8 pins; full audit9dbf; current recovery/activation/source/publication records; input316 deferred; opaque original ZIP parts; streamed byte copy retained.','proof_intake_query_calls':0}
(T/'PREPARE_SOURCE_RECONCILIATION.json').write_text(json.dumps(rec,indent=2,sort_keys=True)+'\n');print(json.dumps(rec))
