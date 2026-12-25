from pathlib import Path
import hashlib,json,stat
N=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native');T=N/'tooling/native8_result_publication_v1'
P=Path('/workspace/library-files/.scratch-e8-public-native8-results');D=P/'reports/research/EightPrefixCertificateNative/e8-native-0008-51676832276'
def pin(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(p,o):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('x') as f:json.dump(o,f,indent=2,sort_keys=True);f.write('\n')
def copy(src,rel,h=None):
 src=Path(src);assert src.is_file() and not src.is_symlink();dst=D/rel;assert not dst.exists();b=src.read_bytes();actual=hashlib.sha256(b).hexdigest();assert h is None or h==actual
 dst.parent.mkdir(parents=True,exist_ok=True)
 with dst.open('xb') as f:f.write(b)
 dst.chmod(stat.S_IMODE(src.stat().st_mode));return {'path':str(rel),'bytes':len(b),'sha256':actual}
assert not (D/'FILES.json').exists()
current=N/'intakes/native316';appended=[]
for name,h in {'source_pins.json':'22a4cf82125c1f239e828cc0efcf4a8ca9c2e3419a4efa7d2c2e40ce41254d9f','intake_receipt.json':'4ad88619ed2060557bc2d9581ba8f8128b0fda772c07ab208bb56215a7635a06','modules.json':'ab4639cb504240a75c2d2757cdc4f639beef07b9c4647905a8e97d2419b21324'}.items():
 appended.append(copy(current/name,Path('accepted316')/name,h))
ir=json.loads((current/'intake_receipt.json').read_bytes());assert ir['pairs']==316 and ir['accepted_target_count']==34 and ir['reused_existing_pair_count']==282 and ir['all_original_bytes_unchanged']
assert ir['status']=='EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION'
assert ir['compilers_invoked']==ir['checkers_invoked']==ir['graph_queries_invoked']==0
assert len(json.loads((current/'modules.json').read_bytes()))==316
for src in sorted((N/'tooling/native316_intake_v1').rglob('*')):
 if src.is_file():appended.append(copy(src,Path('accepted316/execution')/src.relative_to(N/'tooling/native316_intake_v1')))
appended.append(copy(T/'ACTUAL316_CLOUD_BLOBS.json',Path('accepted316/CLOUD_PRESERVATION.json')))
appended.append(copy(N/'tooling/native8_result_audit_v1/COMPACT_RESULT_REVIEW.json',Path('reviews/periodic_gluing_compact_result_review.json'),'50073540a5cc18a7c573b48aec093f680392402f80931119ae0542d5c1ecb141'))
assert pin(D/'reviews/periodic_gluing_actual_result_audit.json')['sha256']=='9dbf09e2b8aeec7ea797ff64773591bba52329ef0fa40e817e944aeea723e20f'
for name in ['COPY_INVOCATION_STARTED.json','COPY_INVOCATION.json','copy.stdout.log','copy.stderr.log','PREPARED_BASE_PAYLOAD.json','finalize_payload.py']:
 appended.append(copy(T/name,Path('publication_preparation')/name))
for src in sorted((T/'history').rglob('*')):
 if src.is_file():appended.append(copy(src,Path('publication_preparation/history')/src.relative_to(T/'history')))
save(D/'FINAL_APPEND_INVENTORY.json',{'status':'EXACT_ACTUAL_AUDIT_AND_316_INTAKE_APPENDED','files':appended,'proof_intake_query_calls_in_publication_lane':0})
readme='''# Native8 accepted result checkpoint

Actual run: 51676832276, job 159742335575, attempt 1. Workflow/public source commit: fbd1e03fdad844e29ccdc5f978cf1bbca7ab2c12.

The original batch passed 34 new modules, 34 endpoints, 102 strict-build/replay/imported-audit stages. Existing 282 accepted source/object pairs were reused. Root's separate unchanged metadata intake restored 316 pairs with zero proof, checker, or graph-query invocations; its complete original metadata is under `accepted316/`.

## Exact scope

- 32 further D2 source intervals cover 8000 indices. Prior accepted coverage was 9088; cumulative coverage is 17088/219488.
- Two conditional D3 source intervals are [64,320) plus [78708,78964). Together with prior [0,64), this gives 576/78964 indices, retaining `hI : D2Inverse`.
- Complete D2/D3 source ranges, `HeadRigid7`, P196 remain open obligations.

## Original evidence

`gate/` contains the untouched original master, original 1142-entry gate manifest, direct stage records, logs, source plan, helper records, each of the 34 new source/object pairs. Inherited 282 input pairs remain referenced through their original accepted bindings; they are omitted from this loose copy. The complete original native packet remains byte-identical, represented by two opaque parts under `result_packet/native_result.parts/`. Concatenate PARTS.json order into a fresh file, then verify 7771755 bytes with SHA256 `76f4d8dc145d000e4561946b258f562bacffdf5537b2fd8563d4df4ffce265a4` before opening it. No ZIP repackaging occurred.

The source bundle is the original `bbd115e872a7a995b03e450bc2b8b9eaf0d57ad006edc74eb51f9eefc9ddd954` object. Original native source delta, native context, activation, source-freeze receipts, publication receipts, recovery records remain retained. Historical pending labels belong to their original observation time; they were not rewritten.

The full independent detailed audit is retained verbatim under `reviews/periodic_gluing_actual_result_audit.json`, SHA256 `9dbf09e2b8aeec7ea797ff64773591bba52329ef0fa40e817e944aeea723e20f`. Its compact companion has a separate identity. Recovery inspection SHA256 is `07e3fb2224a30af060cd251a7c67a8572047db052f705289960248bda4ec2abf`.

Original GitHub output artifact 17805870790 is 63226920 bytes, SHA256 `6d701231411cfc7e529f13d44664ab63d28feb0902c5d869ff593db313eac1dc`. Upload receipt artifact 17805022991 is 361 bytes, SHA256 `43f6f9b4d757880337d05c64b113f62c0f6faf726a9e430b899cdecccbc2b6c7`. Public metadata excludes private materialization URLs.

`FILES.json` inventories this publication payload. `SHA256SUMS` covers its payload plus FILES.json, excluding only itself. Repository catalog/changed-only validation is a separate publication-maintenance result, not a proof rerun.
'''
with (D/'README.md').open('x') as f:f.write(readme)
rows=[]
for p in sorted(D.rglob('*')):
 if p.is_file():
  assert not p.is_symlink();rows.append({'path':p.relative_to(D).as_posix(),**pin(p),'mode':oct(stat.S_IMODE(p.stat().st_mode))})
v={'schema':'p196-native8-immutable-result-publication-v1','status':'ALL_34_INDIVIDUAL_TARGETS_AND_WHOLE_BATCH_PASSED','parent_commit':'fbd1e03fdad844e29ccdc5f978cf1bbca7ab2c12','workflow_commit':'fbd1e03fdad844e29ccdc5f978cf1bbca7ab2c12','source_commit':'c4a95c96e16e51c185fc53e343f2d7af0172c6c1','source_tree':'7bec55166f262557d5269589000f0f8d1ced78b3','run_id':51676832276,'attempt':1,'accepted_input_pairs':282,'accepted_target_count':34,'accepted_proof_modules':34,'accepted_definition_only_modules':0,'accepted_endpoints':34,'failed_targets':0,'new_total_pairs_from_actual_intake':316,'mathematical_scope':'32 further D2 source intervals covering8000 indices, cumulative17088/219488; two conditional D3 intervals[64,320) and[78708,78964), cumulative576/78964, retaining hI:D2Inverse. No complete source range, HeadRigid7, or P196 conclusion.','evidence_boundary':{'loose_gate_directory_is_selected_new_target_evidence':True,'inherited282_payload_omitted_from_loose_copy':True,'all_original_gate_manifest_members_retained_in_original_packet':True,'full_independent_audit_preimage_retained':True,'compact_audit_has_separate_identity':True,'original_whole_batch_status_changed':False,'actual316_intake_is_metadata_only':True},'original_zip_public_representation':{'bytes':7771755,'sha256':'76f4d8dc145d000e4561946b258f562bacffdf5537b2fd8563d4df4ffce265a4','public_parts_manifest':'result_packet/native_result.parts/PARTS.json','transformation':'Two opaque contiguous parts; no ZIP recompression or repackaging.'},'manifest_and_checksums_excluded_from_files':True,'payload_file_count':len(rows),'payload_bytes':sum(x['bytes'] for x in rows),'files':rows}
save(D/'FILES.json',v)
sums={x['path']:x['sha256'] for x in rows};sums['FILES.json']=pin(D/'FILES.json')['sha256']
with (D/'SHA256SUMS').open('x') as f:
 for p,h in sorted(sums.items()):f.write(h+'  '+p+'\n')
record={'status':'FINAL_RAW_RESULT_PAYLOAD_READY_FOR_CATALOG','parent_commit':v['parent_commit'],'public_repo':str(P),'prefix':D.relative_to(P).as_posix(),'payload_files_including_manifest_and_sums':len(rows)+2,'payload_bytes_including_manifest_and_sums':v['payload_bytes']+(D/'FILES.json').stat().st_size+(D/'SHA256SUMS').stat().st_size,'FILES.json':pin(D/'FILES.json'),'SHA256SUMS':pin(D/'SHA256SUMS'),'accepted_modules':34,'accepted_endpoints':34,'actual_metadata_intake_pairs':316,'catalog_not_yet_run':True,'proof_intake_query_calls':0}
save(T/'FINAL_PAYLOAD_READY.json',record);print(json.dumps(record))
