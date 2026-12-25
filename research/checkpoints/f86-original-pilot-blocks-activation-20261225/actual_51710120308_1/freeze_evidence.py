from pathlib import Path
import json,hashlib,zipfile
ROOT=Path('/tmp/f86_row129_blocks_artifact_51710120308')
OUT=ROOT/'frozen_evidence';OUT.mkdir(exist_ok=True)
PREFIX='research/checkpoints/f86-original-pilot-blocks-activation-20261225/actual_51710120308_1/'
bodies={}
def add(rel,b):
 if isinstance(b,str):b=b.encode()
 text=b.decode('utf-8');path=PREFIX+rel
 if path in bodies:assert bodies[path]==text
 else:bodies[path]=text
def packed(v):return json.dumps(v,indent=2,sort_keys=True)+'\n'
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
top=['ACTUAL_FAILURE_AUDIT.json','ARTIFACT_TRANSFER.json','LIBRARY_SAVE.json','LIBRARY_READBACK.json','ZIP_INVENTORY.json','EXTRACTED_METADATA.json','AUDIT_STDOUT.jsonl','AUDIT_STDERR.log','TRANSFER_STDOUT.json','TRANSFER_STDERR.log','LIBRARY_READBACK_STDOUT.json','LIBRARY_READBACK_STDERR.log','audit_original_failure.py']
for name in top:add(name,(ROOT/name).read_bytes())
for directory in ['raw','review_inputs']:
 for p in sorted((ROOT/directory).rglob('*')):
  if p.is_file():add(str(p.relative_to(ROOT)),p.read_bytes())
audit=json.loads((ROOT/'ACTUAL_FAILURE_AUDIT.json').read_bytes())
records=json.loads((ROOT/'ZIP_INVENTORY.json').read_bytes())['files']
archive={'artifact_id':17819127001,'name':'f86-sparse-incremental-51710120308-1','bytes':175990210,'sha256':'45bae3be49c5fd89dc4c6466a179a1dd05e5cef8f77f5fca7e64a175ea3cde4d','acquired_file_id':'file_0000000001e091f5a965a912c0847f62','library_file_id':'libfile_8d7ddc2631408191a41e63229e324de0','library_backing_file_id':'file_00000000aea891f8a9261bb6ddc5899c','library_version':0,'file_name':'P196_Row129_Blocks_51710120308_Original_Artifact.zip'}
original_members={}
with zipfile.ZipFile(ROOT/archive['file_name']) as z:
 selected=[n for n in records if not n.startswith('original/')]
 selected+=['original/accepted_objects/FILE_MANIFEST.json','original/accepted_objects/lean/.lake/kernel-replay-ok.json']
 for n in selected:
  row=dict(records[n])
  if n.endswith('.bundle') or n in ['ORIGINAL_ARTIFACT_BEFORE.json','ORIGINAL_ARTIFACT_AFTER.json']:
   row['storage']='EXACT_ORIGINAL_LIBRARY_ZIP';row['library_file_id']=archive['library_file_id'];original_members[n]=row;continue
  rel='members/'+n
  if rel.endswith('FILE_MANIFEST.json'):rel=rel[:-len('FILE_MANIFEST.json')]+'EXPORT_FILE_RECORDS.json'
  if rel.endswith('.lean'):rel+='.txt'
  add(rel,z.read(n));row['storage']='EXACT_UTF8_GIT_BODY';row['evidence_path']=PREFIX+rel;original_members[n]=row
outcome={
 'schema_version':1,'status':'ACTUAL_ROW129_BLOCK_PROOF_FAILED_STACK_OVERFLOW',
 'repository':'taco-jpg/p196-algorithm','run_id':51710120308,'job_id':159852027151,'run_attempt':1,
 'bootstrap':'610664faf1a96c5e58dd00edeb7948e84a16180d','prepared_source':audit['prepared_source'],'prepared_tree':audit['prepared_tree'],'base':audit['base'],
 'archive':archive,'actual_failure':'Stack overflow detected. Aborting.','Lean_exit':134,'official_exit':1,
 'official_elapsed_seconds':audit['official_elapsed_seconds'],'official_command':audit['official_command'],
 'pilot_peak_rss_bytes':audit['pilot_peak_rss_bytes'],'pilot_observed_wall_seconds':audit['pilot_observed_wall_seconds'],
 'observed_group_peak_rss_bytes':audit['observed_group_peak_rss_bytes'],'limits':{'rss_bytes':8589934592,'wall_seconds':1200},
 'timed_out':False,'termination_reason':None,'recorded_as_resource_guard_kill':False,
 'original_statement_data_and_options_unchanged':True,'source_change_from_prior_failed_pilot':'47 contiguous Array.all ranges plus balanced membership join; full original certificate in every node predicate',
 'source_modules':audit['own_sources'],'three_data_modules_built_without_selected_replay_acceptance':True,
 'kernel_replay_phase_reached':False,'axiom_audit_phase_reached':False,'new_selected_acceptance':False,'new_export_created':False,
 'prior_authority':{'artifact_id':17815636656,'run_id':51701920970,'export_module_count':345,'ledger_entries':237,'required_import_count':110,'manifest_sha256':'5094b11fa7bb001ef10308352d12ecd3a42e2e81ef4eca21dbd3b79fb5a5d6b4','ledger_sha256':'9bde41359186a33b68ba3c8cc2d027b2073a9418aa3f040f9209828fd4f36084','unchanged_by_attempt':True,'new_ledger_keys':[]},
 'previous_failure_preserved':{'run_id':51705040388,'artifact_id':17817236795,'archive_sha256':'d4469aed3c6f2ec7f0eba2e78a1debf777709dfe5f05312a4f21ad15e70722fa','library_file_id':'libfile_cee98b3a2298819189a9b5ef766a0e47','evidence_commit':'eadc9046c1d869b89a9df43801c5d8bcc19d87a9','source_sha256':'ce50a42245fb4de65536dad11d1c0493f63fc94e8cfacfe2ba22c83b235038d8'},
 'limitations':['Original output does not identify the failing private range theorem.','Full internal Lake output was not captured; original official diagnostic tail is preserved unchanged.','Lake Built messages for three data modules are not official selected replay acceptance.'],
 'artifact_acquisition_count':1,'retained_code_executed_for_review':False,'new_native_query':False,'identical_retry_authorized':False,'main_publication':False,'P196_resolved':False,
 'audit_receipt':pin((ROOT/'ACTUAL_FAILURE_AUDIT.json').read_bytes()),'library_readback':pin((ROOT/'LIBRARY_READBACK.json').read_bytes()),
 'original_member_storage_map':PREFIX+'ORIGINAL_MEMBER_BINDINGS.json'
}
add('OUTCOME.json',packed(outcome));add('ORIGINAL_MEMBER_BINDINGS.json',packed({'archive':archive,'members':original_members}))
add('freeze_evidence.py',Path(__file__).read_bytes())
index={'schema_version':1,'status':'FROZEN_ACTUAL_FAILURE_EVIDENCE','root':PREFIX.rstrip('/'),'archive':archive,'data_only_audit_pass':True,'proof_attempt_pass':False,'files':{p:pin(b.encode()) for p,b in sorted(bodies.items())}}
add('EVIDENCE_INDEX.json',packed(index))
bindings={p:{**pin(b.encode()),'git_blob':hashlib.sha1(b'blob '+str(len(b.encode())).encode()+b'\0'+b.encode()).hexdigest()} for p,b in sorted(bodies.items())}
for name,v in [('BODY_MAP.json',bodies),('BODY_BINDINGS.json',bindings)]:
 b=packed(v).encode();(OUT/name).write_bytes(b)
package={'root':PREFIX.rstrip('/'),'files':len(bodies),'body_map':pin((OUT/'BODY_MAP.json').read_bytes()),'body_bindings':pin((OUT/'BODY_BINDINGS.json').read_bytes()),'outcome':bindings[PREFIX+'OUTCOME.json'],'index':bindings[PREFIX+'EVIDENCE_INDEX.json']}
(OUT/'PACKAGE.json').write_text(packed(package))
print(json.dumps(package,sort_keys=True))
