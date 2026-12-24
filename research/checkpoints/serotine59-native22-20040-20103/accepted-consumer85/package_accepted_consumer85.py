#!/usr/bin/env python3
"""Preserve the already accepted Consumer85 bytes. No native or acceptance rerun."""
from pathlib import Path, PurePosixPath
import gzip, hashlib, json, os, stat, tarfile, zipfile

ROOT = Path('/workspace/scratch/e7d374d77b0e')
BASE = ROOT / 'publication59/accepted-consumer85'
SRC = ROOT / 'work59/accepted_consumer85_recovery'
DELIVERY = ROOT / 'work59/consumer85_delivery'
PAYLOAD = BASE / 'payload'
ARCHIVE_NAME = 'P196_Serotine59_Consumer85_Accepted_51669793181.tar.gz'
RAW_NAME = 'native22-consumer85-abd8007c-3eb9b34b-51669793181-1.zip'
RAW_PIN = 'b1c0f18d4f2ec07a0c199f66dad0b7922980b8f478c37ce20074268cd48c9b0d'
HEAD = '5ca0caf70b2f02638797132e948997f7f1f464c4'
EXCLUDED = 'chain/checker_reuse/lean4checker'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHAIN_RECEIPT = '5de771e1e5be4935d47a49efe11f1ba503a2397eb4751f8ff75ca425356c3db2'
REVIEW = '79138f952a3b918ba45d12246c3027194b200cc0a88b7a66e836b2192da2c37f'
RESULT = 'cc898358c59629b46ed59fe7bbe3db339436386b780433cf77b23b7b7773c115'
INTAKE = '398bd27d5de948dd36fcc8f8e01faf523e780d0b0ea4b41757a43c6fc511311c'
WORKFLOW = '198cd9da545f35300c404753f8c597190665a49d00fd1428221a8a646b209888'
CONTROL_REVIEW = '7b8d16edb4d28582020fb7ff88f8844e89de69912f61435a9e60d2202af9e456'
TARGETS = [
 ('SavedRup20040_20103OriginalBindingsRemaining27', 81, 47986,
  'abd8007c0580b4a768d9af0999f6f2ab96d113d8516149567a78214bc6e93873', 278632,
  'a0272666e6a42705676e99b906c8dd4185f1d259f48142f21e837f76348f41e9',
  '09518d613a99e1adbe643b79311f164e6b8baaf4214061933610144053f6c0a7'),
 ('SavedRup20040_20103OriginalBlock64', 2, 9247,
  'a74c9551cf1c6fcfe45a9b2030a59f3ba5f35d39bcde4ce6150364fef4607cc9', 209416,
  '8ebea74216a5b94d8ab82b72c64b969739d689f67a36cbdb22527f0645833825',
  '15b2eaba3aa5ae2228007fdad2739fbd9240293b349c71d8a80a62ca8a8c19c4'),
 ('SavedRup20040_20103OriginalCore64', 2, 23865,
  '3eb9b34bf785d876796213e83536a230c00293de654488e9ddabaf86cb101b1f', 624960,
  '39b55146e4e0ec4ca0f31071adf4a614c5a99d80f29c05d4fda2aa1841f8fe7e',
  'fae77e5944b54443f6ade153a88bfaab6f7dbb4f20940779e2b3988df8d8d602')]
BASE.mkdir(parents=True, exist_ok=True)
PAYLOAD.mkdir(exist_ok=True)
origins = {}

def need(value, message):
 if not value: raise ValueError(message)

def sha(path):
 with Path(path).open('rb') as stream: return hashlib.file_digest(stream, 'sha256').hexdigest()

def read(path): return json.loads(Path(path).read_bytes())
def encode(value): return (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode()

def safe(name):
 p = PurePosixPath(name)
 need(bool(p.parts) and not p.is_absolute() and '..' not in p.parts and '\\' not in name and p.as_posix() == name, 'Unsafe member')
 return p

def write(name, raw, origin=None):
 p = PAYLOAD / safe(name)
 p.parent.mkdir(parents=True, exist_ok=True)
 if p.exists(): need(not p.is_symlink() and p.read_bytes() == raw, 'Existing bytes differ: ' + name)
 else:
  with p.open('xb') as stream: stream.write(raw); stream.flush(); os.fsync(stream.fileno())
  p.chmod(0o644)
 origins[name] = origin

def copy(name, path, pin=None):
 path = Path(path); raw = path.read_bytes()
 if pin: need(hashlib.sha256(raw).hexdigest() == pin, 'Changed preservation input: ' + str(path))
 write(name, raw, str(path))

def dump(name, value): write(name, encode(value))

raw_path = SRC / RAW_NAME
need(raw_path.stat().st_size == 50275998 and sha(raw_path) == RAW_PIN, 'Raw accepted ZIP identity')
inventory = read(SRC / 'artifact_sha256_manifest.json')
by = {x['path']: x for x in inventory}
need(len(by) == len(inventory) == 225, 'Exact original225 member inventory')
with zipfile.ZipFile(raw_path) as archive:
 members = archive.infolist()
 need(len(members) == len(set(archive.namelist())) == 225 and set(archive.namelist()) == set(by), 'Original member set')
 for member in sorted(members, key=lambda x: x.filename):
  safe(member.filename)
  need(not member.is_dir() and stat.S_IFMT(member.external_attr >> 16) in (0, stat.S_IFREG), 'Regular original member')
  row = by[member.filename]
  if member.filename == EXCLUDED:
   with archive.open(member) as stream: h = hashlib.file_digest(stream, 'sha256').hexdigest()
   need(h == row['sha256'] == CHECKER and member.file_size == row['bytes'] == 154840392, 'External checker bytes')
   continue
  raw = archive.read(member)
  need(len(raw) == row['bytes'] and hashlib.sha256(raw).hexdigest() == row['sha256'], 'Original member preservation')
  write('artifact/' + member.filename, raw, {'archive_sha256': RAW_PIN, 'member': member.filename})
need(sum(p.is_file() for p in (PAYLOAD / 'artifact').rglob('*')) == 224, 'All224 nonchecker members')
need(sha(PAYLOAD / 'artifact/chain/receipt.json') == CHAIN_RECEIPT, 'Chain receipt exact bytes')
for slot, (short, count, sb, sh, ob, oh, rh) in enumerate(TARGETS, 1):
 gate = PAYLOAD / f'artifact/chain/gates/{slot}-{short}'
 stem = gate / 'lean_env/P196/FoldedDFAMonitor/Native22Refutation' / short
 need(stem.with_suffix('.lean').stat().st_size == sb and sha(stem.with_suffix('.lean')) == sh, 'Accepted source bytes')
 need(stem.with_suffix('.olean').stat().st_size == ob and sha(stem.with_suffix('.olean')) == oh, 'Accepted object bytes')
 need(sha(gate / 'receipt.json') == rh, 'Accepted per-module receipt')

packet = DELIVERY / 'consumer85_ci.tar.gz'
need(packet.stat().st_size == 89393 and sha(packet) == INTAKE, 'Executed32-file intake archive')
with tarfile.open(packet, 'r:gz') as archive:
 members = archive.getmembers()
 need(len(members) == len({x.name for x in members}) == 32, 'Exact32 executed intake members')
 contents = archive.extractfile('CONTENTS.json').read()
 need(hashlib.sha256(contents).hexdigest() == 'fffc15b567d9701841a273a2d7f639a5313f34a793c564dd7f6c70e1be9cf1e0', 'Frozen intake inventory')
 rows = {x['path']: x for x in json.loads(contents)['files']}
 need({x.name for x in members} == set(rows) | {'CONTENTS.json'}, 'Exact intake file set')
 for member in sorted(members, key=lambda x: x.name):
  safe(member.name); need(member.isfile(), 'Regular intake member')
  raw = archive.extractfile(member).read()
  if member.name in rows: need(len(raw) == rows[member.name]['bytes'] and hashlib.sha256(raw).hexdigest() == rows[member.name]['sha256'], 'Executed intake member pin')
  write('intake/' + member.name, raw, {'archive_sha256': INTAKE, 'member': member.name})
copy('execution/consumer85_ci.tar.gz', packet, INTAKE)
copy('execution/consumer85_standalone.yml', SRC / 'executed_workflow.yml', WORKFLOW)
fetch = read(SRC / 'executed_workflow_fetch.json')['structuredContent']
need(fetch['content'].encode() == (SRC / 'executed_workflow.yml').read_bytes(), 'Workflow retrieval bytes')
need(fetch['url'] == 'https://github.com/taco-jpg/p196-algorithm/blob/' + HEAD + '/.github/workflows/research-serotine59-native22-consumer85.yml', 'Immutable workflow URL')
for name in ['executed_workflow_fetch.json', 'actual_commands.json', 'expected_execution.json']:
 copy('execution/' + name, SRC / name)
for name, pin in [
 ('actual_consumer85_independent_review.json', REVIEW),
 ('accepted_consumer85_result.json', RESULT),
 ('verified_statement_types.json', 'edd556ee093c669b29c30c0e6588816aad78822b98785a38a88376e418928806'),
 ('validate_actual_consumer85.py', '60934aaf417cda6b3041f1ef57881f9e4f349f770a4f0b4cffc46e452acf2df7'),
 ('validator_preparation.json', '6ea1ee2732f6771fcb460fa023e42257505fb1eb106e0557e6404cbe77461edd'),
 ('foundation_reference.json', 'f0dd65428f308fadd08a60ba7aed8765ead83500ce839b59bbf69e49bd595a8d')]:
 copy('review/' + name, SRC / name, pin)
for name, pin in [
 ('consumer85_controller_independent_review.json', CONTROL_REVIEW),
 ('review_consumer85_controller.py', 'bd751728c209b883b71774c92ecd8e9c0cffe553b8c0a9e41d6dc806eb5728d2'),
 ('accepted_remaining27_helper_independent_review.json', 'e485c0857b06ca5ffe6cb8358352df7c805453fdfa64ae965574dd001b6c50d4'),
 ('review_accepted_remaining27_helper.py', 'bc227bd47aeab0720caac45638a676afdf2a6f2d352d5b7a568a89bf143556dd'),
 ('next3_composition_source_review.json', '489e7fadb290efe034c883468adac2509bd8a6ade2875e2b08a02c6ac533697d'),
 ('review_next3_composition_sources.py', None),
 ('core64_v2_independent_source_review.json', 'f7d1b15e08b7ebaa9e1c6df46a1f300a4c2f19fe1be68ad654b9fb94aed7b125'),
 ('review_core64_v2_source.py', 'e1b154ffebdb9ec1af4039b319a45a3bedd81c1e142067ee54b0359e9aec5bb0')]:
 copy('review/' + name, ROOT / 'work59/reviews' / name, pin)
for name in ['artifact_sha256_manifest.json', 'github_api_responses.json', 'github_job_159719019204.log', 'github_metadata.json', 'storage_method.json', 'durable_transport_record.json', 'essential_mathematics_manifest.json']:
 copy('transport/' + name, SRC / name)
copy('preservation/package_accepted_consumer85.py', Path(__file__))
review = read(SRC / 'actual_consumer85_independent_review.json')
result = read(SRC / 'accepted_consumer85_result.json')
receipt = read(PAYLOAD / 'artifact/chain/receipt.json')
metadata = read(SRC / 'github_metadata.json')
artifact = metadata['artifacts'][0]

dump('EXTERNAL_STANDARD_TOOL.json', {
 'schema': 'p196-r59-external-standard-checker-v1', 'only_excluded_member': EXCLUDED,
 'bytes': 154840392, 'sha256': CHECKER, 'repository': 'taco-jpg/p196-algorithm',
 'run_id': 51669793181, 'job_id': 159719019204, 'artifact_id': 17802770699,
 'artifact_name': artifact['name'], 'artifact_api_url': artifact['url'], 'archive_api_url': artifact['archive_download_url'],
 'raw_zip_bytes': 50275998, 'raw_zip_sha256': RAW_PIN, 'recorded_expiry': artifact['expires_at'],
 'persistent_full_raw_zip': str(raw_path), 'original_parent_artifact_id': 17796199487,
 'original_parent_member': 'checker-build/lean4checker',
 'official_commit': 'e11f65c651edd58d68ba260015d2bfde5102cd7f', 'official_tree_oid': '2153faeae5e2e0fd2a8bc04bde47f0c81174dc20',
 'included_build_receipt': 'artifact/chain/checker_reuse/original_build_receipt.json',
 'included_build_log': 'artifact/chain/checker_reuse/build.log',
 'included_relocation_receipt': 'artifact/chain/checker_reuse/relocation_receipt.json',
 'included_official_source_root': 'artifact/chain/checker_reuse/official-source', 'included_official_source_files': 21,
 'storage': 'Exact executable stream-hashed inside retained raw ZIP; no separate binary allocation.'})
dump('IMPORT_RESTORATION_CONTEXT.json', {
 'schema': 'p196-r59-consumer85-import-context-v1', 'initial_modules': 45, 'initial_files': 114,
 'per_target_import_files': [114, 116, 118], 'final_modules': 48, 'final_files': 120,
 'dependencies': receipt['dependencies'], 'actual_prerequisites': receipt['actual_prerequisites'],
 'independent_reference': 'review/foundation_reference.json', 'original_trace_data_keys': 24,
 'accepted_global_module_count': 39, 'accepted_global_closure': 'intake/foundation39/provenance/accepted_global_closure.json',
 'restoration_recipe': 'intake/foundation39/provenance/portable_restoration_recipe.json',
 'old_actual_evidence_root': 'artifact/chain/prerequisite', 'new_object_pairs_included': 3,
 'old_dependency_objects_included': False, 'new_old_native_runs': 0,
 'note': 'The final120 pins retain the original114-file foundation and add the three actually accepted new source/object pairs. All prerequisite receipts retain their original acceptance identities.'})
dump('MATHEMATICAL_OBJECTS.json', {
 'schema': 'p196-r59-consumer85-preserved-mathematics-v1',
 'modules': result['modules'], 'new_module_count': 3, 'new_endpoint_count': 85,
 'original_saved_actions': {'first': 20040, 'last': 20103, 'count': 64},
 'original_learned_indices': {'first': 577, 'last': 640, 'ambient_count': 11649},
 'chain_receipt': {'path': 'artifact/chain/receipt.json', 'sha256': CHAIN_RECEIPT},
 'statement_types': 'review/verified_statement_types.json', 'exact_commands': 'execution/actual_commands.json',
 'recorded_axiom_union': ['propext', 'Quot.sound'], 'axiom_free_endpoints': 0,
 'original_native_stages': 9, 'packaging_new_acceptance_decisions': 0,
 'scope': review['scope'], 'canonical_registration_claimed': False,
 'complete_trace_refutation_status': 'NOT_ESTABLISHED_BY_THIS_PACKET', 'P196_status_in_this_packet': 'UNRESOLVED'})
readme = f'''# Accepted Consumer85 proof preservation

This packet preserves the actual accepted result from GitHub run51669793181,
job159719019204, artifact17802770699, immutable commit{HEAD}.
All three new modules completed strict Lean4.19 compilation, official replay
of the identical compiled object, 和 imported audits of exactly85 public
endpoints. The independent actual intake passed1708 checks with no mismatch.
This packaging operation performs byte-preservation checks only: native calls0;
new mathematical acceptance audits0; uploads0; ref mutations0.

## Exact mathematical scope

The original saved actions are20040..20103, corresponding to learned
indices577..640 in the unchanged original trace. The first new module,
SavedRup20040_20103OriginalBindingsRemaining27, establishes81 endpoints for
the remaining27 actions:20053..20062,20067..20070,20073..20079,20081..20086.
Each action receives an exact original action equality, an equality of the
complete ordered original local formula including negated learned-clause units,
和 an UNSAT theorem for that original formula. These reuse the accepted local
Remaining27 object together with the exact original accessors.

SavedRup20040_20103OriginalBlock64 combines the accepted37 original bindings
和 these27 bindings. Its two public results are:

```lean
original_local_unsat_all :
  ∀ j : Fin 64,
    CNF.Unsat ((savedHintIndices
      (⟨577 + j.val, block_index_lt j⟩ : Fin 11649)).map savedClause ++
      negUnits (learnedClause
        (⟨577 + j.val, block_index_lt j⟩ : Fin 11649)))

original_hint_indices_prior_all (j : Fin 64) :
  ∀ k ∈ savedHintIndices
    (⟨577 + j.val, block_index_lt j⟩ : Fin 11649),
    k < 19462 + (577 + j.val)
```

SavedRup20040_20103OriginalCore64 reuses accepted Core37 for its37 cases,
combining the remaining27 with the exact initial-core hint facts. Its originalIndex
maps j to577+j.val in Fin11649. The two public results are:

```lean
original_hints_initial (j : Fin 64) :
  ∀ k ∈ savedHintIndices (originalIndex j), k < 19462

original_core_entails_all (j : Fin 64) :
  EntailsClause compactCore (learnedClause (originalIndex j))
```

All85 exact fully qualified endpoint names 和 formal signatures are preserved
in review/verified_statement_types.json. Every actual imported audit uses only
propext 和 Quot.sound. There is no sorry, admit, custom unjustified axiom,
or native-decide axiom in the accepted endpoint axiom sets.

These accepted statements establish the original64-clause consequence block.
A complete native22 trace refutation, canonical registration of these three
objects, 和 a P196 verdict are separate obligations; this packet claims none.

## Exact proof identities

| Module suffix | Endpoints | Source SHA256 | Object bytes | Object SHA256 |
| --- | ---: | --- | ---: | --- |
'''
for short, count, sb, sh, ob, oh, rh in TARGETS:
 readme += f'| {short} | {count} | {sh} | {ob} | {oh} |\n'
readme += f'''
Chain receipt SHA256:{CHAIN_RECEIPT}.
Independent actual review SHA256:{REVIEW}.
Actual-result record SHA256:{RESULT}.
The exact nine command vectors 和 working directories are retained in
execution/actual_commands.json. All native stages were actually executed once
in this run, returned0, 和 retained the same compiled-object hash through
replay 和 audit. The source audit prints exactly match the imported-audit logs.

## Complete preserved evidence

artifact/ contains224 of225 original artifact members, byte-identical. These
include all three new source/object pairs in their original gate paths, the
later gates' exact copies of earlier objects, original chain 和 stage receipts,
all nine stage logs, three imported audit files, original prerequisite evidence,
checker relocation/build records, 和21 official checker source files.

intake/ contains the exact32 executed intake files. execution/ retains the
original89393-byte intake archive, exact executed workflow, immutable GitHub
retrieval record, expected execution coordinates, 和 actual command vectors.
Intake archive SHA256:{INTAKE}.
Workflow SHA256:{WORKFLOW}.
Historical SOURCE_ONLY labels inside frozen input snapshots remain unchanged;
the actual receipts record the later acceptance.

review/ preserves the independent actual review/result, all formal types,
frozen validator, preparation record, foundation reference, 和 reused source,
restoration-helper, 和 controller reviews with their review programs. No old
acceptance was repeated. transport/ retains original API responses, job log,
metadata, complete artifact inventory, storage record, 和 durable transport
copy record. preservation/ contains this deterministic packaging program.

The exact original114-file foundation contains45 accepted modules 和24 trace
data records. New source/object pairs extend it114→116→118→120; the final
closure contains48 modules. IMPORT_RESTORATION_CONTEXT.json preserves those
pins, the exact39-module restoration recipe, 和 original accepted prerequisites.
Accepted Local37, OriginalBindings37, Core37, Remaining27, 和 donor objects
are reused through their original receipts. No old proof rebuild or replay is
credited. Unrelated duplicate runs cannot replace these original prerequisites.

## External standard checker 和 raw transport

Only original member {EXCLUDED} is excluded from the compact packet:
154840392 bytes, SHA256{CHECKER}. Its bytes are retained inside the original
raw ZIP 和 were stream-hashed. EXTERNAL_STANDARD_TOOL.json records the exact
artifact/member, official source commit/tree, original build receipt/log,
relocation evidence, 和 the21 included official source files. No checker was
rebuilt for this gate or packaging operation.

Full original ZIP retained at:{raw_path}
50275998 bytes; SHA256{RAW_PIN}.
The original review records its temporary intake path; the supplemental durable
transport record records the byte-identical persistent copy without changing
the original review or receipts.

## Integrity

MANIFEST.json lists every payload file except itself with SHA256 和 byte size.
PACKET.json binds the complete archive, manifest, preservation checks, 和 Git
blob identifier. Sorted regular files use mode0644, uid/gid0, empty owner/group
names, tar time0, 和 gzip time0. Full-member readback 和 a second deterministic
encoding verify byte preservation only. Original raw ZIP bytes remain unchanged.
'''
write('README.md', readme.encode())
rows = []
for path in sorted(PAYLOAD.rglob('*')):
 if not path.is_file(): continue
 name = path.relative_to(PAYLOAD).as_posix()
 if name == 'MANIFEST.json': continue
 need(not path.is_symlink() and name in origins, 'Unexpected payload entry')
 rows.append({'path': name, 'bytes': path.stat().st_size, 'sha256': sha(path), 'origin': origins[name], 'regular_file': True})
manifest = {
 'schema': 'p196-r59-accepted-consumer85-preservation-manifest-v1',
 'status': 'PRESERVES_EXISTING_ACCEPTED_RESULT_NO_NEW_NATIVE_OR_ACCEPTANCE_AUDIT',
 'original_run_id': 51669793181, 'original_job_id': 159719019204, 'original_artifact_id': 17802770699,
 'original_archive_bytes': 50275998, 'original_archive_sha256': RAW_PIN,
 'original_artifact_file_count': 225, 'retained_original_artifact_files': 224,
 'only_excluded_original_artifact_member': {'path': EXCLUDED, 'bytes': 154840392, 'sha256': CHECKER},
 'original_raw_zip_included': False, 'original_raw_zip_persistent_path': str(raw_path),
 'executed_intake_file_count': 32, 'executed_intake_archive_sha256': INTAKE,
 'actual_review_sha256': REVIEW, 'actual_result_sha256': RESULT, 'source_controller_review_sha256': CONTROL_REVIEW,
 'new_native_calls': 0, 'new_acceptance_audits': 0, 'manifest_excludes_itself': True, 'files': rows}
manifest_raw = encode(manifest); write('MANIFEST.json', manifest_raw)
(BASE / 'MANIFEST.json').write_bytes(manifest_raw)
(BASE / 'README.md').write_bytes((PAYLOAD / 'README.md').read_bytes())
files = sorted((p for p in PAYLOAD.rglob('*') if p.is_file()), key=lambda p: p.relative_to(PAYLOAD).as_posix())

def encode_archive(output):
 with gzip.GzipFile(filename='', mode='wb', fileobj=output, compresslevel=9, mtime=0) as gz:
  with tarfile.open(fileobj=gz, mode='w|', format=tarfile.PAX_FORMAT) as archive:
   for path in files:
    member = tarfile.TarInfo(path.relative_to(PAYLOAD).as_posix())
    member.size = path.stat().st_size; member.mode = 0o644
    member.uid = member.gid = 0; member.uname = member.gname = ''; member.mtime = 0; member.type = tarfile.REGTYPE
    with path.open('rb') as stream: archive.addfile(member, stream)

temporary = BASE / (ARCHIVE_NAME + '.building'); target = BASE / ARCHIVE_NAME
with temporary.open('wb') as stream: encode_archive(stream); stream.flush(); os.fsync(stream.fileno())
if target.exists():
 need(sha(target) == sha(temporary), 'Existing publication differs'); temporary.unlink()
else: os.replace(temporary, target)
expected = {r['path']: (r['bytes'], r['sha256']) for r in rows}
expected['MANIFEST.json'] = (len(manifest_raw), hashlib.sha256(manifest_raw).hexdigest())
with tarfile.open(target, 'r:gz') as archive:
 members = archive.getmembers(); need([m.name for m in members] == sorted(expected), 'Exact sorted output member set')
 for member in members:
  need(member.isfile() and member.uid == member.gid == member.mtime == 0 and member.mode == 0o644 and member.uname == member.gname == '', 'Fixed regular metadata')
  with archive.extractfile(member) as stream: h = hashlib.file_digest(stream, 'sha256').hexdigest()
  need((member.size, h) == expected[member.name], 'Full archived member readback')

class DigestSink:
 def __init__(self): self.digest = hashlib.sha256(); self.count = 0
 def write(self, raw): self.digest.update(raw); self.count += len(raw); return len(raw)
 def flush(self): pass
 def tell(self): return self.count

sink = DigestSink(); encode_archive(sink)
need(sink.digest.hexdigest() == sha(target) and sink.count == target.stat().st_size, 'Deterministic second encoding')
need(sha(raw_path) == RAW_PIN, 'Raw ZIP remains unchanged')
gitblob = hashlib.sha1(b'blob ' + str(target.stat().st_size).encode() + b'\0' + target.read_bytes()).hexdigest()
checks = {
 'schema': 'p196-r59-consumer85-packaging-checks-v1', 'status': 'PASS_PRESERVATION_ONLY',
 'archive_sha256': sha(target), 'archive_git_blob_sha1': gitblob, 'all_original_nonchecker_members_retained': 224,
 'executed_intake_members_retained': 32, 'full_member_readback': True, 'second_encoding_byte_identical': True,
 'raw_zip_retained_unchanged': True, 'new_native_calls': 0, 'new_acceptance_audits': 0,
 'script_sha256': sha(Path(__file__)), 'file_count': len(files)}
(BASE / 'packaging_preservation_checks.json').write_bytes(encode(checks))
record = {
 'schema': 'p196-r59-accepted-consumer85-small-package-v1',
 'status': 'READY_FOR_OWNER_UPLOAD_COMPLETE_READBACK_DETERMINISM_PASS',
 'filename': ARCHIVE_NAME, 'archive_bytes': target.stat().st_size, 'archive_sha256': sha(target),
 'archive_git_blob_sha1': gitblob, 'manifest_sha256': hashlib.sha256(manifest_raw).hexdigest(),
 'preservation_checks_sha256': sha(BASE / 'packaging_preservation_checks.json'),
 'payload_file_count': len(files), 'payload_logical_bytes': sum(p.stat().st_size for p in files),
 'artifact_files_retained': 224, 'artifact_original_files': 225, 'executed_intake_files_retained': 32,
 'original_endpoint_count': 85, 'new_math_source_object_pairs': 3, 'official_upstream_source_files': 21,
 'external_checker_bytes': 154840392, 'external_checker_sha256': CHECKER,
 'original_raw_zip_included': False, 'original_raw_zip_sha256': RAW_PIN, 'original_raw_zip_path': str(raw_path),
 'actual_review_sha256': REVIEW, 'actual_result_sha256': RESULT, 'chain_receipt_sha256': CHAIN_RECEIPT,
 'modules': [{'module': r['module'], 'endpoint_count': r['endpoint_count'], 'source_sha256': r['source_sha256'],
              'object_sha256': r['object_sha256'], 'object_bytes': r['object_bytes'], 'receipt_sha256': r['receipt_sha256']} for r in result['modules']],
 'packaging_native_calls': 0, 'packaging_acceptance_audits': 0, 'uploads': 0, 'ref_mutations': 0}
(BASE / 'PACKET.json').write_bytes(encode(record))
print(json.dumps(record, indent=2))
