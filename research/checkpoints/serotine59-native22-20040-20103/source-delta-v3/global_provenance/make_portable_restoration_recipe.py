#!/usr/bin/env python3
"""Build metadata-only restoration recipe. No network, downloads or native runs."""
import hashlib
import io
import json
import tarfile
import zipfile
from pathlib import Path

WORK = Path('/workspace/scratch/e7d374d77b0e/work59')
PROV = WORK / 'global_provenance'
PUB = WORK.parent / 'publication59/v2'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'

def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def save(name, value):
    (PROV / name).write_text(json.dumps(value, indent=2) + '\n')

closure_path = PROV / 'accepted_global_closure.json'
assert sha(closure_path) == '690e7bff4cbd7e1a2d7aec35866c05a187e76925ef1610cdb412a0ecf3356105'
closure = json.loads(closure_path.read_text())
meta = json.loads((PROV / 'portable_artifact_metadata.json').read_text())
v2_packet = json.loads((PUB / 'PACKET.json').read_text())
v2_archive = PUB / 'checkpoint-v2.tar.gz'
assert sha(v2_archive) == v2_packet['archive_sha256']
assert v2_packet['archive_sha256'] == 'd1e71c7a2cd78dbfc84cb724f7d3c0c114e10728de6d4709b01a469e6104a3b0'
root_tar = tarfile.open(v2_archive, 'r:gz')
root_members = {x.name: x for x in root_tar.getmembers()}
root_index = {x['path']: x for x in json.loads((PUB / 'MANIFEST.json').read_text())['files']}

trace_path = Path('/workspace/scratch/41adaf5a294f/restored_v13/accepted_object_archives/P196_Native22_TraceData_Kernel_PASS_51601125356.zip')
core_path = Path('/workspace/scratch/41adaf5a294f/accepted_native22_inputs/P196_Native22_SharedData_Accepted_51608119836.zip')
archives = {}
for key, local, row, archive_prefix in [
    ('trace_data', trace_path, meta['trace'], 'accepted-native22-trace-objects'),
    ('core_data', core_path, meta['core'], 'accepted-clause-binding-objects')]:
    assert row['expired'] is False
    h = sha(local)
    assert row['digest'] == 'sha256:' + h
    assert row['size_in_bytes'] == local.stat().st_size
    archives[key] = {
        'kind': 'github_actions_zip', 'artifact_id': row['id'],
        'workflow_run_id': row['workflow_run']['id'],
        'repository': 'taco-jpg/p196-algorithm', 'name': row['name'],
        'metadata_api': 'https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/' + str(row['workflow_run']['id']) + '/artifacts',
        'download_api': row['archive_download_url'], 'size_bytes': row['size_in_bytes'],
        'sha256': h, 'expired_at_metadata_check': row['expired'],
        'expires_at': row['expires_at'], 'checked_at': meta['checked_at'],
        'workflow_head_sha': row['workflow_run']['head_sha'],
        'archive_prefix': archive_prefix,
        'permissions': {'actions': 'read', 'contents': 'read'},
        'local_archive_inspected_without_download': str(local),
    }
archives['root_checkpoint_v2'] = {
    'kind': 'immutable_git_checkpoint_tar_gz', 'sha256': v2_packet['archive_sha256'],
    'size_bytes': v2_packet['archive_bytes'],
    'repository_path': 'research/checkpoints/serotine59-native22-20040-20103/checkpoint-v2.tar.gz',
    'commit': None,
    'locator_status': 'OWNER_MUST_FILL_ACTUAL_V2_PUBLICATION_COMMIT; no commit inferred from v1 parent',
    'local_inspected_archive': str(v2_archive),
    'manifest_sha256': v2_packet['manifest_sha256'],
}
archives['extra_helpers'] = {
    'kind': 'not_yet_published_tar_gz', 'locator': None, 'sha256': None,
    'status': 'TRANSPORT_BUNDLE_REQUIRED_NOT_CREATED_BY_THIS_RECIPE',
    'scope': 'Only seven already accepted .olean objects; source and evidence files exist in root checkpoint v2.'
}

trace_zip = zipfile.ZipFile(trace_path)
core_zip = zipfile.ZipFile(core_path)
file_mappings = []
module_records = []
extra_inputs = []
present_helpers = []
extra_helpers = []

def check_v2_member(name, expected):
    assert name in root_index and name in root_members
    assert root_index[name]['sha256'] == expected
    data = root_tar.extractfile(name).read()
    assert hashlib.sha256(data).hexdigest() == expected
    return len(data)

def evidence_members(row):
    result = []
    for item in row.get('evidence', []):
        member = str(Path(item['retained_path']).relative_to(WORK))
        check_v2_member(member, item['sha256'])
        result.append({'archive': 'root_checkpoint_v2', 'member': member,
                       'sha256': item['sha256'], 'bytes': item['bytes']})
    return result

for row in closure['modules']:
    module = row['module']
    rel = module.replace('.', '/')
    short = module[len(PREFIX):]
    is_trace = module == PREFIX + 'TraceData' or module.startswith(PREFIX + 'TraceParts.')
    is_core = module == PREFIX + 'CoreData'
    existing_root_object = 'lean_env/' + rel + '.olean'
    helper_in_v2 = existing_root_object in root_index
    if not is_trace and not is_core:
        (present_helpers if helper_in_v2 else extra_helpers).append(module)
    mod = {'module': module, 'imports': row['imports'], 'prior_acceptance_status': row['status'],
           'evidence': evidence_members(row), 'files': []}
    if 'accepted_replay_key' in row:
        mod['accepted_replay_key'] = row['accepted_replay_key']
        mod['original_source_commit'] = row['original_source_commit']
        report_member = ('global_provenance/trace_original_acceptance/actual196-native22-trace-data-verification.json'
                         if is_trace else 'global_provenance/core_original_acceptance/Native22SharedData.verification.json')
        check_v2_member(report_member, row['report']['sha256'])
        mod['original_acceptance_report'] = {'archive': 'root_checkpoint_v2', 'member': report_member,
                                             'sha256': row['report']['sha256']}
    for kind, suffix in [('source', '.lean'), ('object', '.olean'), ('trace', '.trace')]:
        if kind not in row:
            continue
        item = row[kind]
        mapping = {'module': module, 'kind': kind, 'destination': rel + suffix,
                   'sha256': item['sha256'], 'bytes': item['bytes'], 'materialization': 'regular_file'}
        if is_trace or is_core:
            archive_name = 'trace_data' if is_trace else 'core_data'
            member = archives[archive_name]['archive_prefix'] + '/' + rel + '/' + {'source': 'source.lean', 'object': 'module.olean', 'trace': 'module.trace'}[kind]
            z = trace_zip if is_trace else core_zip
            assert z.getinfo(member).file_size == item['bytes']
            mapping.update(archive=archive_name, member=member)
        elif helper_in_v2:
            member = 'lean_env/' + rel + suffix
            check_v2_member(member, item['sha256'])
            mapping.update(archive='root_checkpoint_v2', member=member)
        elif kind == 'source':
            member = 'global_provenance/modules/' + short + '/compile/source.lean.snapshot'
            check_v2_member(member, item['sha256'])
            mapping.update(archive='root_checkpoint_v2', member=member)
        elif kind == 'object':
            member = 'objects/' + rel + suffix
            mapping.update(archive='extra_helpers', member=member)
            extra_inputs.append({'module': module, 'original_path': item['retained_path'],
                                 'bundle_member': member, 'sha256': item['sha256'], 'bytes': item['bytes']})
        else:
            raise AssertionError(('unexpected helper trace', module))
        mod['files'].append(len(file_mappings))
        file_mappings.append(mapping)
    module_records.append(mod)

assert len(module_records) == 39 and len(file_mappings) == 102
assert len(present_helpers) == 8 and len(extra_helpers) == 7 and len(extra_inputs) == 7
assert sum(f['bytes'] for f in file_mappings if f['kind'] == 'object') == 605137112

# Estimate only: serialize the seven named objects in memory; no bundle is written.
buf = io.BytesIO()
with tarfile.open(fileobj=buf, mode='w:gz', compresslevel=6) as t:
    for item in extra_inputs:
        p = Path(item['original_path'])
        assert sha(p) == item['sha256']
        info = tarfile.TarInfo(item['bundle_member'])
        info.size = p.stat().st_size; info.mode = 0o644; info.mtime = 0
        with p.open('rb') as f:
            t.addfile(info, f)
archives['extra_helpers']['object_count'] = len(extra_inputs)
archives['extra_helpers']['uncompressed_object_bytes'] = sum(x['bytes'] for x in extra_inputs)
archives['extra_helpers']['measured_in_memory_tar_gz_bytes'] = len(buf.getvalue())

recipe = {
    'schema': 'p196-serotine59-portable-accepted-import-restoration-recipe-v1',
    'status': 'RECIPE_ONLY_TWO_ORIGINAL_ARTIFACTS_AVAILABLE_EXTRA_HELPER_TRANSPORT_PENDING',
    'accepted_closure_manifest_sha256': sha(closure_path),
    'toolchain': 'leanprover/lean4:v4.19.0',
    'toolchain_file_bytes': 'leanprover/lean4:v4.19.0\n',
    'module_count': 39, 'file_count': 102, 'archives': archives,
    'modules': module_records, 'files': file_mappings,
    'small_helpers_already_in_root_v2': present_helpers,
    'small_helpers_requiring_object_transport': extra_helpers,
    'extra_helper_bundle_inputs': extra_inputs,
    'transport_gaps': [
        'Seven already accepted .olean objects require one compact immutable transport bundle; recipe records exact bytes and member names, but no such bundle was created or published.',
        'Fill root_checkpoint_v2.commit with the owner actual immutable v2 commit before CI use; the local archive and hash are exact, and no commit was guessed.',
        'New Local37, Remaining27, 19963 and grouped20024/20031/20035 acceptance remains outside this prior-import restoration recipe.'
    ],
    'restoration_protocol': [
        'Before download, query each named run artifacts using actions:read. Require exact artifact ID, name, size, unexpired state and sha256 digest. Never select latest artifact by name.',
        'Download original ZIP bytes through the exact /actions/artifacts/{artifact_id}/zip REST endpoints, following redirects; verify the complete outer archive SHA256 before extraction.',
        'Fetch the immutable root checkpoint v2 and future helper bundle by exact owner-published commits or artifact IDs, then verify their complete archive hashes.',
        'Read only explicit archive/member entries in files. Reject duplicate member names, symlinks, traversal paths and nonregular entries. Do not extractall.',
        'For each mapped member verify SHA256 and byte count, then write a new regular file at destination relative to a fresh import root. Existing destination is acceptable only when exact bytes already match.',
        'Recompute the24 accepted data keys: SHA256(UTF8(toolchain) || .olean || .trace). Require each original accepted_replay_key and original source hash.',
        'Require every module source/object/available-trace hash and every pinned original evidence member to match this recipe. Keep historical compile and replay evidence unchanged.',
        'Do not compile or replay already accepted imports. Record restoration separately from any future new-target gate.',
        'Stage new target modules only after their own actual acceptance receipts are supplied; this recipe gives no acceptance to missing new targets.'
    ],
    'native_runs': 0, 'downloads': 0, 'ref_mutations': 0,
    'artifact_metadata_evidence': {'path': 'global_provenance/portable_artifact_metadata.json',
                                   'sha256': sha(PROV / 'portable_artifact_metadata.json')},
}
save('portable_restoration_recipe.json', recipe)
save('extra_helpers_transport_inputs.json', {'status': 'RECIPE_ONLY_NO_BUNDLE_CREATED', 'files': extra_inputs,
     'uncompressed_bytes': sum(x['bytes'] for x in extra_inputs), 'measured_tar_gz_bytes': len(buf.getvalue())})
print(json.dumps({'recipe_sha256': sha(PROV / 'portable_restoration_recipe.json'),
                  'modules': 39, 'files': 102, 'extra_modules': [x[len(PREFIX):] for x in extra_helpers],
                  'extra_object_bytes': sum(x['bytes'] for x in extra_inputs),
                  'measured_extra_tar_gz_bytes': len(buf.getvalue())}, indent=2))
