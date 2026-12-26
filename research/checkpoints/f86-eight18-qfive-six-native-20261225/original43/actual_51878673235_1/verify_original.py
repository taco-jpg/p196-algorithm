#!/usr/bin/env python3
"""Read-only data verification of the already acquired Eight18 failed original.

This program never imports or executes any candidate code, invokes Lean/checker,
contacts a provider, extracts an archive, or changes a Git ref. It reads exact
local bytes and writes derived custody evidence to a separate directory.
"""
import base64
import collections
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile
import zlib

HERE = Path(__file__).resolve().parent
ORIGINAL = Path('/home/agent/root_eight18_original_51878673235')
ACTIVATION = Path('/home/agent/root_eight18_activation/packet')
OUT = HERE / 'packet'
HEAD = 'ff6f283d306c7d9238b07f48b8d02eb3476851ba'
TREE = '14b51618d92627a0aab7212f8a19b8de61626e93'
PACKET_TREE = '76c6a7561161cabbeab4a91c7dcdb5685832c2c0'
ROOT = 'research/checkpoints/f86-eight18-native-20261225'
EVIDENCE_ROOT = ROOT + '/actual_51878673235_1'
MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen'
SHORT = MODULE.rsplit('.', 1)[1]
ENDPOINT = MODULE + '.actual196_0001000_ten_eight_four_nine_eighteen'
NATIVE = 'r64-eight18-native/'
MANIFEST = 'r64-eight18-native-export-manifest.json'
SOURCE = NATIVE + 'lean/' + MODULE.replace('.', '/') + '.lean'
AUDIT = NATIVE + 'lean/Audits/' + SHORT + '.lean'
RUN = NATIVE + 'evidence/run.json'
COMPILE = NATIVE + 'evidence/' + SHORT + '.compile.log'
OBJECT = NATIVE + 'objects/' + MODULE.replace('.', '/') + '.olean'
INTAKE = NATIVE + 'evidence/imports/intake.json'
INPUT_MANIFEST = NATIVE + 'evidence/imports/accepted_imports.json'
INNER_NAME = 'r64-eight18-native-evidence.zip'
OUTER_NAME = 'P196_Eight18_Original_51878673235.zip'
EXPECTED = {
    'outer': (7698135, '21963cfdd9dc8fa93494f0d4454fd1e9d0d3245629ae0ec1ff477dd7f238e02a'),
    'inner': (7928979, '493866a3731cc54357f7055d90e4db8c8051dab8d31fb315a55b4f5bad3a4216'),
    'job': (437640, '74d2f46d5a5799abd71148f20cb51c256408d5b530993b43de6d96c9a910f128'),
    'source': (29646, '4534aea9b5c8a6195bb835d0cfe438214710a882c21fb8aeea05233158b7a816'),
    'audit': (3070, '96e05ca88e33941d585dcb5b0e4cfe64a48e2b8a0bf62c9920621a21043e61cf'),
    'compile': (7224, '4d073bcbd37fc11eacb98916cb2a748a97bbfc5f4b016e5e5a6548ef69c6c46c'),
    'run': (39279, 'c9e1544bb4b6940902b25275f120d033cc96f6d5ac85bd590556f3382d82c3bd'),
}
checks = []

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def bind(data):
    return {'bytes': len(data), 'sha256': sha(data), 'git_blob_sha1': git(data)}

def check(name, condition, actual=None):
    row = {'check': name, 'passed': bool(condition)}
    if not condition:
        row['actual'] = actual
    checks.append(row)
    if not condition:
        raise AssertionError(json.dumps(row, ensure_ascii=False))

def same(name, actual, expected):
    check(name, actual == expected, actual)

def exact(name, data, expected):
    same(name + '.bytes', len(data), expected[0])
    same(name + '.sha256', sha(data), expected[1])

def read_json(path):
    return json.loads(path.read_bytes())

def write_bytes(path, data):
    target = OUT / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    os.chmod(target, 0o644)

def write_json(path, obj):
    write_bytes(path, (json.dumps(obj, ensure_ascii=False, indent=2) + '\n').encode())

def safe_name(name):
    p = PurePosixPath(name)
    return bool(name) and not p.is_absolute() and '\\' not in name and all(x not in ('', '.', '..') for x in name.split('/'))

def zip_rows(z, prefix, maximum_members):
    infos = z.infolist()
    check(prefix + '.bounded_members', len(infos) <= maximum_members, len(infos))
    names = [x.filename for x in infos]
    same(prefix + '.unique_names', len(set(names)), len(names))
    total = sum(x.file_size for x in infos)
    check(prefix + '.bounded_expansion', total <= 256 * 1024 * 1024, total)
    rows, bodies = [], {}
    for info in infos:
        name = info.filename
        check(prefix + '.safe_name:' + name, safe_name(name))
        check(prefix + '.unencrypted:' + name, not info.flag_bits & 1)
        check(prefix + '.regular:' + name, not info.is_dir() and stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG))
        check(prefix + '.member_bound:' + name, info.file_size <= 64 * 1024 * 1024)
        data = z.read(info)
        same(prefix + '.expanded_size:' + name, len(data), info.file_size)
        same(prefix + '.crc32:' + name, zlib.crc32(data) & 0xffffffff, info.CRC)
        bodies[name] = data
        rows.append({'path': name, **bind(data), 'compressed_bytes': info.compress_size,
                     'crc32': f'{info.CRC:08x}', 'zip_mode_raw': info.external_attr >> 16,
                     'zip_permissions': stat.S_IMODE(info.external_attr >> 16),
                     'zip_create_system': info.create_system, 'flag_bits': info.flag_bits})
    return rows, bodies

def json_pointer(data, pointer):
    for part in pointer.strip('/').split('/'):
        part = part.replace('~1', '/').replace('~0', '~')
        data = data[int(part)] if isinstance(data, list) else data[part]
    return data

def imports_of(data):
    return [x for line in data.decode().splitlines() if line.startswith('import ') for x in line[7:].split()]

def validate_runtime(name, r):
    same(name + '.status', r['status'], 'passed')
    same(name + '.manifest', r['manifest_sha256'], pins['runtime']['inventory']['sha256'])
    same(name + '.declared', r['declared_records'], 5145)
    same(name + '.actual', r['actual_entries'], 5151)
    same(name + '.regular', r['declared_regular_files'], 4672)
    same(name + '.parent_count', len(r['hydrator_parent_directories']), 6)
    for rel, spec in r['hydrator_parent_directories'].items():
        same(name + '.parent_path:' + rel, spec['path'], rel)
        same(name + '.parent_type:' + rel, spec['type'], 'directory')
        same(name + '.parent_mode:' + rel, spec['mode'], 493)
    same(name + '.unchanged_digest', r['actual_records_sha256'], r['expected_records_sha256'])
    same(name + '.expected_digest', r['expected_records_sha256'], '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229')
    for k in ['missing', 'extra', 'changed']:
        same(name + '.' + k, r[k], [])

def validate_postcheck(name, p, complete=True):
    same(name + '.status', p['status'], 'passed')
    same(name + '.objects', p['accepted_import_count'], 43)
    same(name + '.links', p['actual_link_count'], 43)
    same(name + '.new_objects', p['new_object_hashes'], {})
    same(name + '.failures', p['failures'], [])
    if complete:
        same(name + '.restored', p['restored_objects'], {'status': 'passed', 'count': 43})
        same(name + '.modes', p['mode_failures'], [])
        validate_runtime(name + '.runtime', p['runtime'])

OUT.mkdir(parents=True, exist_ok=True)
outer = (ORIGINAL / OUTER_NAME).read_bytes()
inner = (ORIGINAL / 'ORIGINAL_INNER.zip').read_bytes()
job = (ORIGINAL / 'ORIGINAL_JOB.log').read_bytes()
exact('original.outer', outer, EXPECTED['outer'])
exact('original.inner', inner, EXPECTED['inner'])
exact('original.job', job, EXPECTED['job'])
outer_rows, outer_bodies = zip_rows(zipfile.ZipFile(io.BytesIO(outer)), 'outer', 1)
same('outer.one_inner_name', list(outer_bodies), [INNER_NAME])
same('outer.exact_inner_bytes', outer_bodies[INNER_NAME], inner)
inventory, archive = zip_rows(zipfile.ZipFile(io.BytesIO(inner)), 'inner', 1000)
same('inner.member_count', len(inventory), 970)
check('private_transfer_file_not_archived', not any('TRANSFER_PRIVATE' in n for n in archive))
by_name = {r['path']: r for r in inventory}
manifest = json.loads(archive[MANIFEST])
same('export.schema', manifest['schema'], 'p196-r64-eight18-evidence-export-v1')
same('export.failure', manifest['job_status'], 'failure')
same('export.payload_count', len(manifest['members']), 969)
same('export.complete_payload_set', set(manifest['members']), set(archive) - {MANIFEST})
same('export.no_regular_omissions', manifest['omitted_regular_files'], [])
for k in ['old_import_roots_exported', 'provider_cache_exported', 'runtime_binary_archive_exported']:
    same('export.' + k, manifest[k], False)
same('export.allowed_new_object', manifest['allowed_new_objects'], [OBJECT])
for name, spec in manifest['members'].items():
    exact('export.payload:' + name, archive[name], (spec['bytes'], spec['sha256']))
for name, data in archive.items():
    path = ORIGINAL / 'original' / name
    check('local.extracted_regular:' + name, path.is_file() and not path.is_symlink())
    same('local.extracted_bytes:' + name, path.read_bytes(), data)

parent = read_json(HERE / 'authority/PARENT_COMMIT.json')
same('git.parent_commit', parent['sha'], HEAD)
same('git.parent_tree', parent['tree']['sha'], TREE)
same('git.parent_sole_review', [x['sha'] for x in parent['parents']], ['a72f2717303425b5ff4fb4c021991f1c76de3323'])
tree = read_json(HERE / 'authority/PARENT_PACKET_TREE.json')
same('git.packet_tree', tree['sha'], PACKET_TREE)
same('git.packet_tree_complete', tree['truncated'], False)
git_rows = {x['path']: x for x in tree['tree'] if x['type'] == 'blob'}
local_rows = {p.relative_to(ACTIVATION).as_posix(): p for p in ACTIVATION.rglob('*') if p.is_file()}
boot = {n[len('r64-eight18-bootstrap/'):]: b for n, b in archive.items() if n.startswith('r64-eight18-bootstrap/')}
same('bootstrap.count', len(boot), 881)
same('bootstrap.git_count', len(git_rows), 881)
same('bootstrap.local_set', set(local_rows), set(boot))
same('bootstrap.git_set', set(git_rows), set(boot))
bootstrap_bindings = []
for name, data in sorted(boot.items()):
    gr = git_rows[name]
    same('bootstrap.local:' + name, local_rows[name].read_bytes(), data)
    same('bootstrap.git_blob:' + name, git(data), gr['sha'])
    same('bootstrap.git_size:' + name, len(data), gr['size'])
    same('bootstrap.git_mode:' + name, gr['mode'], '100644')
    same('bootstrap.local_mode:' + name, stat.S_IMODE(local_rows[name].stat().st_mode), 0o644)
    same('bootstrap.zip_mode:' + name, by_name['r64-eight18-bootstrap/' + name]['zip_permissions'], 0o644)
    bootstrap_bindings.append({'path': name, **bind(data), 'git_mode': gr['mode'], 'zip_permissions': 0o644})
pins = json.loads(boot['gate_pins.json'])
same('pins.enabled', pins['enabled'], True)
same('pins.fence', pins['native_task_fence'], 1)
same('pins.activation_blockers', pins['activation_blockers'], [])
same('pins.scope', pins['new_scope'], {'accepted_inputs': 43, 'new_modules': 1, 'new_endpoints': 1, 'native_stages': 3})
same('pins.branch', pins['proposed_branch'], 'research/f86-eight18-native-20261225')
same('pins.workflow', pins['proposed_workflow'], '.github/workflows/research-f86-eight18-native-20261225.yml')
same('pins.files_count', len(pins['files']), 880)
same('pins.file_set', set(pins['files']), set(boot) - {'gate_pins.json'})
for name, expected_hash in pins['files'].items():
    same('pins.file_hash:' + name, sha(boot[name]), expected_hash)
workflow_tree = read_json(HERE / 'authority/PARENT_WORKFLOWS_TREE.json')
wf = next(x for x in workflow_tree['tree'] if x['path'] == pins['proposed_workflow'].split('/')[-1])
same('workflow.active_copy_blob', git(boot['WORKFLOW.yml']), wf['sha'])
same('workflow.active_copy_size', len(boot['WORKFLOW.yml']), wf['size'])
same('workflow.active_copy_mode', wf['mode'], '100644')
control = pins['control_review']
same('review.descriptor_keys', sorted(control), ['file', 'sha256'])
same('review.body_hash', sha(boot[control['file']]), control['sha256'])
cr = json.loads(boot[control['file']])
check('review.genuine_pass_status', cr['status'].startswith('PASS_'), cr['status'])

metadata = read_json(ORIGINAL / 'ORIGINAL_METADATA.json')
mr = metadata['run']
for k, expected in {'id': 51878673235, 'run_attempt': 1, 'head_sha': HEAD, 'head_branch': pins['proposed_branch'],
                    'path': pins['proposed_workflow'], 'event': 'push', 'status': 'completed',
                    'conclusion': 'failure', 'workflow_id': 468651809}.items():
    same('provider.run.' + k, mr[k], expected)
same('provider.jobs_count', len(metadata['jobs']['jobs']), 1)
mj = metadata['jobs']['jobs'][0]
same('provider.job_id', mj['id'], 160392620073)
same('provider.job_conclusion', mj['conclusion'], 'failure')
steps = {s['number']: s for s in mj['steps']}
for n in [3, 4, 6, 7]:
    same('provider.step_pass:' + str(n), steps[n]['conclusion'], 'success')
same('provider.native_step_failed', steps[5]['conclusion'], 'failure')
same('provider.artifact_count', len(metadata['artifacts']['artifacts']), 1)
ma = metadata['artifacts']['artifacts'][0]
same('provider.artifact_id', ma['id'], 17885245205)
same('provider.artifact_name', ma['name'], 'f86-eight18-51878673235-1')
same('provider.artifact_size', ma['size_in_bytes'], len(outer))
if 'digest' in ma:
    same('provider.artifact_digest', ma['digest'], 'sha256:' + sha(outer))
same('provider.original_log_request_count', metadata['original_log_requests'], 1)
same('provider.original_artifact_request_count', metadata['original_artifact_requests'], 1)
parts = sorted((ORIGINAL / 'log_parts').glob('*.json'))
same('job.parts_count', len(parts), 9)
part_texts = [read_json(p) for p in parts]
check('job.parts_are_strings', all(isinstance(x, str) for x in part_texts))
same('job.parts_exact_reassembly', ''.join(part_texts).encode(), job)

frames = []
for line in job.decode('utf-8').splitlines():
    marker = 'P196_EVIDENCE_JSON '
    if marker not in line:
        continue
    try:
        frame = json.loads(line.split(marker, 1)[1])
    except json.JSONDecodeError:
        continue
    if isinstance(frame, dict) and 'kind' in frame:
        frames.append(frame)
same('projection.frame_count', len(frames), 23)
same('projection.kind_counts', dict(collections.Counter(x['kind'] for x in frames)), {'file': 6, 'chunk': 16, 'complete': 1})
files = [x for x in frames if x['kind'] == 'file']
chunks = [x for x in frames if x['kind'] == 'chunk']
completion = [x for x in frames if x['kind'] == 'complete'][0]
same('projection.unique_files', len({x['path'] for x in files}), 6)
same('projection.completion_files', completion['files'], [{k: v for k, v in f.items() if k != 'kind'} for f in files])
projected = []
for file in files:
    name = file['path']
    pieces = [x for x in chunks if x['path'] == name]
    same('projection.chunk_count:' + name, len(pieces), file['chunks'])
    data = bytearray()
    for index, chunk in enumerate(pieces):
        same('projection.index:' + name + ':' + str(index), chunk['index'], index)
        same('projection.offset:' + name + ':' + str(index), chunk['offset'], len(data))
        decoded = base64.b64decode(chunk['base64'], validate=True)
        exact('projection.chunk:' + name + ':' + str(index), decoded, (chunk['bytes'], chunk['sha256']))
        data.extend(decoded)
    data = bytes(data)
    exact('projection.file:' + name, data, (file['bytes'], file['sha256']))
    same('projection.original_bytes:' + name, data, archive[name])
    same('projection.crc:' + name, file['crc32'], by_name[name]['crc32'])
    same('projection.mode:' + name, file['original_zip_mode'], by_name[name]['zip_permissions'])
    projected.append({'path': name, **bind(data), 'chunks': file['chunks'], 'crc32': file['crc32'], 'original_zip_mode': file['original_zip_mode']})
same('projection.complete_scope', completion['scope'], 'POST_PRESERVATION_BYTE_PROJECTION')
same('projection.transport_complete', completion['transport_complete'], True)
same('projection.all_expected_present', completion['all_expected_members_present'], False)
missing = [NATIVE + 'evidence/' + SHORT + '.imported_audit.log', NATIVE + 'evidence/' + SHORT + '.official_replay.log', OBJECT]
same('projection.exact_absences', completion['missing_files'], [{'path': p, 'reason': 'absent_from_preserved_original'} for p in missing])
same('projection.expected_paths', sorted(completion['expected_paths']), sorted([f['path'] for f in files] + missing))
for name in missing:
    check('original.absent:' + name, name not in archive)
for k in ['native_acceptance_claimed']:
    same('projection.' + k, completion[k], False)
same('projection.partial_objects_rejected', completion['projected_partial_objects_are_not_accepted'], True)
for k in ['native_proof_processes', 'extractor_network_requests', 'hosted_same_artifact_downloads', 'original_provider_acquisition_requests']:
    same('projection.' + k, completion[k], 0)
same('projection.inner_identity', completion['original_inner_archive'], {'bytes': len(inner), 'sha256': sha(inner)})

for key, path in [('source', SOURCE), ('audit', AUDIT), ('compile', COMPILE), ('run', RUN)]:
    exact('current.' + key, archive[path], EXPECTED[key])
run = json.loads(archive[RUN])
same('run.status', run['status'], 'failed')
same('run.source_commit', run['source_commit'], HEAD)
same('run.pins', run['pins_sha256'], sha(boot['gate_pins.json']))
same('run.scope', run['scope'], pins['new_scope'])
same('run.no_accepted_target', run['targets'], [])
same('run.stage_count', len(run['stages']), 1)
same('run.processes', run['native_processes_started'], 1)
same('run.launch_attempts', run['native_launch_attempts'], 1)
for k in ['old_source_compilations', 'old_replays', 'canonical_key_updates', 'version_probes']:
    same('run.' + k, run[k], 0)
same('run.canonical_activation', run['canonical_activation'], False)
same('run.failure', run['failure'], 'Actual stage failure: ' + SHORT + '.compile')
stage = run['stages'][0]
same('stage.module', stage['module'], MODULE)
same('stage.name', stage['stage'], 'compile')
same('stage.status', stage['status'], 'failed')
same('stage.returncode', stage['returncode'], 1)
same('stage.seconds', stage['seconds'], 2.877434913000002)
same('stage.log_sha256', stage['log_sha256'], sha(archive[COMPILE]))
expected_command = ['/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean', '-j1', '-s65536',
                    '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false', '-o',
                    '/home/runner/work/_temp/r64-eight18-native/objects/' + MODULE.replace('.', '/') + '.olean',
                    MODULE.replace('.', '/') + '.lean']
same('stage.exact_command', stage['command'], expected_command)
same('stage.cwd', stage['cwd'], '/home/runner/work/_temp/r64-eight18-native/lean')
same('stage.log_name', stage['log'], SHORT + '.compile.log')
validate_postcheck('stage.postcheck', stage['postcheck'])
validate_postcheck('run.latest_postcheck', run['latest_postcheck'])
validate_postcheck('run.failure_postcheck', run['failure_postcheck'], False)
same('run.failure_modes', run['failure_import_modes'], {'status': 'passed'})
validate_runtime('run.before_runtime', run['runtime_inventory_before_native'])
validate_runtime('run.failure_runtime', run['failure_runtime_postcheck'])
same('runtime.pinned_identity', run['runtime'], pins['runtime'])
same('runtime.export_manifest_exact', archive['runtime-evidence/runtime_manifest.json'], boot['runtime_manifest.json'])
runtime_manifest = json.loads(boot['runtime_manifest.json'])
same('runtime.original_record_count', len(runtime_manifest['files']), 5145)
same('runtime.original_compiler_unknown', run['original_compiler_binary_sha256'], None)
same('runtime.original_std_unknown', run['original_full_std_inventory'], None)
same('runtime.unknowns_preserved', run['original_unknown_runtime_fields_preserved'], True)
hydration = json.loads(archive['r64-eight18-runtime-hydration.json'])
same('runtime.hydration_status', hydration['status'], 'EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH')
same('runtime.hydration_manifest', hydration['manifest_sha256'], pins['runtime']['inventory']['sha256'])
same('runtime.hydration_artifact', hydration['artifact_sha256'], pins['runtime']['provider']['archive_sha256'])
same('runtime.hydration_tar', hydration['bundle_sha256'], pins['runtime']['provider']['original_tar_sha256'])
for k in ['native_processes_launched', 'runtime_builds', 'p196_compilations', 'p196_replays', 'proof_acceptance_credit']:
    same('runtime.hydration.' + k, hydration[k], 0)
same('runtime.original_catalogue_failure_retained', hydration['source_workflow_catalogue_failure_preserved'], True)
runtime_status = json.loads(archive['r64-eight18-runtime-bootstrap-status.json'])
same('runtime.bootstrap_status', runtime_status['status'], 'passed')
for k in ['parent_exit', 'download_exit', 'hydration_exit', 'native_processes_started']:
    same('runtime.bootstrap.' + k, runtime_status[k], 0)

accepted = json.loads(boot['accepted_imports.json'])
same('intake.original_manifest_bytes', archive[INPUT_MANIFEST], boot['accepted_imports.json'])
same('intake.manifest_pin', sha(archive[INPUT_MANIFEST]), pins['closure']['sha256'])
same('intake.schema', accepted['schema'], 'p196-r71-global-accepted-provider-manifest-v1')
same('intake.enabled', accepted['enabled'], True)
same('intake.records_not_substituted', accepted['records'], [])
same('intake.count', len(accepted['imports']), 43)
same('intake.unique_modules', len({r['module'] for r in accepted['imports']}), 43)
for k in ['pending_roots', 'context_conflicts', 'pending_producers']:
    same('intake.no_' + k, accepted[k], [])
intake = json.loads(archive[INTAKE])
same('intake.receipt_hash', sha(archive[INTAKE]), run['intake_sha256'])
same('intake.receipt_status', intake['status'], 'passed')
same('intake.receipt_manifest', intake['manifest_sha256'], sha(archive[INPUT_MANIFEST]))
same('intake.receipt_count', len(intake['modules']), 43)
same('intake.no_native', intake['native_commands_run'], 0)
same('intake.no_context_conflict', intake['context_conflicts'], [])
expected_snapshot = {r['module'].replace('.', '/') + '.olean': r['object']['sha256'] for r in accepted['imports']}
same('intake.object_snapshot', intake['object_snapshot'], expected_snapshot)
same('run.object_snapshot', run['accepted_import_snapshot'], expected_snapshot)
expected_links = {rel: {'target': '/home/runner/work/_temp/r64-eight18-native-imports/' + rel, 'object_sha256': h} for rel, h in expected_snapshot.items()}
same('run.exact_links', run['accepted_import_links'], expected_links)
same('run.accepted_count', run['accepted_import_count'], 43)
same('run.cohort_counts', [run[k] for k in ['original35_count', 'accepted91_count', 'accepted_prior_ten_count', 'accepted_boundary_count', 'accepted_eight_count', 'accepted_eight49_count']], [35, 3, 2, 1, 1, 1])
module_rows = {x['module']: x for x in intake['modules']}
source_bindings = []
graph = {}
for row in accepted['imports']:
    module = row['module']
    m = module_rows[module]
    rel = module.replace('.', '/')
    name = NATIVE + 'evidence/imports/' + rel + '.lean'
    data = archive[name]
    exact('accepted.source:' + module, data, (row['source']['bytes'], row['source']['sha256']))
    same('accepted.imports:' + module, imports_of(data), row['imports'])
    same('accepted.source_readonly:' + module, by_name[name]['zip_permissions'], 0o444)
    for k in ['source', 'object']:
        same('accepted.' + k + '_provider:' + module, m[k + '_provider'], row[k])
        same('accepted.' + k + '_sha:' + module, m[k + '_sha256'], row[k]['sha256'])
        same('accepted.' + k + '_size:' + module, m[k + '_bytes'], row[k]['bytes'])
    same('accepted.original_authority:' + module, m['original_acceptance'], row['original_acceptance'])
    same('accepted.graph_row:' + module, run['source_graph'][module], row['imports'])
    graph[module] = row['imports']
    source_bindings.append({'module': module, 'source_archive_path': name, **bind(data),
                            'current_zip_permissions': 0o444, 'original_source_mode': row['source'].get('original_mode'),
                            'original_object_mode': row['object'].get('original_mode'),
                            'object_sha256': row['object']['sha256'], 'object_bytes': row['object']['bytes'],
                            'original_acceptance_sha256': sha(json.dumps(row['original_acceptance'], sort_keys=True, separators=(',', ':')).encode())})
same('accepted.exported_source_count', sum(n.startswith(NATIVE + 'evidence/imports/') and n.endswith('.lean') for n in archive), 43)
same('accepted.eight49_last_module', accepted['imports'][-1]['module'], 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext')
last = accepted['imports'][-1]
same('accepted.eight49_source_unknown_mode', last['source']['original_mode'], None)
same('accepted.eight49_object_original_mode', last['object']['original_mode'], 420)
same('accepted.eight49_raw_git', last['object']['git_blob'], '6edffc249ee3dcc08c22ceae32cd0acc81fff5e7')
same('accepted.eight49_trace_null', last['original_acceptance']['original_target']['trace_sha256'], None)
same('accepted.eight49_key_null', last['original_acceptance']['original_target']['canonical_replay_key'], None)
for index, receipt in enumerate(intake['receipts']):
    provider = json_pointer(accepted, receipt['manifest_pointer'])
    same('intake.original_receipt_provider:' + str(index), receipt['provider'], provider)
    name = NATIVE + 'evidence/imports/original-receipts/' + receipt['sha256'] + '.bin'
    exact('intake.original_receipt:' + str(index), archive[name], (receipt['bytes'], receipt['sha256']))
same('intake.original_receipt_records', len(intake['receipts']), 35)
same('intake.original_receipt_distinct_bodies', len({x['sha256'] for x in intake['receipts']}), 29)
for index, download in enumerate(intake['downloads']):
    provider = download['provider']
    same('intake.download_sha:' + str(index), download['sha256'], provider['sha256'])
    same('intake.download_bytes:' + str(index), download['bytes'], provider['bytes'])

target = pins['targets'][0]
same('target.count', len(pins['targets']), 1)
same('target.module', target['module'], MODULE)
same('target.source_exact', boot[target['source_file']], archive[SOURCE])
same('target.audit_exact', boot[target['audit_file']], archive[AUDIT])
same('target.imports', imports_of(archive[SOURCE]), target['source_imports'])
same('target.audit_imports', imports_of(archive[AUDIT]), [MODULE])
same('target.endpoints', target['endpoints'], [ENDPOINT])
source_authority = pins['source_authorities'][MODULE]
review_body = boot[source_authority['file']]
exact('source_review.body', review_body, (14208, '8576e82ca9a1ca738d080712b905832bd79d0415f27cdad519cbdfbcbc64c365'))
review = json.loads(review_body)
same('source_review.genuine_uncompiled', review['status'], 'PASS_UNCOMPILED')
same('source_review.source', review['source']['sha256'], sha(archive[SOURCE]))
same('source_review.audit', review['audit']['sha256'], sha(archive[AUDIT]))
same('source_review.endpoint', review['endpoint'], ENDPOINT)
same('source_review.original_binders', review['public_type_shape']['original_binders'], 17)
same('source_review.original_premises', review['public_type_shape']['original_premises'], 14)
source_text = archive[SOURCE].decode()
audit_text = archive[AUDIT].decode()
short_endpoint = ENDPOINT.rsplit('.', 1)[1]
public_type = source_text.split('theorem ' + short_endpoint, 1)[1].split(':= by', 1)[0]
audit_type = audit_text.split('\nexample', 1)[1].split(':= by', 1)[0]
same('public_type.literal_match', public_type.strip(), audit_type.strip())
same('public_type.named_audit_application', audit_text.count('exact ' + ENDPOINT), 1)
same('public_type.axiom_print', audit_text.count('#print axioms ' + ENDPOINT), 1)
graph[MODULE] = target['source_imports']
same('graph.current_complete', run['source_graph'], graph)
same('graph.node_count', len(graph), 44)
for module, imports in graph.items():
    for dep in imports:
        check('graph.closed:' + module + ':' + dep, dep in graph or dep == 'Std')
seen, active = set(), set()
def visit(module):
    check('graph.acyclic:' + module, module not in active)
    if module in seen:
        return
    active.add(module)
    for dep in graph[module]:
        if dep in graph:
            visit(dep)
    active.remove(module)
    seen.add(module)
for module in graph:
    visit(module)

compile_text = archive[COMPILE].decode()
diagnostics = [{'line': int(m.group(1)), 'column': int(m.group(2)), 'message': m.group(3)}
               for m in re.finditer(r'\.lean:(\d+):(\d+): error: ([^\n]*)', compile_text)]
same('diagnostics.count', len(diagnostics), 11)
same('diagnostics.locations', sorted(set(x['line'] for x in diagnostics)), [83, 426, 444, 461])
same('diagnostics.line83_count', sum(x['line'] == 83 for x in diagnostics), 8)
check('diagnostics.recovery_sorryAx_present', 'sorryAx' in compile_text)
check('diagnostics.actual_endpoint_print', ENDPOINT in compile_text)
same('diagnostics.new_object_absent', OBJECT in archive, False)

library = read_json(ORIGINAL / 'LIBRARY_RECEIPT.json')
same('library.id', library['library_file_id'], 'libfile_3cf7d4ef3cf08191b3751cf70ce3511c')
same('library.version', library['current_version_number'], 0)
same('library.filename', library['file_name'], OUTER_NAME)
same('library.bytes', library['file_size_bytes'], len(outer))
xattrs = {n: os.getxattr(ORIGINAL / OUTER_NAME, n).decode() for n in ['user.library-file-id', 'user.library-file-version']}
same('library.actual_id_attribute', xattrs['user.library-file-id'], library['library_file_id'])
same('library.actual_version_attribute', xattrs['user.library-file-version'], '0')
materialization = read_json(ORIGINAL / 'MATERIALIZED_METADATA.json')
for prefix, data in [('outer', outer), ('inner', inner), ('job_log', job)]:
    same('materialization.' + prefix + '_bytes', materialization[prefix + '_bytes'], len(data))
    same('materialization.' + prefix + '_sha', materialization[prefix + '_sha256'], sha(data))
same('materialization.members', materialization['members'], 970)
same('materialization.original_requests', materialization['original_requests'], {'job_log': 1, 'artifact': 1})

original_paths = [f['path'] for f in files] + [
    'r64-eight18-native-controller.log', INPUT_MANIFEST, INTAKE,
    'r64-eight18-runtime-bootstrap-status.json', 'r64-eight18-runtime-hydration.json',
    'r64-eight18-runtime-hydration.log', 'runtime-evidence/export_receipt.json', 'runtime-evidence/job_outcomes.json']
for name in original_paths:
    write_bytes('original/' + name, archive[name])
for name in ['ORIGINAL_METADATA.json', 'ORIGINAL_JOB.log', 'LIBRARY_RECEIPT.json', 'MATERIALIZED_METADATA.json']:
    write_bytes(name, (ORIGINAL / name).read_bytes())
for name in ['PARENT_COMMIT.json', 'PARENT_PACKET_TREE.json', 'PARENT_WORKFLOWS_TREE.json']:
    write_bytes('authority/' + name, (HERE / 'authority' / name).read_bytes())
write_bytes('verify_original.py', Path(__file__).read_bytes())
write_bytes('PUBLIC_TYPE.txt', public_type.encode())
write_json('ARCHIVE_INVENTORY.json', {'schema': 1, 'outer': bind(outer), 'outer_members': outer_rows,
    'inner': bind(inner), 'inner_members': inventory, 'total_uncompressed_bytes': sum(r['bytes'] for r in inventory),
    'manifest_payload_count': 969, 'all_payload_sha256_and_crc32_passed': True,
    'archive_mode_authority': 'Original ZipInfo.external_attr; local extraction modes were normalized to 0644.'})
write_json('BOOTSTRAP_BINDINGS.json', {'schema': 1, 'commit': HEAD, 'tree': TREE, 'packet_root': ROOT,
    'packet_tree': PACKET_TREE, 'body_count': 881, 'rows': bootstrap_bindings,
    'all_local_archive_and_actual_git_blobs_match': True, 'old_histories_inherited_without_modification': True})
write_json('PROJECTION_BINDINGS.json', {'schema': 1, 'job': bind(job), 'parts': [
    {'path': 'log_parts/' + p.name, **bind(p.read_bytes())} for p in parts],
    'frames': 23, 'file_frames': 6, 'chunk_frames': 16, 'completion_frames': 1,
    'files': projected, 'complete_original_record': completion, 'byte_identity_verified': True})
write_json('ACCEPTED_INPUT_BINDINGS.json', {'schema': 1, 'count': 43, 'manifest': bind(archive[INPUT_MANIFEST]),
    'intake': bind(archive[INTAKE]), 'original_provider_rows': accepted['imports'],
    'current_sources': source_bindings, 'object_snapshot': expected_snapshot, 'symlink_snapshot': expected_links,
    'original_receipt_records': 35, 'original_receipt_distinct_bodies': 29,
    'new_collector_provider_requests': 0,
    'qualification': 'Old objects and runtime binaries are not exported in this original carrier. Their preservation is authenticated by the original launch snapshots and before/after runtime and accepted-input guard receipts, not by a new binary revalidation.'})
write_json('DIAGNOSTIC_LOCATIONS.json', {'schema': 1, 'compile_log': {'path': 'original/' + COMPILE, **bind(archive[COMPILE])},
    'diagnostics': diagnostics, 'distinct_lines': [83, 426, 444, 461], 'endpoint': ENDPOINT,
    'recovery_axioms': ['propext', 'sorryAx', 'Classical.choice', 'Quot.sound'],
    'recovery_endpoint_rejected': True, 'new_object': None, 'proof_diagnosis_or_repair_by_custody_agent': False})
write_json('CUSTODY.json', {'schema': 1, 'repository': 'taco-jpg/p196-algorithm', 'evidence_parent': HEAD,
    'evidence_root': EVIDENCE_ROOT, 'run_id': 51878673235, 'job_id': 160392620073, 'attempt': 1,
    'artifact_id': 17885245205, 'outer_archive': {'filename': OUTER_NAME, **bind(outer)},
    'inner_archive': {'filename': INNER_NAME, **bind(inner)}, 'job_log': bind(job),
    'original_root_log_acquisitions': 1, 'original_root_artifact_acquisitions': 1,
    'custody_agent_log_or_artifact_or_provider_acquisitions': 0,
    'library': {'library_file_id': library['library_file_id'], 'version': 0, 'actual_local_xattrs': xattrs},
    'full_archive_retained_in_library': True, 'git_original_subset_paths': ['original/' + n for n in original_paths],
    'complete_archive_inventory_and_manifest_retained': True,
    'bootstrap_all_881_bodies_inherited_from_parent': True,
    'private_transfer_metadata_read_or_published': False,
    'native_model_controller_helper_compiler_checker_replay_invocations_by_custody_agent': 0})
write_json('INDEPENDENT_ACTUAL_REVIEW.json', {'schema': 1,
    'status': 'PASS_ORIGINAL_EIGHT18_FAILED_CUSTODY_VALIDATION_NO_THEOREM_ACCEPTANCE',
    'reviewer': '/root/uniform_gluing',
    'independence': {'authored_current_controls': True, 'authored_original_eighteen_source': False,
        'original_source_author': '/root/audit_existing', 'genuine_source_reviewer': '/root/cap_continuation',
        'genuine_controls_reviewer': '/root', 'original_provider_collector': '/root',
        'current_review': 'Independent original-data verification, not an independent re-review of self-authored controls.'},
    'original_head': HEAD, 'genuine_control_review_commit': 'a72f2717303425b5ff4fb4c021991f1c76de3323',
    'genuine_control_review_body': bind(boot[control['file']]),
    'genuine_source_review_commit': 'f88f264c48c263729040577126fa49077c311ed5',
    'source': bind(archive[SOURCE]), 'audit': bind(archive[AUDIT]), 'literal_public_type': bind(public_type.encode()),
    'original_contract': {'binders': 17, 'premises': 14, 'source_and_audit_type_equal': True},
    'native_outcome': {'compile_returncode': 1, 'seconds': stage['seconds'], 'stages_started': 1,
        'object_present': False, 'replay_started': False, 'imported_audit_started': False,
        'endpoint_recovery_sorryAx_rejected': True, 'theorem_accepted': False},
    'preservation': {'accepted_input_count': 43, 'actual_links': 43, 'runtime_entries': 5151,
        'declared_runtime_records': 5145, 'runtime_regular_files': 4672, 'new_objects': 0,
        'whole_current_bootstrap_git_rows': 881, 'complete_inner_members': 970, 'manifest_payloads': 969,
        'all_original_before_after_guard_statuses': 'passed', 'all_sha256_crc_and_projection_bytes': 'passed'},
    'checks': len(checks), 'failed_checks': 0,
    'limits': ['No new binary revalidation of omitted accepted objects or runtime binaries.',
        'The literal audit source is preserved but was not executed after the failed compile.',
        'Original compiler/full-Std metadata nulls, provider keys and historical modes remain unchanged.',
        'No new mathematical finite-model computation, proof attempt, source repair or acceptance claim.']})
write_json('VERIFICATION.json', {'schema': 1, 'status': 'passed', 'checks': checks, 'check_count': len(checks),
    'new_provider_requests': 0, 'native_or_model_invocations': 0, 'verifier': bind(Path(__file__).read_bytes())})
write_json('OUTCOME.json', {'schema': 1, 'status': 'FAILED_ORIGINAL_EIGHT18_COMPILE_PRESERVED',
    'original': {'run_id': 51878673235, 'job_id': 160392620073, 'attempt': 1, 'head_sha': HEAD,
                 'head_branch': pins['proposed_branch'], 'workflow': pins['proposed_workflow'], 'artifact_id': 17885245205},
    'scope': pins['new_scope'], 'source': bind(archive[SOURCE]), 'audit': bind(archive[AUDIT]),
    'compile_log': {'path': 'original/' + COMPILE, **bind(archive[COMPILE])},
    'run_record': {'path': 'original/' + RUN, **bind(archive[RUN])},
    'native_processes_started': 1, 'compile_returncode': 1, 'compile_seconds': stage['seconds'],
    'error_entries': 11, 'error_lines': [83, 426, 444, 461],
    'object': None, 'official_replay': None, 'imported_audit': None,
    'recovered_endpoint_sorryAx_rejected': True, 'theorem_acceptance': False,
    'all43_accepted_inputs_and5151_runtime_guards': 'passed', 'old_compiles': 0, 'old_replays': 0,
    'canonical_key_updates': 0, 'new_source_edits': 0,
    'original_acquisitions': {'root_log': 1, 'root_artifact': 1, 'custody_agent': 0},
    'custody_verification_checks': len(checks), 'custody_failures': 0,
    'preservation': {'inner_members': 970, 'exported_payloads': 969, 'bootstrap_bodies': 881,
                     'projected_files': 6, 'projected_chunks': 16, 'projection_frames': 23,
                     'expected_absent_original_files': missing},
    'parent_preserves_all_prior_source_and_control_histories': True,
    'next_source_repair_is_separate_and_not_part_of_this_custody': True})
records = [{'path': p.relative_to(OUT).as_posix(), **bind(p.read_bytes()), 'mode': '100644'}
           for p in sorted(OUT.rglob('*')) if p.is_file()]
write_json('EVIDENCE_MANIFEST.json', {'schema': 1, 'parent': HEAD, 'root': EVIDENCE_ROOT,
    'self_excluded': True, 'records': records})
records = [{'path': p.relative_to(OUT).as_posix(), **bind(p.read_bytes()), 'mode': '100644'}
           for p in sorted(OUT.rglob('*')) if p.is_file()]
(HERE / 'PUBLICATION_ROWS.json').write_text(json.dumps(records, indent=2) + '\n')
summary = {'status': 'passed', 'checks': len(checks), 'packet_files': len(records),
           'packet_bytes': sum(r['bytes'] for r in records), 'inner_members': 970,
           'payloads': 969, 'bootstrap_bodies': 881, 'projected_files': 6, 'chunks': 16,
           'frames': 23, 'diagnostic_entries': 11, 'diagnostic_lines': [83, 426, 444, 461],
           'theorem_acceptance': False, 'new_native_or_provider_requests': 0}
(HERE / 'VERIFICATION_SUMMARY.json').write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps(summary))
