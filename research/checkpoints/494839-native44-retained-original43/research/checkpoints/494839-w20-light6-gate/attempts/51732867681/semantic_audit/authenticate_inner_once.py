#!/usr/bin/env python3
"""Read-only authentication of one retained light6 archive; never installs a cache."""
import hashlib
import io
import json
import math
from pathlib import Path, PurePosixPath
import re
import tarfile
import zipfile

import zstandard

BASE = Path('/dev/shm/p196_light6_failure_51732867681')
OWN = BASE / 'semantic_audit'
PARTIAL = OWN / 'raw/partial'
EVIDENCE = OWN / 'raw/evidence'
SOURCE = 'b6b9cb675c2a832be23802c9672507823e584db6'
RUN = 51732867681
JOB = 159925711278
FAILED = 'P196.W20ScalarT240.Terminal20To22Profile'
LIMIT = 128 * 1024 * 1024


def need(ok, message):
    if not ok:
        raise AssertionError(message)


def pin(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def read_json(path):
    return json.loads(path.read_bytes())


def save(name, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    p = OWN / name
    need(not p.exists(), 'Owned audit output already exists: ' + name)
    p.write_bytes(raw)
    return pin(raw)


def match(raw, expected, context):
    actual = pin(raw)
    for key in ('bytes', 'sha256', 'git_blob'):
        if key in expected:
            need(actual[key] == expected[key], context + ': ' + key)
    return actual


def safe(name):
    p = PurePosixPath(name)
    need(name and not p.is_absolute() and str(p) == name and
         '\\' not in name and '\0' not in name and ':' not in name and
         all(x not in ('', '.', '..') for x in p.parts), 'Unsafe member: ' + repr(name))
    return name


def module_path(module):
    return 'lean/' + module.replace('.', '/') + '.lean'


def output_paths(module):
    name = module.replace('.', '/')
    lib = '.lake/build/lib/lean/' + name
    ir = '.lake/build/ir/' + name
    return {lib + suffix for suffix in ('.olean', '.olean.hash', '.ilean', '.ilean.hash', '.trace')} | {ir + '.c', ir + '.c.hash'}


class BoundedReader:
    def __init__(self, stream):
        self.stream = stream
        self.count = 0

    def read(self, size=-1):
        need(size >= 0, 'Unbounded decompressor read requested')
        data = self.stream.read(size)
        self.count += len(data)
        need(self.count <= LIMIT, 'Decompressed archive exceeds128MiB')
        return data


def main():
    cfg_raw = (PARTIAL / 'evidence/INPUTS.json').read_bytes()
    cfg = json.loads(cfg_raw)
    artifact = read_json(PARTIAL / 'artifact-source.json')
    manifest = read_json(PARTIAL / 'cache-files.json')
    prebuild_raw = (PARTIAL / 'evidence/w20-prebuild-verification.json').read_bytes()
    resource_raw = (PARTIAL / 'evidence/w20-resource-monitor.json').read_bytes()
    prebuild, resource = json.loads(prebuild_raw), json.loads(resource_raw)
    intake_raw = (PARTIAL / 'evidence/w20-foundation31-intake.json').read_bytes()
    intake = json.loads(intake_raw)
    bound_raw = (PARTIAL / 'evidence/w20-downstream-cache-binding.json').read_bytes()
    bound = json.loads(bound_raw)
    toolchain_raw = (PARTIAL / 'evidence/lean-toolchain').read_bytes()
    toolchain = toolchain_raw.decode().strip()
    need(toolchain == 'leanprover/lean4:v4.19.0', 'Toolchain changed')
    need(artifact['source_commit'] == prebuild['source_commit'] == resource['source_commit'] ==
         intake['source_commit'] == bound['source_commit'] == SOURCE, 'Current source mismatch')
    need(artifact['inputs_sha256'] == prebuild['inputs_sha256'] == intake['inputs_sha256'] ==
         bound['inputs_sha256'] == pin(cfg_raw)['sha256'], 'Current INPUTS binding mismatch')
    need(artifact['environment']['GITHUB_RUN_ID'] == str(RUN) and
         artifact['environment']['GITHUB_RUN_ATTEMPT'] == '1', 'Actual run mismatch')
    need(pin(intake_raw)['sha256'] == bound['foundation_intake_sha256'] ==
         resource['foundation_intake_sha256'], 'Foundation intake binding mismatch')
    need(pin(prebuild_raw)['sha256'] == resource['driver_receipt_sha256'], 'Raw prebuild binding mismatch')
    need(prebuild['status'] == resource['driver_status'] == 'PREBUILD_FAILED_CANONICAL_NOT_RUN'
         and prebuild['canonical_started'] is False and prebuild['canonical_returncode'] is None
         and resource['canonical_was_started'] is False and resource['actual_canonical_returncode'] is None
         and resource['driver_returncode'] == 1 and resource['status'] == 'failed', 'Actual failure status mismatch')
    need(prebuild['errors'] == [] and resource['violations'] == [] and resource['termination'] is None,
         'Unexpected driver/resource failure')
    need(prebuild['failed_or_blocked_modules'] == [FAILED], 'Unexpected failed or blocked target')
    need(resource['memory_limit_bytes'] == 6442450944 and resource['invocation_limit_seconds'] ==
         resource['module_limit_seconds'] == 1200, 'Resource limit mismatch')
    need(prebuild['prebuild_ledger_modified'] is False and prebuild['replay_keys_written_by_driver'] is False
         and resource['replay_ledger_modified_by_monitor'] is False and artifact['ledger_modified'] is False
         and artifact['acceptance_inferred'] is False, 'Unexpected ledger/acceptance claim')

    # All non-tar bytes were saved once before this script. Authenticate their exact archive manifest.
    actual_outer = {str(p.relative_to(PARTIAL)): p for p in PARTIAL.rglob('*') if p.is_file()}
    need(set(artifact['preserved_files']) == set(actual_outer) - {'artifact-source.json'}, 'Outer preserved membership')
    for name, expected in artifact['preserved_files'].items():
        safe(name)
        match(actual_outer[name].read_bytes(), expected, 'Outer ' + name)
    for p in EVIDENCE.rglob('*'):
        if not p.is_file():
            continue
        name = p.name
        matches = [q for q in actual_outer.values() if q.name == name]
        need(len(matches) == 1, 'Evidence duplicate correspondence: ' + name)
        need(p.read_bytes() == matches[0].read_bytes(), 'Evidence duplicate changed: ' + name)

    foundation = set(cfg['expected_existing143_sha256'])
    selected = {p[len('lean/'):-len('.lean')].replace('/', '.') for p in cfg['source_files']}
    closure = cfg['preservation_import_closure_sha256']
    need(len(foundation) == 143 and len(selected) == 6 and not foundation & selected
         and set(closure) == foundation | selected and len(closure) == 149, '143+6 source partition')
    need(closure == artifact['current_import_closure_sha256'] == bound['current_import_closure_sha256'],
         'Preserved source closure binding')
    need(len(cfg['current_import_closure_sha256']) == 54 and
         cfg['current_import_closure_sha256'] == cfg['required_import_closure_sha256'] ==
         bound['selected_import_closure_sha256'] and all(
             closure[m] == sha for m, sha in cfg['current_import_closure_sha256'].items()),
         'Current54 source dependency closure binding')
    sources = {}
    source_paths = {str(p.relative_to(PARTIAL / 'sources')) for p in (PARTIAL / 'sources').rglob('*.lean')}
    need(source_paths == {module_path(m) for m in closure}, 'Actual source file membership')
    for module, sha in closure.items():
        path = module_path(module)
        raw = (PARTIAL / 'sources' / path).read_bytes()
        obj = match(raw, {'sha256': sha}, 'Source ' + module)
        if path in cfg['source_files']:
            match(raw, cfg['source_files'][path], 'Selected source ' + module)
        else:
            need(sha == cfg['expected_existing143_sha256'][module] == intake['objects'][module]['source_sha256'],
                 'Foundation source changed: ' + module)
        sources[module] = {'path': path, **obj}

    rows = prebuild['rows']
    need(len(rows) == 6 and {x['module'] for x in rows} == selected, 'Actual six target rows')
    built = {x['module'] for x in rows if x['status'] == 'built-unreplayed' and x['returncode'] == 0}
    need(len(built) == 5 and selected - built == {FAILED}, 'Actual successful object count')
    streams = {}
    for row in rows:
        need(row['command'] == ['lake', 'build', row['module']] and row['capture']['full_capture'] is True,
             'Original command/full capture changed')
        for kind in ('stdout', 'stderr'):
            original = row['capture'][kind]
            name = row['module'] + '.' + kind + '.log'
            raw = (PARTIAL / 'evidence/w20-prebuild-logs' / name).read_bytes()
            streams[name] = {'relative_path': 'raw/partial/evidence/w20-prebuild-logs/' + name,
                             **match(raw, original, 'Actual stream ' + name)}
    failure_text = (PARTIAL / 'evidence/w20-prebuild-logs' / (FAILED + '.stdout.log')).read_text()
    error_lines = [line for line in failure_text.splitlines()
                   if 'error:' in line and re.search(r'\.lean:\d+:\d+:', line)]
    need(len(error_lines) == 1 and '124:4' in error_lines[0] and 'no goals to be solved' in error_lines[0],
         'Actual sole failure site differs')
    invocations = resource['invocations']
    need(len(invocations) == 6 and {x['module'] for x in invocations} == selected
         and all(x['kind'] == 'compile' for x in invocations), 'Unexpected native invocation scope')
    need(set(resource['module_totals_seconds']) == selected and
         set(resource['preserved_foundation_modules']) == foundation and
         resource['preserved_unreplayed_modules'] == [], 'Native selected/foundation scope mismatch')
    for module in selected:
        measured = sum(x['elapsed_seconds'] for x in invocations if x['module'] == module)
        need(math.isfinite(measured) and 0 < measured < 1200 and
             abs(measured - resource['module_totals_seconds'][module]) < 1e-9, 'Actual cost mismatch: ' + module)

    expected_files = manifest['files']
    need(len(expected_files) == 1038 and sum(p['bytes'] for p in expected_files.values()) == 123023787,
         'Exact1038-file expansion differs')
    need(set(manifest['modules']) == foundation | selected, 'Cache module membership differs')
    for module in foundation | built:
        need(set(manifest['modules'][module]) == output_paths(module), 'Seven-file membership: ' + module)
    failed_ilean = '.lake/build/lib/lean/' + FAILED.replace('.', '/') + '.ilean'
    need(manifest['modules'][FAILED] == [failed_ilean], 'Failed target emitted unexpected outputs')
    need(set(expected_files) == set().union(*(output_paths(m) for m in foundation | built)) |
         {'.lake/kernel-replay-ok.json', failed_ilean}, 'Exact tar member set differs')
    for name, obj in expected_files.items():
        safe(name)
        need(name.startswith('.lake/') and obj['archive_type'] == 'regular' and
             isinstance(obj['bytes'], int) and 0 <= obj['bytes'] <= 64*1024*1024, 'Manifest member bounds')

    # This marker is exclusive: never rerun the inner read after a partial or completed attempt.
    with (OWN / 'INNER_READ_STARTED.json').open('x') as out:
        json.dump({'source_commit': SOURCE, 'run_id': RUN, 'one_inner_read_only': True}, out)
    with zipfile.ZipFile(BASE / 'partial.zip') as z:
        compressed = z.read(artifact['archive'])
    match(compressed, {'bytes': artifact['archive_bytes'], 'sha256': artifact['archive_sha256']}, 'Inner compressed archive')
    need(len(compressed) == 36535212 and pin(compressed)['sha256'] ==
         '7428b8ced146d098a4458b59c74b0bb40ae49dc3e2477dc17524d3fd8bc02495', 'Inner archive immutable identity')
    inventory, retained = {}, {}
    reader = BoundedReader(zstandard.ZstdDecompressor().stream_reader(io.BytesIO(compressed)))
    with tarfile.open(fileobj=reader, mode='r|') as tar:
        for member in tar:
            name = safe(member.name)
            need(name not in inventory and name in expected_files and member.isfile()
                 and member.type in (tarfile.REGTYPE, tarfile.AREGTYPE) and member.sparse is None
                 and not member.issym() and not member.islnk(), 'Unsafe or unexpected tar member: ' + name)
            need(member.size == expected_files[name]['bytes'], 'Tar size mismatch: ' + name)
            stream = tar.extractfile(member)
            need(stream is not None, 'Missing regular tar payload')
            raw = stream.read(member.size + 1)
            need(len(raw) == member.size, 'Tar payload size mismatch')
            inventory[name] = {'archive_type': 'regular', **match(raw, expected_files[name], 'Tar ' + name)}
            if name.endswith(('.olean', '.trace')) or name == '.lake/kernel-replay-ok.json':
                retained[name] = raw
    while True:
        tail = reader.read(1024 * 1024)
        if not tail:
            break
        need(not any(tail), 'Unexpected nonzero decompressed trailer')
    need(set(inventory) == set(expected_files), 'Incomplete inner member inventory')
    ledger_raw = retained.pop('.lake/kernel-replay-ok.json')
    (OWN / 'raw/actual-kernel-replay-ok.json').write_bytes(ledger_raw)
    objects = {}
    for module in sorted(foundation | built):
        stem = '.lake/build/lib/lean/' + module.replace('.', '/')
        digest = hashlib.sha256(toolchain.encode())
        digest.update(retained[stem + '.olean'])
        digest.update(retained[stem + '.trace'])
        objects[module] = {'actual_object_key': digest.hexdigest(),
                           'olean_sha256': inventory[stem + '.olean']['sha256'],
                           'trace_sha256': inventory[stem + '.trace']['sha256'],
                           'source_sha256': closure[module]}
    del retained
    # Persist derived facts immediately, so any later metadata issue cannot cause a second inner read.
    inner_pin = save('INNER_INVENTORY.json', inventory)
    object_pin = save('OBJECT_KEYS.json', objects)
    pass_pin = save('INNER_READ_RECEIPT.json', {
        'status': 'EXACT_SINGLE_PASS_BYTES_AUTHENTICATED', 'inner_reads': 1,
        'compressed_archive': pin(compressed), 'regular_member_count': len(inventory),
        'payload_bytes': sum(x['bytes'] for x in inventory.values()),
        'decompressed_stream_bytes': reader.count, 'actual_objects': len(objects),
        'inventory': inner_pin, 'object_keys': object_pin, 'ledger': pin(ledger_raw),
        'object_key_algorithm': 'SHA256(toolchain.strip().encode() + original_olean_bytes + original_trace_bytes)',
        'algorithm_source_git_blob': 'c1985089edbaa433a0d3ac2a0763643bd074554e',
        'cache_installed': False, 'compiler_or_checker_executed': False})

    ledger = json.loads(ledger_raw)
    match(ledger_raw, cfg['accepted31']['actual_ledger'], 'Actual original ledger')
    need(isinstance(ledger, dict) and len(ledger) == 6591 and pin(ledger_raw)['sha256'] ==
         intake['original_actual_ledger_sha256'] == intake['ledger_after_closure_sha256'] ==
         bound['prebuild_ledger_sha256'] == prebuild['ledger_before_sha256'], 'Unchanged actual6591 ledger')
    need((PARTIAL / 'evidence/w20-foundation43-prebuild-ledger.json').read_bytes() == ledger_raw,
         'Inner ledger differs from original prebuild snapshot')
    need(not selected & set(ledger), 'A selected first-replay key already exists')
    need({m: objects[m] for m in foundation} == intake['objects'] == bound['authenticated_foundation_objects'],
         '143 actual foundation keys or source/trace/olean pins changed')
    old = intake['old_archive_files']
    need(len(old) == 1002 and set(old) == set().union(*(output_paths(m) for m in foundation)) |
         {'.lake/kernel-replay-ok.json'}, 'Original foundation1002-file scope')
    for name, obj in old.items():
        need(inventory[name]['sha256'] == obj['sha256'] and inventory[name]['bytes'] == obj['bytes'],
             'Unchanged foundation payload: ' + name)
    need({k: v for k, v in old.items() if k != '.lake/kernel-replay-ok.json'} ==
         bound['foundation_output_files'], 'Foundation output receipt binding')
    need(intake['prior_object_resources'] == bound['prior_object_resources'] ==
         resource['prior_foundation_object_resources'] == prebuild['prior_foundation_object_resources'],
         'Original same-object cost lineage changed')
    peers = intake['receipt_authenticated_unselected_keys']
    need(len(peers) == 7 and peers == bound['receipt_authenticated_unselected_keys'] and
         all(m not in ledger for m in peers), 'Seven actual historical absences changed')
    need({m for m in foundation if ledger.get(m) != objects[m]['actual_object_key']} == set(peers),
         'Foundation ledger/object continuity mismatch')
    need({m: ledger.get(m) for m in foundation} == intake['ledger_entries_for_closure'] ==
         bound['foundation_ledger_entries'], 'Actual foundation ledger entries changed')
    accepted = {**intake['accepted_prior_module_keys'], **intake['accepted_module_keys']}
    need(len(intake['accepted_prior_module_keys']) == 75 and len(intake['accepted_module_keys']) == 31
         and len(accepted) == 106 and accepted == bound['accepted_prior_module_keys']
         and all(ledger[m] == key == objects[m]['actual_object_key'] for m, key in accepted.items()),
         '106 prior accepted keys changed')

    new_objects, new_costs = {}, {}
    resource_pin = pin(resource_raw)
    for module in sorted(built):
        row = next(x for x in rows if x['module'] == module)
        output = {'lean/' + path: inventory[path] for path in sorted(output_paths(module))}
        need(set(output) == set(row['output_files']) and all(
            output[p]['bytes'] == row['output_files'][p]['bytes'] and
            output[p]['sha256'] == row['output_files'][p]['sha256'] for p in output),
            'Actual successful output receipt: ' + module)
        new_objects[module] = {**objects[module], 'source': sources[module],
                               'output_files': output, 'ledger_entry_present': False,
                               'status': 'BUILT_UNREPLAYED_NO_ACCEPTANCE'}
        new_costs[module] = {**objects[module],
                            'compile_replay_seconds': resource['module_totals_seconds'][module],
                            'compile_seconds': resource['module_totals_seconds'][module],
                            'replay_seconds': 0, 'official_replay_performed': False,
                            'source_commit': SOURCE, 'run_id': RUN, 'job_id': JOB,
                            'resource_receipt': resource_pin,
                            'cost_kind': 'observed_actual_same_object_native_compile_only',
                            'failed_source_costs_included': False}
    failed_source = (PARTIAL / 'sources' / module_path(FAILED)).read_text()
    direct_imports = re.findall(r'^import ([A-Za-z0-9_.]+)\s*$', failed_source, re.M)
    need(direct_imports and all(m == 'Std' or m in objects for m in direct_imports), 'Failed direct import unavailable')
    new_pin = save('NEW_FIVE_OBJECTS.json', new_objects)
    cost_pin = save('NEW_FIVE_OBJECT_RESOURCES.json', new_costs)
    sources_pin = save('SOURCE_INVENTORY.json', sources)
    stream_pin = save('RAW_STREAM_INVENTORY.json', streams)
    foundation_pin = save('UNCHANGED_FOUNDATION_OBJECTS.json', {m: objects[m] for m in sorted(foundation)})
    auth = {
        'schema': 'p196-light6-failed-attempt-independent-inner-authentication-v1',
        'status': 'AUTHENTICATED_FIVE_BUILT_UNREPLAYED_ONE_FAILED_NO_CANONICAL',
        'source_commit': SOURCE, 'run_id': RUN, 'job_id': JOB, 'run_attempt': 1,
        'actual_inputs': pin(cfg_raw), 'original_outer_authentication': pin((BASE / 'DOWNLOAD_AUTHENTICATION.json').read_bytes()),
        'inner_read_receipt': pass_pin, 'inner_inventory': inner_pin,
        'source_inventory': sources_pin, 'actual_object_keys': object_pin,
        'new_five_objects': new_pin, 'new_five_object_resources': cost_pin,
        'unchanged_foundation_objects': foundation_pin, 'raw_stream_inventory': stream_pin,
        'raw_prebuild': pin(prebuild_raw), 'raw_resource': resource_pin,
        'actual_ledger': {**pin(ledger_raw), 'entries': 6591, 'unchanged': True},
        'counts': {'source_modules': 149, 'foundation_modules': 143, 'actual_objects': 148,
                   'foundation_outputs': 1001, 'new_complete_outputs': 35, 'new_objects': 5,
                   'failed_modules': 1, 'failed_ilean_files': 1, 'inner_regular_files': 1038,
                   'native_compile_invocations': 6, 'foundation_invocations': 0, 'replay_invocations': 0,
                   'official_replays': 0, 'canonical_invocations': 0, 'ledger_entries': 6591,
                   'actual_preserved_accepted_keys': 106, 'original_documented_absent_keys': 7},
        'successful_modules': sorted(built), 'actual_successful_costs': {m: resource['module_totals_seconds'][m] for m in sorted(built)},
        'failure': {'module': FAILED, 'source': sources[FAILED], 'actual_native_seconds': resource['module_totals_seconds'][FAILED],
                    'error_lines': error_lines, 'direct_imports': direct_imports, 'all_direct_import_objects_present': True,
                    'olean_present': False, 'trace_present': False, 'only_emitted_ilean': inventory[failed_ilean],
                    'cost_attached_to_new_object': False},
        'canonical': {'started': False, 'returncode': None, 'driver_returncode': 1,
                      'monitor_canonical_returncode_field_means': resource['canonical_returncode_field_means']},
        'resource': {'violations': [], 'termination': None, 'memory_limit_bytes': 6442450944,
                     'invocation_limit_seconds': 1200, 'max_tree_sampled_rss_bytes': resource['max_tree_sampled_rss_bytes'],
                     'max_tree_sampled_virtual_bytes': resource['max_tree_sampled_virtual_bytes']},
        'evidence_notes': ['All224 original non-tar members are saved under raw/partial and raw/evidence.',
                           'The inner compressed member was read exactly once and every regular payload was hash-checked.',
                           'Source identities, toolchain and exact byte concatenation determine all148 actual object keys.',
                           'Original known foundation costs and seven ledger absences are preserved without synthesis.',
                           'No proof acceptance is inferred from a successful build or this artifact authentication.'],
        'execution': {'network_download': False, 'inner_archive_reads': 1, 'cache_installation': False,
                      'live_cache_or_ledger_modified': False, 'compiler_or_checker_executed': False,
                      'canonical_executed': False, 'reference_mutated': False},
        'blocking_defects': []}
    auth_pin = save('AUTHENTICATION.json', auth)
    print(json.dumps({'authentication': auth_pin, 'counts': auth['counts'],
                      'costs': auth['actual_successful_costs'], 'failure_seconds': auth['failure']['actual_native_seconds']}, sort_keys=True))


if __name__ == '__main__':
    main()
