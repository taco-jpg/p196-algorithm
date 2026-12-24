#!/usr/bin/env python3
"""Validate exact retained shared360 proof evidence without native execution."""
from datetime import datetime
import json
from pathlib import Path, PurePosixPath
import re
import stat
import tarfile
import zipfile
from accepted_export import validate_export_zip
from portable_common import (ALLOWED_AXIOMS, LIMITS, STRICT_FLAGS, audit_text,
    digest, imports, pin, require, safe_member, save_json, source_endpoints,
    stage_evidence, uncomment, verify)
from typed_header_parser import parse_checked_headers

ROOT = Path('/workspace/scratch/daec73a8d73c/p196-r60-bindings')
HERE = Path(__file__).resolve().parent
BUNDLE, ACTUAL = ROOT / 'shared360_candidate', ROOT / 'shared360_actual'
STD_SOURCES = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/src/lean')
CORE_ZIP = Path('/workspace/scratch/41adaf5a294f/accepted_native22_inputs/P196_Native22_SharedData_Accepted_51608119836.zip')
COMMIT = 'f331e8b1df23fe41f07f48dfafdc479d9a57432f'
PINS_SHA = '7aa6f3df96fb2670ef8e2c27102881cc372eee21c3075eb379defd90ffd5664a'
ZIP_SHA = '054da36812bf6fc67cdc3bec5a12eaeadf15a68a6ebc7d833038b4514fbea0ad'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
TARGET, CORE = PREFIX + 'SavedRup19592_19719CoreHints', PREFIX + 'CoreData'
SMALL = [PREFIX + 'RupComposition', PREFIX + 'SavedRup19528_19591CoreHints']
STAGES = ('compile', 'replay', 'audit')

def identity(raw): return {'bytes': len(raw), 'sha256': digest(raw)}
def pair(row): return {key: row[key] for key in ('bytes', 'sha256')}
def checked(raw, expected):
    require(identity(raw) == pair(expected), 'exact retained byte identity')
    return raw
def record(path): return {'path': str(path), **pin(path)}

def custom_sources(pins, read):
    spec = pins['dependency_archive']; verify(BUNDLE / spec['file'], spec)
    raw = read('original_small_dependency_manifest.json')
    require(digest(raw) == spec['manifest_sha256'], 'original small dependency manifest')
    manifest = json.loads(raw); sources = {}
    require([r['module'] for r in manifest['modules']] == SMALL, 'exact accepted small subset')
    with tarfile.open(BUNDLE / spec['file'], 'r:gz') as package:
        require(package.extractfile('MANIFEST.json').read() == raw, 'same accepted package manifest')
        for row in manifest['modules']:
            for field in ['source', 'object']:
                require(pair(row[field]) == pins['accepted_imports'][row['module']][field], 'small import identity')
                data = checked(package.extractfile(row[field + '_member']).read(), row[field])
                if field == 'source': sources[row['module']] = data.decode()
    spec = pins['coredata_artifact']; expected = pins['accepted_imports'][CORE]
    entry, index_raw, report_raw = validate_export_zip(spec, CORE_ZIP,
        {'source_sha256': expected['source']['sha256'], 'object_sha256': expected['object']['sha256']})
    require(read('inherited_evidence/coredata/accepted_objects.json') == index_raw and
            read('inherited_evidence/coredata/original_verification.json') == report_raw,
            'exact original accepted CoreData report and object index')
    relocation = json.loads(read('inherited_evidence/coredata/relocation.json'))
    require(relocation['status'] == 'EXACT_ORIGINAL_ACCEPTED_BYTES_RESTORED' and
            relocation['module'] == CORE and relocation['artifact'] == spec and
            relocation['accepted_object_entry'] == entry and relocation['new_native_calls'] == 0,
            'exact CoreData relocation with no proof rerun')
    with zipfile.ZipFile(CORE_ZIP) as original:
        sources[CORE] = checked(original.read(spec['prefix'] + '/source.lean'), expected['source']).decode()
        checked(original.read(spec['prefix'] + '/module.trace'), entry['files']['module.trace'])
    metadata = json.loads(read('input_evidence/coredata_artifact_api.json'))
    run = json.loads(read('input_evidence/coredata_run_api.json'))
    require(metadata['id'] == spec['id'] and metadata['name'] == spec['artifact_name'] and
            metadata['digest'] == 'sha256:' + spec['sha256'] and metadata['size_in_bytes'] == spec['bytes'] and
            metadata['workflow_run']['id'] == spec['run'] and metadata['workflow_run']['head_sha'] == spec['head_sha'],
            'actual original CoreData artifact identity')
    require(run['id'] == spec['run'] and run['run_attempt'] == 1 and run['head_sha'] == spec['head_sha'] and
            run['status'] == 'completed' and run['conclusion'] == 'failure', 'original workflow failure remains explicit')
    require(set(sources) == set(pins['accepted_modules']), 'complete custom import inventory')
    return sources, relocation

def context(pins, row, sources, runtime):
    closure = {}
    def visit(module):
        if module in closure: return
        if module.startswith('P196.'):
            require(module in pins['accepted_imports'] and module in sources, 'unaccepted custom import')
            expected, text = pins['accepted_imports'][module], sources[module]
        else:
            stem, expected = module.replace('.', '/'), {}
            for field, prefix, suffix in [('source', 'src/lean/', '.lean'), ('object', 'lib/lean/', '.olean')]:
                entry = runtime[prefix + stem + suffix]
                require(entry['kind'] != 'symlink', 'regular standard import')
                expected[field] = pair(entry)
            text = checked((STD_SOURCES / (stem + '.lean')).read_bytes(), expected['source']).decode()
        closure[module] = expected
        for child in imports(text): visit(child)
    for module in row['imports']: visit(module)
    return {'module': TARGET, 'source': row['source'], 'audit': row['audit'], 'imports': closure,
        'compiler_sha256': pins['runtime']['compiler_sha256'], 'checker_sha256': pins['runtime']['checker_sha256'],
        'strict_flags': pins['strict_flags'], 'resource_limits': pins['resource_limits'], 'endpoints': row['endpoints']}

def main():
    require(__debug__, 'accepted-export assertions enabled')
    raw_pins = (BUNDLE / 'pins.json').read_bytes(); require(digest(raw_pins) == PINS_SHA, 'exact released profile')
    pins = json.loads(raw_pins)
    require(not pins['preparation_hold'] and pins['release_reference'] and
            [r['module'] for r in pins['targets']] == [TARGET] and
            pins['accepted_modules'] == [CORE] + SMALL and
            pins['strict_flags'] == STRICT_FLAGS and pins['resource_limits'] == LIMITS and
            pins['allowed_axioms'] == sorted(ALLOWED_AXIOMS), 'released exact single-module controls')
    for name, expected in pins['prepared_files'].items(): verify(BUNDLE / name, expected)
    for name in ['portable_common.py', 'typed_header_parser.py', 'accepted_export.py']:
        verify(HERE / name, pins['prepared_files'][name])
    row = pins['targets'][0]; stem = TARGET.rsplit('.', 1)[1]
    source = checked((BUNDLE / row['source_file']).read_bytes(), row['source'])
    audit = checked((BUNDLE / row['audit_file']).read_bytes(), row['audit'])
    require(row['source']['sha256'] == 'f901cc656c44fe138a30f208de6fd6567b4677b68a758ae812de612b300f7542' and
            len(row['endpoints']) == 1080 and source_endpoints(source.decode()) == row['endpoints'] and
            imports(source.decode()) == row['imports'] and audit.decode() == audit_text(TARGET, row['endpoints']),
            'unchanged formal source and exact imported audit')
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b|#eval|skipKernelTC', uncomment(source.decode())),
            'no unchecked source commands')
    actual_zip = ACTUAL / 'artifact.zip'; zip_pin = verify(actual_zip, {'bytes': 1555614, 'sha256': ZIP_SHA})
    candidates = json.loads((ACTUAL / 'artifacts.json').read_text())['artifacts']
    artifacts = [r for r in candidates if r['id'] == 17797054621]; require(len(artifacts) == 1, 'unique actual artifact')
    artifact = artifacts[0]; run = json.loads((ACTUAL / 'run.json').read_text())
    require(artifact['workflow_run']['id'] == 51659157094 and artifact['workflow_run']['head_sha'] == COMMIT and
            artifact['digest'] == 'sha256:' + ZIP_SHA and artifact['size_in_bytes'] == zip_pin['bytes'], 'actual artifact/run/source binding')
    require(run['id'] == 51659157094 and run['head_sha'] == COMMIT and run['run_attempt'] == 1 and
            run['status'] == 'completed' and run['conclusion'] == 'success', 'exact actual completed successful workflow')
    with zipfile.ZipFile(actual_zip) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)) and archive.testzip() is None, 'unique CRC-valid ZIP')
        for item in archive.infolist():
            safe_member(item.filename); require(not stat.S_ISLNK(item.external_attr >> 16), 'regular artifact members')
        def read(name, expected=None):
            data = archive.read(name)
            return checked(data, expected) if expected is not None else data
        require(read('pins.json') == raw_pins, 'actual executed profile exact bytes')
        result = json.loads(read('run.json'))
        require(result['status'] == 'PASS_SHARED360_TARGET_ONLY' and result['target'] == TARGET and
                result['pins_sha256'] == PINS_SHA and result['native_processes_started'] == 3 and
                result['accepted_dependency_recompilations'] == result['accepted_dependency_replays'] == 0 and
                result['endpoint_count'] == 1080 and not result['global_refutation_claim'] and
                not result['P196_resolved_claim'], 'exact three native stages and zero dependency reruns')
        sources, relocation = custom_sources(pins, read)
        manifest_raw = read('runtime_provenance/MANIFEST.json')
        require(digest(manifest_raw) == pins['runtime']['manifest_sha256'], 'original runtime manifest')
        manifest = json.loads(manifest_raw)
        require(manifest['status'] == 'OFFICIAL_RUNTIME_AND_SOURCE_EXPORT_PASSED', 'accepted original runtime export')
        execution = json.loads(read('runtime_provenance/execution.json', manifest['files']['execution.json']))
        runtime_raw = read('runtime_provenance/runtime-files.json', manifest['files']['runtime-files.json'])
        require(digest(runtime_raw) == pins['runtime']['runtime_files_sha256'] and
                execution['compiler_sha256'] == pins['runtime']['compiler_sha256'] and
                execution['checker_sha256'] == pins['runtime']['checker_sha256'] and
                execution['checker_commit'] == pins['runtime']['checker_source_commit'], 'exact runtime/compiler/checker')
        require(digest(read('runtime_provenance/lean4checker-source.bundle')) == pins['runtime']['checker_bundle_sha256'],
                'same original official checker source bundle')
        runtime = json.loads(runtime_raw); expected = context(pins, row, sources, runtime['files'])
        object_member = f'stages/{stem}/compile/attempt_0001/owned.olean'
        object_pin = identity(read(object_member))
        require(object_pin == {'bytes': 2291136, 'sha256': 'bfb8951575442eeb0981bfad58502d674d2673f43585e24f747372321af337ea'},
                'exact actual shared360 compiled object')
        require(len(result['modules']) == 1, 'one accepted new module')
        module = result['modules'][0]
        require(module['module'] == TARGET and module['status'] == 'THREE_STAGES_PASSED' and
                module['source'] == row['source'] and module['object'] == object_pin and
                module['endpoint_count'] == 1080, 'actual module acceptance identity')
        stages, seen, previous_finish, headers = [], [], None, None
        for stage in STAGES:
            base = f'stages/{stem}/{stage}/attempt_0001'
            member = base + '/receipt.json'; raw = read(member); receipt = json.loads(raw); seen.append(member)
            require(receipt['module'] == TARGET and receipt['stage'] == stage and receipt['status'] == 'PASSED' and
                    receipt['returncode'] == 0 and receipt['origin_pins_sha256'] == PINS_SHA and
                    receipt['input_pins'] == receipt['after_pins'] == expected and
                    receipt['resource_limits'] == LIMITS and 'after_state_capture_error' not in receipt and
                    'error' not in receipt, 'successful actual native stage with unchanged complete context')
            start, finish = datetime.fromisoformat(receipt['started_at']), datetime.fromisoformat(receipt['finished_at'])
            require(finish >= start and receipt['seconds'] >= 0 and isinstance(receipt['native_pid'], int) and
                    (previous_finish is None or start >= previous_finish), 'actual serial native stage timing')
            previous_finish = finish
            read(base + '/source.lean.snapshot', row['source']); read(base + '/audit.lean.snapshot', row['audit'])
            require(receipt['owned_object']['file'] == object_member and pair(receipt['owned_object']) == object_pin,
                    'same retained object in every accepted stage')
            env = receipt['environment']; objects = env['LEAN_PATH']; work = str(PurePosixPath(objects).parent)
            require(objects == work + '/objects' and work.endswith('/r60-shared360-work'), 'single exact object namespace')
            output = str(PurePosixPath(work).parent / 'r60-shared360-result')
            sysroot = work + '/runtime/' + runtime['prefix']
            expected_env = {'PATH': sysroot + '/bin:/usr/bin:/bin', 'LEAN_PATH': objects, 'LEAN_SYSROOT': sysroot,
                'LEAN_NUM_THREADS': '1', 'KERNEL_REPLAY_JOBS': '1', 'KERNEL_REPLAY_BATCH_SIZE': '1',
                'LD_LIBRARY_PATH': sysroot + '/lib/lean:' + sysroot + '/lib', 'OMP_NUM_THREADS': '1',
                'OPENBLAS_NUM_THREADS': '1', 'LC_ALL': 'C.UTF-8', 'TZ': 'UTC', 'TMPDIR': output + '/' + base + '/tmp'}
            require(env == expected_env, 'exact recorded runtime environment')
            command = [sysroot + '/bin/lean', *STRICT_FLAGS, '--root=' + objects]
            if stage == 'compile':
                command += ['-o', output + '/' + object_member, objects + '/' + TARGET.replace('.', '/') + '.lean']
                require(receipt['object_before'] is None, 'fresh compilation only')
            elif stage == 'replay': command = [work + '/runtime/lean4checker', '--verbose', TARGET]
            else: command += [objects + '/_audits/' + stem + '.lean']
            require(receipt['command'] == command, 'exact strict native command')
            if stage != 'compile':
                alias = {'module': TARGET, **object_pin}
                require(receipt['object_before'] == object_pin and
                        receipt['target_alias_before'] == receipt['target_alias_after'] == alias,
                        'same owned replay/audit object before and after')
            if stage == 'audit':
                require(receipt['executed_audit_before'] == receipt['executed_audit_after'] == row['audit'] and
                        receipt['executed_audit_path'] == command[-1], 'actual imported audit identity')
            require(relocation['current_source'] == objects + '/' + CORE.replace('.', '/') + '.lean' and
                    relocation['current_object'] == objects + '/' + CORE.replace('.', '/') + '.olean', 'same CoreData lookup root')
            log = read(receipt['log']['file'], receipt['log']).decode()
            evidence = stage_evidence(stage, log, TARGET, row['endpoints'])
            require(evidence == receipt['evidence'], 'exact retained native log evidence')
            if stage == 'audit': headers = parse_checked_headers(log, row['endpoints'])
            stages.append({'stage': stage, 'status': 'ACTUAL_PASSED', 'returncode': 0,
                'receipt': {'member': member, **identity(raw)}, 'log': receipt['log'],
                'owned_object': receipt['owned_object'], 'seconds': receipt['seconds'],
                'command': command, 'evidence': evidence, 'new_native_processes': 0})
        require(set(seen) == {name for name in names if re.fullmatch(r'stages/.+/(compile|replay|audit)/attempt_\d+/receipt\.json', name)},
                'no omitted or additional native stages')
        allowed = [f'stages/{stem}/{stage}/attempt_0001/' for stage in STAGES]
        require(all(any(name.startswith(prefix) for prefix in allowed) for name in names
                    if name.startswith('stages/') and not name.endswith('/')), 'no other module or attempt evidence')
        require([s['stage'] for s in module['stages']] == list(STAGES) and
                all(s['disposition'] == 'NEW_ACCEPTED_STAGE' and s['new_native_processes'] == 1 for s in module['stages']),
                'three new actual stages only')
        counts = {suffix: sum(n.endswith(suffix) for n in row['endpoints']) for suffix in ['_binding', '_mem', '_entailed']}
        require(all(n == 360 for n in counts.values()) and len(headers) == 1080, 'all exact hint theorem families')
        require(not result['runtime_reuse']['runtime_rebuilt'] and not result['runtime_reuse']['checker_rebuilt'],
                'no runtime or checker rebuild')
        acceptance = {'schema': 'p196-r60-shared360-actual-acceptance-v1',
            'status': 'ALL_THREE_ACTUAL_NATIVE_STAGES_ACCEPTED', 'source_commit': COMMIT,
            'run_id': run['id'], 'artifact_id': artifact['id'], 'run_attempt': 1,
            'whole_workflow_status': run['status'], 'whole_workflow_conclusion': run['conclusion'],
            'actual_archive': {'path': str(actual_zip), **zip_pin}, 'released_profile': record(BUNDLE / 'pins.json'),
            'api_run_metadata': record(ACTUAL / 'run.json'), 'api_artifact_metadata': record(ACTUAL / 'artifacts.json'),
            'validator': record(Path(__file__)), 'helper_provenance': record(HERE / 'helper_provenance.json'),
            'module': TARGET, 'source': row['source'], 'audit': row['audit'],
            'object': {'member': object_member, **object_pin}, 'endpoint_count': 1080, 'theorem_family_counts': counts,
            'endpoints': row['endpoints'], 'actual_printed_statements': headers, 'stages': stages,
            'complete_verified_context': expected, 'verified_import_count': len(expected['imports']),
            'native_processes_in_original_run': 3, 'native_processes_in_this_validation': 0,
            'network_requests': 0, 'reference_mutations': 0, 'original_candidate_or_artifact_modified': False,
            'accepted_dependency_recompilations': 0, 'accepted_dependency_replays': 0,
            'original_coredata_workflow_conclusion': 'failure', 'original_coredata_individual_report_status': 'passed',
            'P196_resolved': False, 'global_refutation_proved': False,
            'mathematical_scope': '360 exact original compact-core clause bindings, memberships and entailments; no complete saved trace refutation claimed.'}
    require(verify(actual_zip, zip_pin) == zip_pin and digest((BUNDLE / 'pins.json').read_bytes()) == PINS_SHA,
            'actual archive and frozen candidate remain unchanged')
    save_json(HERE / 'acceptance.json', acceptance)
    print(json.dumps({'acceptance': record(HERE / 'acceptance.json'), 'module': TARGET,
        'endpoints': 1080, 'original_native_stages': 3, 'new_native_processes': 0, 'network_requests': 0}, indent=2))

if __name__ == '__main__': main()
