#!/usr/bin/env python3
"""Prospective single-module width2 actual-inlet path-exclusion gate. Default: preparation, no native process.

Native entry: --run --slot-receipt EVENT. It performs only the new width2 certificate's
strict compilation, official same-object replay, and imported axiom audits.
Completed exact successes are reused; failed and unresolved attempts persist.
"""
import argparse
import contextlib
import difflib
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import signal
import stat
import subprocess
import sys
import time

ROOT = Path('/workspace/scratch/ee28969dc423')
OUT = Path('/workspace/scratch/ee28969dc423/evidence/depth2_repair_gate')
OVERLAY = OUT / 'overlay'
INPUT = OUT / 'input_manifest.json'
INPUT_SHA = '8833fb8acec4d3c8e6a69eba11c66fe685e094d5b796ae1131f7122adc9e13da'
ENDPOINTS = OUT / 'endpoints.json'
ENDPOINTS_SHA = 'd07c490b3a97b51d3e62fe35fc3870c17e2e8b51088205ac680415f309709f0f'
DELTA_REVIEW = OUT / 'delta_review.json'
MODULE = 'P196.NeutralNineCap.EightBulkWidthTwoActualInletPathExclusion'
SOURCE_SHA = 'a364df36d5624385ee542891e31d23abcf78b92676ac9005672fded40c7ca72d'
ASSEMBLY = OUT / 'source_manifest.json'
ASSEMBLY_SHA = '857f5250dcd9eb59043129670c4f5c08f834b40a377d59c876d00d6124e2a51f'
FAILED_CONTROLLER_SHA = 'f7a96e44674c73c7a8fae8476d88efc5cb909c238d5c06271b50a3d14be15363'
FAILED_ASSEMBLY_SHA = 'adb1e377d43c5734d877a76bd94743a75125cae16d6a8b2dfd8d6335b12e253d'
FAILED_SOURCE_SHA = '703ea3e02342a4e087a239ea399114dbd6af7e37f710334a549b8a980fd45d7f'
FAILED_INPUT_SHA = '7f73221a440ce6acc167128f42be237921adb4203dd35fb97182a25fcbd964fa'
REPAIR_PATCH_SHA = '5b804f90b74b76d86970c6ce56354ba874badbad3ed743b276a657a8e61ce117'
SOURCE_REVIEW_SHA = 'a919aa98d555917589e216dc0799e10fb8124c25a3c7aedc1beb141ed67c4dc8'
DEPENDENCIES = OUT / 'dependencies.json'
DEPENDENCIES_SHA = 'cc0928bd4bbfc56407ac24a100e2f878285c68d82b3e16f774543b57e7b05912'
SYSROOT = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain')
LEAN = SYSROOT / 'bin/lean'
CHECKER = SYSROOT.parent / 'checker/.lake/build/bin/lean4checker'
LEAN_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
SCHEMA = 'p196-width2-actual-inlet-native-gate-v1'
LIMITS = {'address_space_bytes': 3221225472, 'cpu_seconds': 1200, 'threads': 1, 'wall_seconds': 1200}
RUNTIME = {'lean': '/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean', 'lean_sha256': '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023', 'checker': '/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker', 'checker_sha256': '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9', 'sysroot': '/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain'}
ENVIRONMENT = {'LEAN_PATH':str(OVERLAY),'LEAN_SYSROOT':str(SYSROOT),'LEAN_NUM_THREADS':'1',
 'OMP_NUM_THREADS':'1','PATH':str(LEAN.parent)+':/usr/bin:/bin',
 'LD_LIBRARY_PATH':str(SYSROOT/'lib/lean')+':'+str(SYSROOT/'lib')}

class GateError(RuntimeError):
    pass


def need(condition, message):
    if not condition:
        raise GateError(message)


def sha(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b''):
            digest.update(block)
    return digest.hexdigest()


def canonical(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def json_sha(value):
    return hashlib.sha256(canonical(value)).hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def write_new(path, data):
    path = Path(path)
    need(path.resolve().is_relative_to(OUT.resolve()), 'Write outside owned gate directory')
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as handle:
        handle.write(data)
        handle.flush()
        os.fsync(handle.fileno())


def save(path, value):
    write_new(path, canonical(value))


def save_latest(path, value):
    temporary = Path(str(path) + '.tmp-' + str(os.getpid()))
    write_new(temporary, canonical(value))
    os.replace(temporary, path)


def relative(module, extension):
    need(bool(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*', module)),
         'Invalid module name: ' + module)
    return Path(*module.split('.')).with_suffix(extension)


def regular(path):
    path = Path(path)
    need(stat.S_ISREG(path.lstat().st_mode), 'Expected a regular file, not a symlink: ' + str(path))


def check_file(path, expected):
    regular(path)
    need(sha(path) == expected, 'Exact file hash mismatch: ' + str(path))


def imports(path):
    return re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$', Path(path).read_text(), re.M)


def audit_text(module, symbols):
    return ('import ' + module + '\nset_option Elab.async false\n' +
            ''.join('#print axioms ' + symbol + '\n' for symbol in symbols))


def axiom_inventory(text, symbols):
    pairs = []
    expression = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    for match in re.finditer(expression, text):
        pairs.append((match[1], [s.strip() for s in (match[2] or '').split(',') if s.strip()]))
    need(len(pairs) == len(symbols), 'Missing, extra, or duplicate axiom output')
    need({name for name, _ in pairs} == set(symbols), 'Axiom endpoint inventory differs from request')
    need(len(dict(pairs)) == len(pairs), 'Duplicate axiom endpoint')
    need(all(set(values) <= ALLOWED for _, values in pairs), 'Unapproved axiom dependency')
    return dict(pairs)


def check_runtime():
    check_file(LEAN, LEAN_SHA)
    check_file(CHECKER, CHECKER_SHA)
    need(os.access(LEAN, os.X_OK) and os.access(CHECKER, os.X_OK), 'Runtime is not executable')


def verify_failed_assembly(assembly):
    check_file(assembly['source'], FAILED_SOURCE_SHA)
    source = Path(assembly['source']).read_text()
    for item in assembly['bound_files']:
        check_file(item['path'], item['sha256'])
    for item in assembly['preserved_history']:
        check_file(item['original'], item['sha256'])
        check_file(item['snapshot'], item['sha256'])
    namespace = 'NeutralNineCap.EightBulkWidthTwoActualInletPathExclusion'
    need(assembly['namespace'] == namespace, 'Source namespace differs')
    need(re.findall(r'^namespace (\S+)\s*$', source, re.M) == [namespace] and
         re.findall(r'^end (\S+)\s*$', source, re.M) == [namespace], 'Namespace boundaries differ')
    endpoints = [namespace + '.' + name for name in re.findall(r'^theorem\s+(\w+)', source, re.M)]
    printed = [namespace + '.' + name for name in re.findall(r'^#print axioms (\w+)\s*$', source, re.M)]
    need(endpoints == assembly['endpoints'] and len(endpoints) == len(set(endpoints)) == 31,
         'Expected exact31 theorem declarations')
    need(printed == assembly['compile_endpoints'] and len(printed) == 8 and set(printed) <= set(endpoints),
         'Strict-build printed inventory differs')
    need(not re.search(r'\b(?:sorry|admit|native_decide)\b', source) and
         not re.search(r'^\s*(?:axiom|constant)\s', source, re.M), 'Unjustified declaration or proof hole')
    literal = source.split('def domainRows : List (List Nat) := ', 1)[1].split('\n]\n\n', 1)[0] + '\n]'
    rows = read(assembly['saved_domains'])
    need(json.loads(literal) == [row['ids'] for row in rows], 'Literal domains differ from preserved source data')
    need([len(row['ids']) for row in rows] ==
         [361,108,103,54,53,31,29,19,114,73,55,48,35,33,26,25,133,75,44,40,18,17,6,0],
         'Saved phase-domain counts differ')
    review = read(assembly['source_review'])
    need(review['status'] == 'SOURCE_API_REVIEW_PASS_NATIVE_PENDING' and
         review['source_sha256'] == FAILED_SOURCE_SHA and review['theorem_count'] == 31,
         'Original independent source review differs')
    api = read(assembly['source_api_binding'])
    need(api['status'] == 'EXACT_SOURCE_API_BINDING_PASS_NOT_A_LEAN_COMPILATION' and
         api['source']['sha256'] == FAILED_SOURCE_SHA and api['transitive_source_object_pairs_verified'] == 103,
         'Accepted API binding differs')
    return {'status': 'EXACT_SOURCE_AND_SAVED_TABLE_BINDINGS_VERIFIED', 'source_sha256': FAILED_SOURCE_SHA,
            'assembly_sha256': FAILED_ASSEMBLY_SHA, 'endpoint_count': 31, 'compile_print_count': 8,
            'source_proof_credit': 0, 'native_processes_launched': 0}


def verify_assembly(assembly):
    """Bind actual failed703e provenance to the single reviewed lemma-name repair."""
    need(assembly['schema'] == 'p196-depth2-one-lemma-repair-source-assembly-v1', 'Repair schema differs')
    need(assembly['module'] == MODULE and assembly['source_sha256'] == SOURCE_SHA, 'Repair target differs')
    for key, expected in [('failed_controller', FAILED_CONTROLLER_SHA),
                          ('failed_assembly', FAILED_ASSEMBLY_SHA),
                          ('failed_source', FAILED_SOURCE_SHA),
                          ('failed_input_manifest', FAILED_INPUT_SHA)]:
        ref = assembly[key]
        need(ref['sha256'] == expected, 'Failed provenance binding differs: ' + key)
        check_file(ref['path'], expected)
        check_file(ref['snapshot'], expected)
    failed_assembly = read(assembly['failed_assembly']['path'])
    need(failed_assembly['source'] == assembly['failed_source']['path'], 'Failed original source path differs')
    failed_verification = verify_failed_assembly(failed_assembly)
    for item in assembly['bound_files']:
        check_file(item['path'], item['sha256'])
    for item in assembly['preserved_history']:
        check_file(item['original'], item['sha256'])
        check_file(item['snapshot'], item['sha256'])
    original = Path(assembly['failed_source']['path']).read_bytes()
    check_file(assembly['source'], SOURCE_SHA)
    repaired = Path(assembly['source']).read_bytes()
    old_line = b'              apply List.length_eq_zero.mp\n'
    new_line = b'              apply List.length_eq_zero_iff.mp\n'
    need(original.count(old_line) == 1 and repaired == original.replace(old_line, new_line, 1),
         'Repair changes more than the one actual deprecated lemma name')
    need(len(repaired) == assembly['source_bytes'], 'Repaired source size differs')
    patch_ref = assembly['repair_patch']
    need(patch_ref['sha256'] == REPAIR_PATCH_SHA, 'Patch pin differs')
    check_file(patch_ref['path'], REPAIR_PATCH_SHA)
    patch = Path(patch_ref['path']).read_bytes()
    exact_patch = ''.join(difflib.unified_diff(original.decode().splitlines(keepends=True),
        repaired.decode().splitlines(keepends=True),
        fromfile='failed703e/EightBulkWidthTwoActualInletPathExclusion.lean.txt',
        tofile='repair001/EightBulkWidthTwoActualInletPathExclusion.lean.txt')).encode()
    need(patch == exact_patch and len(re.findall(rb'^@@ ', patch, re.M)) == assembly['patch_hunks'] == 1,
         'Exact single-hunk patch differs')
    headers = lambda data: re.findall(rb'^theorem\b.*?:=\s*by\b', data, re.M | re.S)
    need(headers(original) == headers(repaired) and len(headers(repaired)) == 31,
         'The31 theorem statement headers changed')
    need(assembly['namespace'] == failed_assembly['namespace'] and
         assembly['endpoints'] == failed_assembly['endpoints'] and
         assembly['compile_endpoints'] == failed_assembly['compile_endpoints'],
         'Namespace or endpoint inventories differ')
    need(imports(assembly['source']) == imports(assembly['failed_source']['path']), 'Imports changed')
    repair = read(assembly['source_repair_record']['path'])
    need(repair['failed_source_sha256'] == FAILED_SOURCE_SHA and
         repair['repaired_source_sha256'] == SOURCE_SHA and repair['diff_sha256'] == REPAIR_PATCH_SHA and
         repair['literal_domains_byte_identical'] is True and
         repair['all31_theorem_statements_byte_identical'] is True, 'Source repair record differs')
    review_ref = assembly['source_review']
    need(review_ref['sha256'] == SOURCE_REVIEW_SHA, 'Independent repair review pin differs')
    check_file(review_ref['path'], SOURCE_REVIEW_SHA)
    review = read(review_ref['path'])
    need(review['reviewer'] and review['status'] == assembly['source_review_status'] and
         review['failed_source_sha256'] == FAILED_SOURCE_SHA and
         review['repaired_source_sha256'] == SOURCE_SHA and review['unchanged_theorem_headers'] == 31 and
         review['unchanged_printed_summary_inventory'] == 8 and review['all24_literal_domains_unchanged'] is True and
         review['native_processes_launched'] == 0 and review['new_mathematical_credit'] == 0,
         'Independent source repair review differs')
    failed = assembly['actual_failed_compile']
    need(failed['run'] == 51663436079, 'Actual failed run differs')
    receipt = read(failed['receipt']['path'])
    need(receipt['status'] == 'FAILED_OR_INCOMPLETE' and receipt['returncode'] == 1 and
         receipt['stage'] == 'compile' and receipt['module'] == MODULE and
         receipt['controller_sha256'] == FAILED_CONTROLLER_SHA and receipt['native_processes_started'] == 1 and
         receipt['source_before_sha256'] == receipt['source_after_sha256'] == FAILED_SOURCE_SHA and
         receipt['log_sha256'] == sha(failed['log']['path']) == failed['log']['sha256'],
         'Actual failed compile evidence differs')
    need(assembly['repaired_source_byte_identical_to_failed_source'] is False,
         'The repaired source must not claim unchanged failed-source bytes')
    return {'status': 'EXACT_FAILED_SOURCE_AND_ONE_LEMMA_REPAIR_VERIFIED',
            'source_sha256': SOURCE_SHA, 'assembly_sha256': ASSEMBLY_SHA,
            'failed_source_provenance': failed_verification, 'original_failed_run': 51663436079,
            'endpoint_count': 31, 'compile_print_count': 8, 'exact_repair_hunks': 1,
            'statement_headers_unchanged': 31, 'literal_domains_byte_identical': True,
            'source_review_sha256': SOURCE_REVIEW_SHA, 'source_proof_credit': 0, 'native_processes_launched': 0}


def review_identities():
    return {'module': MODULE, 'controller_sha256': sha(__file__), 'source_sha256': SOURCE_SHA,
            'input_manifest_sha256': INPUT_SHA, 'assembly_sha256': ASSEMBLY_SHA,
            'endpoint_manifest_sha256': ENDPOINTS_SHA, 'limits': LIMITS}


def delta_review_status():
    """Read the separate reviewer's receipt; preparation never creates it."""
    if not DELTA_REVIEW.is_file():
        return {'status': 'PENDING', 'path': str(DELTA_REVIEW),
                'errors': ['Pending independent depth2 controller review']}
    try:
        review = read(DELTA_REVIEW)
        need(review.get('status') == 'PASS' and review.get('reviewer'), 'Independent review is not a named PASS')
        need(review.get('native_processes_launched') == 0, 'Independent delta review must be source-only')
        for key, expected in review_identities().items():
            need(review.get(key) == expected, 'Independent review identity differs: ' + key)
        return {'status': 'PASS', 'path': str(DELTA_REVIEW), 'sha256': sha(DELTA_REVIEW),
                'reviewer': review['reviewer'], 'errors': []}
    except (GateError, OSError, KeyError, ValueError) as error:
        return {'status': 'INVALID', 'path': str(DELTA_REVIEW), 'errors': [str(error)]}


def configuration():
    for path, digest in [(INPUT, INPUT_SHA), (ASSEMBLY, ASSEMBLY_SHA),
                         (ENDPOINTS, ENDPOINTS_SHA), (DEPENDENCIES, DEPENDENCIES_SHA)]:
        check_file(path, digest)
    manifest, assembly, dependency = read(INPUT), read(ASSEMBLY), read(DEPENDENCIES)
    endpoint_manifest = read(ENDPOINTS)
    need(manifest['overlay'] == str(OVERLAY), 'Unexpected sole overlay')
    need(manifest['runtime'] == RUNTIME and manifest['limits'] == LIMITS, 'Runtime or limits differ')
    for key, path, digest in [('assembly_manifest', ASSEMBLY, ASSEMBLY_SHA),
                              ('endpoint_manifest', ENDPOINTS, ENDPOINTS_SHA),
                              ('dependency_manifest', DEPENDENCIES, DEPENDENCIES_SHA)]:
        need(manifest[key] == {'path': str(path), 'sha256': digest}, 'Manifest reference differs: ' + key)
    target = manifest['target']
    need(target['module'] == MODULE and target['source_sha256'] == SOURCE_SHA, 'Target binding differs')
    need(target['source'] == assembly['source'], 'Frozen source path differs')
    need(target['compile_source'] == str(OVERLAY / relative(MODULE, '.lean')) and
         target['object'] == str(OVERLAY / relative(MODULE, '.olean')), 'Compiler source/output path differs')
    need(target['endpoints'] == assembly['endpoints'] and
         target['compile_endpoints'] == assembly['compile_endpoints'], 'Endpoint inventories differ')
    need(endpoint_manifest == {'module': MODULE, 'source_sha256': SOURCE_SHA, 'assembly_sha256': ASSEMBLY_SHA,
         'endpoints': target['endpoints'], 'compile_endpoints': target['compile_endpoints']},
         'Endpoint manifest binding differs')
    need(manifest.get('prospective_only') is True and manifest.get('slot_assigned') is False and
         manifest.get('slot_claimed') is False and manifest.get('native_processes_launched') == 0,
         'Prospective manifest must not claim native execution or allocation')
    need(manifest['preserved_history'] == assembly['preserved_history'], 'Controller history differs')
    need(manifest['accepted_old_import_count'] == len(manifest['imports']) == 103,
         'Expected exactly103 accepted source/object pairs')
    accepted = {entry['module']: entry for entry in dependency['accepted_imports']}
    need(len(accepted) == 103, 'Accepted dependency count differs')
    seen = set()
    for entry in manifest['imports']:
        name = entry['module']
        need(name not in seen and name != MODULE and name in accepted, 'Duplicate or unaccepted import: ' + name)
        seen.add(name)
        need(entry['source'] == str(OVERLAY / relative(name, '.lean')) and
             entry['object'] == str(OVERLAY / relative(name, '.olean')), 'Import is outside sole overlay')
        for key in ['source_sha256', 'object_sha256', 'imports']:
            need(entry[key] == accepted[name][key], 'Accepted input differs: ' + name)
    need(seen == set(accepted), 'Dependency closure differs')
    reachable, pending = set(), imports(target['source'])
    while pending:
        name = pending.pop()
        if not name.startswith('P196.') or name in reachable:
            continue
        need(name in accepted, 'Missing imported P196 module: ' + name)
        reachable.add(name)
        pending.extend(accepted[name]['imports'])
    need(reachable == seen, 'Unused or missing accepted imports')
    check_runtime()
    manifest['assembly_verification'] = verify_assembly(assembly)
    manifest['input_manifest_sha256'] = sha(INPUT)
    manifest['independent_delta_review'] = delta_review_status()
    return manifest


def input_snapshot(config):
    files, import_map, expected_overlay = {}, [], set()
    need(OVERLAY.is_dir() and OVERLAY.resolve() == OVERLAY, 'Sole overlay must be a real directory')
    def add(path, expected):
        check_file(path, expected)
        files[str(path)] = expected
    for path, digest in [(INPUT, config['input_manifest_sha256']), (ASSEMBLY, ASSEMBLY_SHA),
                         (ENDPOINTS, ENDPOINTS_SHA), (DEPENDENCIES, DEPENDENCIES_SHA),
                         (Path(__file__), sha(__file__)), (LEAN, LEAN_SHA), (CHECKER, CHECKER_SHA)]:
        add(path, digest)
    assembly, dependency = read(ASSEMBLY), read(DEPENDENCIES)
    for item in assembly['bound_files'] + dependency['acceptance_files']:
        add(item['path'], item['sha256'])
    target = config['target']
    for key in ['source', 'compile_source']:
        add(target[key], SOURCE_SHA)
    for item in config['preserved_history']:
        add(item['original'], item['sha256'])
        add(item['snapshot'], item['sha256'])
    review = config['independent_delta_review']
    if review['status'] == 'PASS':
        add(review['path'], review['sha256'])
    expected_overlay.add(target['compile_source'])
    for entry in config['imports']:
        for kind in ['source', 'object']:
            add(entry[kind], entry[kind + '_sha256'])
            expected_overlay.add(entry[kind])
        need(imports(entry['source']) == entry['imports'], 'Imported source header differs: ' + entry['module'])
        import_map.append({key: entry[key] for key in ['module', 'source', 'object', 'source_sha256', 'object_sha256', 'imports']})
    actual_overlay = set()
    for path in OVERLAY.rglob('*'):
        need(not path.is_symlink(), 'Symlink in sole overlay: ' + str(path))
        if path.is_file():
            regular(path)
            if str(path) != target['object']:
                actual_overlay.add(str(path))
    need(actual_overlay == expected_overlay, 'Unexpected or missing overlay file')
    descendant = OVERLAY.joinpath(*MODULE.split('.'))
    need(not descendant.exists() or not any(descendant.rglob('*.olean')), 'Checker would match descendant modules')
    for base in [SYSROOT / 'lib', SYSROOT / 'lib/lean']:
        for path in sorted(base.glob('*.so*')):
            if path.is_file():
                files[str(path)] = sha(path)
    return {'files': dict(sorted(files.items())), 'imports': sorted(import_map, key=lambda x: x['module']),
            'input_pair_count': 103, 'environment': ENVIRONMENT}








def dependency_gate():
    try:
        check_file(DEPENDENCIES, DEPENDENCIES_SHA)
        dependency = read(DEPENDENCIES)
        for item in dependency['acceptance_files']:
            check_file(item['path'], item['sha256'])
        intake = read(dependency['intake_manifest']['path'])
        modules = read(dependency['module_manifest']['path'])
        need(intake['status'] == 'EXACT_103_EXISTING_ACCEPTED_PAIRS_RESTORED' and
             len(intake['pairs']) == len(modules) == 103, 'Accepted intake inventory differs')
        accepted = {entry['module']: entry for entry in dependency['accepted_imports']}
        need(set(accepted) == set(modules), 'Accepted module set differs')
        for name, entry in accepted.items():
            need(entry == {'module': name, **modules[name]}, 'Exact original module binding differs: ' + name)
            need(entry['source_sha256'] == intake['pairs'][name]['sources']['sha256'] and
                 entry['object_sha256'] == intake['pairs'][name]['lib']['sha256'], 'Intake pair differs: ' + name)
        for name, expected in dependency['additional_original_receipts'].items():
            directory = OUT / 'acceptance/receipts' / name.replace('.', '_')
            receipt_path = directory / 'target.json'
            check_file(receipt_path, expected['sha256'])
            receipt = read(receipt_path)
            need(receipt['status'] == 'passed' and receipt['stage'] == 'complete' and receipt['module'] == name,
                 'Original accepted target is not a completed pass')
            need(receipt['source_sha256'] == accepted[name]['source_sha256'] and
                 receipt['object_sha256'] == accepted[name]['object_sha256'], 'Original accepted pair differs')
            for key in ['source_unchanged', 'object_unchanged', 'object_unchanged_after_replay',
                        'strict_object_and_replayed_object_identical']:
                need(receipt[key] is True, 'Original object/source invariance is missing')
            for stage in ['build', 'replay', 'endpoint_audit']:
                result = receipt[stage]
                need(result['status'] == 'passed' and result['exit_code'] == 0 and result['wall_timeout'] is False,
                     'Original accepted stage is not passed')
                check_file(directory / (stage + '.log'), result['log_sha256'])
                need(result['log_sha256'] == expected['stages'][stage]['sha256'], 'Original accepted log differs')
            need(receipt['axioms'] == expected['axioms'] and
                 all(set(values) <= ALLOWED for values in receipt['axioms'].values()), 'Original axiom inventory differs')
        return {'status': 'PASS', 'accepted_pairs': 103, 'additional_original_passed_receipts': 4,
                'new_mathematical_credit': 0, 'errors': []}
    except (GateError, OSError, KeyError, ValueError) as error:
        return {'status': 'INVALID', 'errors': [str(error)]}

def stage_specs(config):
    symbols = config['target']['endpoints']
    return [('compile', config['target']['compile_endpoints']), ('replay', [])] + [
        ('audit-group' + str(i // 3).zfill(2), symbols[i:i + 3]) for i in range(0, len(symbols), 3)]


def stage_kind(stage):
    return 'audit' if stage.startswith('audit-group') else stage


def expected_command(config, stage, directory):
    kind = stage_kind(stage)
    if kind == 'compile':
        return [str(LEAN), '-j1', '-DwarningAsError=true', '--root=' + str(OVERLAY),
                '-o', str(directory / 'candidate.olean'), config['target']['compile_source']]
    if kind == 'replay':
        return [str(CHECKER), MODULE]
    return [str(LEAN), '-j1', '-DwarningAsError=true', str(directory / 'audit.lean')]


def stage_remaining(deadline):
    seconds = deadline - time.monotonic()
    need(seconds > 0, 'Per-stage 1200-second monotonic deadline exhausted')
    return seconds


def verify_stage_timing(record):
    """A real remaining-time wait and timely collection are acceptance inputs."""
    names = ['stage_started_monotonic', 'stage_deadline_monotonic', 'child_started_monotonic',
             'wait_started_monotonic', 'child_collected_monotonic', 'completed_monotonic',
             'remaining_wall_seconds_at_launch', 'actual_wait_timeout_seconds']
    need(all(type(record.get(name)) in [int, float] and math.isfinite(record[name]) for name in names),
         'Missing or non-finite stage timing evidence')
    start, deadline = record['stage_started_monotonic'], record['stage_deadline_monotonic']
    need(record.get('stage_budget_seconds') == LIMITS['wall_seconds'] and
         math.isclose(deadline, start + LIMITS['wall_seconds'], rel_tol=0, abs_tol=1e-6),
         'Stage deadline differs from the fixed real-wall budget')
    need(start <= record['child_started_monotonic'] <= record['wait_started_monotonic'] <=
         record['child_collected_monotonic'] <= record['completed_monotonic'] <= deadline,
         'Stage setup, child collection, or postchecks exceeded the stage deadline')
    need(0 < record['remaining_wall_seconds_at_launch'] <= LIMITS['wall_seconds'] and
         math.isclose(record['actual_wait_timeout_seconds'],
                      max(0.0, deadline - record['wait_started_monotonic']), rel_tol=0, abs_tol=1e-6),
         'Child wait was not computed from the actual remaining stage time')
    need(record.get('deadline_overrun') is False and record.get('collection_deadline_overrun') is False and
         record.get('postcheck_deadline_overrun') is False, 'Stage deadline overrun cannot be accepted')


def verify_completion(config, path, record):
    """A native PASS remains provisional until finalization has a timely seal."""
    completion_path = path.parent / 'completion.json'
    need(completion_path.is_file(), 'Stage has no observed acceptance completion: ' + str(path))
    regular(completion_path)
    completed = read(completion_path)
    need(completed.get('status') == 'PASS' and completed.get('schema') == SCHEMA,
         'Stage finalization failed or remains incomplete')
    for key in ['stage', 'module', 'symbols', 'limits', 'controller_sha256',
                'stage_started_monotonic', 'stage_deadline_monotonic']:
        need(completed.get(key) == record.get(key), 'Completion binding differs: ' + key)
    need(completed.get('stage_receipt') == {'path': str(path), 'sha256': sha(path)},
         'Completion seal does not bind this exact provisional receipt')
    need(completed.get('canonical_object') == config['target']['object'] and
         completed.get('object_sha256') == record['object_sha256'],
         'Completion object binding differs')
    names = ['validation_finished_monotonic', 'completed_monotonic']
    need(all(type(completed.get(name)) in [int, float] and math.isfinite(completed[name]) for name in names),
         'Missing or non-finite completion timing')
    validation, finish = completed['validation_finished_monotonic'], completed['completed_monotonic']
    need(record['completed_monotonic'] <= validation <= finish <= record['stage_deadline_monotonic'],
         'Acceptance validation or finalization exceeded the stage deadline')
    promotion = completed.get('promotion_finished_monotonic')
    if stage_kind(record['stage']) == 'compile':
        need(type(promotion) in [int, float] and math.isfinite(promotion) and validation <= promotion <= finish,
             'Compilation lacks timely completed promotion evidence')
    else:
        need(promotion is None, 'Unexpected promotion on a non-compile stage')
    need(completed.get('execution_error') is None, 'Completion records an execution error')
    # The enclosing invocation observes completion after this seal has been
    # written and fsynced. Its supervisor receipt is outside the stage budget.
    # A crash or deadline failure before that observation grants no reuse.
    observations = []
    current = config.get('_stage_completions', {}).get(str(path))
    if current is not None:
        observations.append(current)
    invocation_evidence = list((OUT / 'invocations').glob('attempt*/final.json'))
    invocation_evidence += list((OUT / 'invocations').glob('attempt*/observed-stage-*.json'))
    for invocation_path in sorted(invocation_evidence):
        invocation = read(invocation_path)
        if (invocation.get('schema') == SCHEMA and invocation.get('module') == MODULE and
                invocation.get('controller_sha256') == sha(__file__) and
                invocation.get('status') in ['FULL_GATE_PASS', 'BLOCKED_OR_FAILED', 'STAGE_COMPLETIONS_OBSERVED'] and
                type(invocation.get('completed_unix', invocation.get('observed_unix'))) in [int, float]):
            observations.extend(invocation.get('stage_completions', []))
    receipt_ref = {'path': str(path), 'sha256': sha(path)}
    completion_ref = {'path': str(completion_path), 'sha256': sha(completion_path)}
    matched = False
    for observation in observations:
        observed = observation.get('observed_monotonic')
        if (observation.get('stage_receipt') == receipt_ref and
                observation.get('completion_receipt') == completion_ref and
                observation.get('stage_deadline_monotonic') == record['stage_deadline_monotonic'] and
                type(observed) in [int, float] and math.isfinite(observed) and
                finish <= observed <= record['stage_deadline_monotonic']):
            matched = True
    need(matched, 'No timely post-seal-write completion observation; provisional PASS is not reusable')
    return completed


def verify_success(config, path, stage, symbols, current_inputs, *, require_completion=True):
    record = read(path)
    need(record.get('schema') == SCHEMA and record.get('status') == 'PASS', 'Not an accepted gate receipt')
    need(record.get('stage') == stage and record.get('module') == MODULE and record.get('symbols') == symbols,
         'Stage or requested endpoints differ')
    need(type(record.get('returncode')) is int and record['returncode'] == 0 and
         record.get('timed_out') is False and record.get('execution_error') is None,
         'No verified completed exit-zero native result')
    verify_stage_timing(record)
    need(record.get('controller_sha256') == sha(__file__) and
         record.get('input_manifest_sha256') == INPUT_SHA and record.get('endpoint_manifest_sha256') == ENDPOINTS_SHA,
         'Depth2 controller/input/endpoint identity differs')
    need(record.get('source_before_sha256') == record.get('source_after_sha256') == SOURCE_SHA,
         'Native source binding differs')
    need(record.get('snapshot_before_sha256') == record.get('snapshot_after_sha256') == SOURCE_SHA,
         'Compiler snapshot binding differs')
    need(record.get('toolchain') == RUNTIME and record.get('environment') == ENVIRONMENT and record.get('limits') == LIMITS,
         'Native environment/runtime/limits differ')
    need(record.get('slot_receipt') and record.get('native_processes_started') == 1 and record.get('child_pid', 0) > 0,
         'Missing slot or actual child PID provenance')
    need(len(record.get('one_cpu_affinity', [])) == 1, 'Missing single-CPU affinity')
    need(record.get('command') == expected_command(config, stage, path.parent), 'Native command differs')
    for key in ['inputs_before', 'inputs_after', 'started_receipt', 'child_receipt']:
        ref = record[key]
        check_file(ref['path'], ref['sha256'])
    before, after = read(record['inputs_before']['path']), read(record['inputs_after']['path'])
    need(before == after == current_inputs, 'Completed stage input103 context is no longer exact')
    started = read(record['started_receipt']['path'])
    for key in ['stage', 'module', 'symbols', 'command', 'toolchain', 'environment', 'limits', 'slot_receipt',
                'source_before_sha256', 'snapshot_before_sha256', 'inputs_before', 'one_cpu_affinity',
                'stage_started_monotonic', 'stage_deadline_monotonic', 'stage_budget_seconds',
                'controller_sha256', 'input_manifest_sha256', 'endpoint_manifest_sha256']:
        need(started.get(key) == record.get(key), 'Started/final evidence differs: ' + key)
    child = read(record['child_receipt']['path'])
    need(child['pid'] == record['child_pid'] and child['started_receipt_sha256'] == record['started_receipt']['sha256'],
         'Actual child PID evidence differs')
    need(child['started_monotonic'] == record['child_started_monotonic'] and
         child['stage_deadline_monotonic'] == record['stage_deadline_monotonic'],
         'Child timing provenance differs')
    check_file(record['log'], record['log_sha256'])
    kind = stage_kind(stage)
    if kind == 'compile':
        need(record['emitted_object'] == str(path.parent / 'candidate.olean'), 'Compile candidate path differs')
        check_file(record['emitted_object'], record['object_sha256'])
    else:
        need(record.get('object_before_sha256') == record.get('object_after_sha256') == record.get('object_sha256'),
             'Same-object replay/audit hash binding differs')
    if kind in ['compile', 'audit']:
        need(axiom_inventory(Path(record['log']).read_text(), symbols) == record.get('axioms'),
             'Endpoint inventory disagrees with completed native log')
    if kind == 'audit':
        need(1 <= len(symbols) <= 3, 'Audit group is too large')
        check_file(record['audit_source'], record['audit_source_sha256'])
        need(Path(record['audit_source']).read_text() == audit_text(MODULE, symbols), 'Imported audit source differs')
    if require_completion:
        verify_completion(config, path, record)
    return record


def accepted_stage(config, stage, symbols, inputs):
    accepted = []
    for path in sorted((OUT / 'attempts' / stage).glob('attempt*/final.json')):
        record = read(path)
        if record.get('status') == 'PASS':
            # Damaged accepted evidence blocks; it never licenses repeating a success.
            accepted.append((path, verify_success(config, path, stage, symbols, inputs)))
    if not accepted:
        return None
    need(len({record['object_sha256'] for _, record in accepted}) == 1, 'Conflicting accepted output hashes')
    return accepted[0]


def state_check(config, inputs):
    for started in sorted((OUT / 'attempts').glob('*/attempt*/started.json')):
        final_path = started.parent / 'final.json'
        need(final_path.is_file(), 'Unresolved native attempt: ' + str(started))
        final = read(final_path)
        if final.get('native_processes_started') == 1:
            need(type(final.get('returncode')) is int, 'Native child has no observed exit: ' + str(final_path))
    for candidate in sorted((OUT / 'attempts').rglob('*.olean')):
        final_path = candidate.parent / 'final.json'
        need(final_path.is_file(), 'Output exists without completed exit evidence: ' + str(candidate))
        final = read(final_path)
        need(final.get('emitted_object') == str(candidate) and final.get('native_processes_started') == 1 and
             type(final.get('returncode')) is int, 'Output lacks matching native exit evidence: ' + str(candidate))
    accepted = {}
    for stage, symbols in stage_specs(config):
        value = accepted_stage(config, stage, symbols, inputs)
        if value:
            accepted[stage] = value
    obj = Path(config['target']['object'])
    if obj.exists():
        need('compile' in accepted, 'Canonical output exists without accepted compiler exit evidence')
        check_file(obj, accepted['compile'][1]['object_sha256'])
        need(obj.stat().st_ino != Path(accepted['compile'][1]['emitted_object']).stat().st_ino,
             'Canonical output must be a regular-file copy, not a hard link to the candidate')
    for stage, (_, record) in accepted.items():
        if stage != 'compile':
            need('compile' in accepted and record['object_sha256'] == accepted['compile'][1]['object_sha256'],
                 'Replay/audit lacks the exact accepted compiler object')
    return accepted


def prepare():
    for name in ['plans', 'attempts', 'invocations', 'slots']:
        (OUT / name).mkdir(parents=True, exist_ok=True)
    plan = {'schema': SCHEMA, 'status': 'PREPARED_NO_NATIVE_PROCESS', 'module': MODULE,
            'native_processes_launched': 0, 'controller_sha256': sha(__file__),
            'toolchain': RUNTIME, 'environment': ENVIRONMENT, 'limits': LIMITS,
            'allowed_axioms': sorted(ALLOWED), 'blockers': [], 'reuse': {},
            'dependency_gate': dependency_gate(), 'run_contract': '--run --slot-receipt EVENT; depth2 target only',
            'prospective_only': True, 'slot_assigned': False, 'slot_claimed': False,
            'identities': review_identities(), 'independent_delta_review': delta_review_status(),
            'old_rebuilds': 0, 'old_replays': 0, 'new_proof_credit': 0,
            'completion_policy': 'Native PASS requires a completion seal and a timely post-seal-write observation preserved by the enclosing invocation',
            'deadline_policy': 'Each stage starts its own1200-second monotonic deadline before setup and identity checks; child wait uses only actual remaining time'}
    config, inputs = None, None
    try:
        config = configuration()
        inputs = input_snapshot(config)
        accepted = state_check(config, inputs)
        plan.update(target=config['target'], input_manifest={'path': str(INPUT), 'sha256': INPUT_SHA},
                    endpoint_manifest={'path': str(ENDPOINTS), 'sha256': ENDPOINTS_SHA},
                    endpoint_inventory_sha256=json_sha(config['target']['endpoints']),
                    input_pair_count=103, accepted_old_import_count=103,
                    input_snapshot_sha256=json_sha(inputs), assembly_verification=config['assembly_verification'],
                    preserved_history=config['preserved_history'], independent_delta_review=config['independent_delta_review'],
                    compile_printed_endpoints=config['target']['compile_endpoints'],
                    audit_groups=[symbols for stage, symbols in stage_specs(config) if stage.startswith('audit')],
                    reuse={stage: {'receipt': str(path), 'sha256': sha(path)} for stage, (path, _) in accepted.items()})
    except (GateError, OSError, KeyError, ValueError) as error:
        plan['blockers'].append(str(error))
    plan['blockers'].extend(plan['dependency_gate']['errors'])
    plan['blockers'].extend(plan['independent_delta_review']['errors'])
    plan['readiness'] = 'READY_FOR_EXPLICIT_SLOT_RUN' if not plan['blockers'] else 'BLOCKED'
    saved = OUT / 'plans' / ('prepared-' + json_sha(plan) + '.json')
    if not saved.exists():
        save(saved, plan)
    save_latest(OUT / 'prepared.json', plan)
    return plan, config, inputs


def numbered(base):
    base.mkdir(parents=True, exist_ok=True)
    number = 1
    while True:
        path = base / ('attempt' + str(number).zfill(3))
        try:
            path.mkdir()
            return path
        except FileExistsError:
            number += 1


def promote(config, receipt, record):
    candidate, target = Path(record['emitted_object']), Path(config['target']['object'])
    check_file(candidate, record['object_sha256'])
    if target.exists():
        check_file(target, record['object_sha256'])
    else:
        # Exclusive regular-file copy. A crash preserves partial bytes as UNKNOWN.
        with candidate.open('rb') as source, target.open('xb') as destination:
            for block in iter(lambda: source.read(1024 * 1024), b''):
                destination.write(block)
            destination.flush()
            os.fsync(destination.fileno())
        check_file(target, record['object_sha256'])
    need(candidate.stat().st_ino != target.stat().st_ino, 'Promotion must preserve independent regular-file bytes')
    promotion = {'status': 'EXACT_EXIT_ZERO_BYTES_COPIED', 'compile_receipt': str(receipt),
                 'compile_receipt_sha256': sha(receipt), 'candidate': str(candidate),
                 'canonical_object': str(target), 'object_sha256': record['object_sha256']}
    path = receipt.parent / 'promotion.json'
    if path.exists():
        need(read(path) == promotion, 'Promotion receipt differs')
    else:
        save(path, promotion)


def child_limits(cpu):
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS['address_space_bytes'], LIMITS['address_space_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS['cpu_seconds'], LIMITS['cpu_seconds']))
    os.sched_setaffinity(0, {cpu})


def kill_child(proc):
    if proc.poll() is None:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    return proc.wait()


def run_stage(config, stage, symbols, slot):
    stage_start = time.monotonic()
    deadline = stage_start + LIMITS['wall_seconds']
    stage_started_unix = time.time()
    before = input_snapshot(config)
    accepted = accepted_stage(config, stage, symbols, before)
    if accepted:
        path, record = accepted
        stage_remaining(deadline)
        if stage == 'compile':
            promote(config, path, record)
        stage_remaining(deadline)
        print(json.dumps({'stage': stage, 'status': 'REUSED_EXACT_SUCCESS', 'receipt': str(path)}), flush=True)
        return str(path)
    state_check(config, before)
    check_runtime()
    target, kind = config['target'], stage_kind(stage)
    obj = Path(target['object'])
    if kind == 'compile':
        need(not obj.exists(), 'Refusing to replace an existing target object')
    else:
        need(obj.is_file(), 'No accepted compiler object to replay or import')
    stage_remaining(deadline)
    directory = numbered(OUT / 'attempts' / stage)
    before_path, after_path = directory / 'inputs.before.json', directory / 'inputs.after.json'
    save(before_path, before)
    command = expected_command(config, stage, directory)
    audit = directory / 'audit.lean' if kind == 'audit' else None
    if audit:
        write_new(audit, audit_text(MODULE, symbols).encode())
    affinity = sorted(os.sched_getaffinity(0))
    need(affinity, 'No CPU available for serialized native execution')
    cpu = affinity[0]
    record = {'schema': SCHEMA, 'status': 'STARTED_NOT_ACCEPTED', 'stage': stage, 'module': MODULE,
              'acceptance': 'PROVISIONAL_UNTIL_TIMELY_POST_SEAL_OBSERVATION',
              'symbols': symbols, 'command': command, 'cwd': str(OVERLAY), 'slot_receipt': slot,
              'toolchain': RUNTIME, 'environment': ENVIRONMENT, 'limits': LIMITS,
              'one_cpu_affinity': [cpu], 'source_before_sha256': sha(target['source']),
              'snapshot_before_sha256': sha(target['compile_source']),
              'object_before_sha256': sha(obj) if obj.exists() else None,
              'emitted_object': str(directory / 'candidate.olean') if kind == 'compile' else None,
              'audit_source': str(audit) if audit else None,
              'audit_source_sha256': sha(audit) if audit else None,
              'inputs_before': {'path': str(before_path), 'sha256': sha(before_path)},
              'started_unix': stage_started_unix, 'stage_started_monotonic': stage_start,
              'stage_deadline_monotonic': deadline, 'stage_budget_seconds': LIMITS['wall_seconds'],
              'controller_sha256': sha(__file__), 'input_manifest_sha256': INPUT_SHA,
              'endpoint_manifest_sha256': ENDPOINTS_SHA, 'native_processes_started': 0}
    started, final, log_path = directory / 'started.json', directory / 'final.json', directory / 'native.log'
    save(started, record)
    environment = os.environ.copy()
    for variable in ['LD_PRELOAD', 'DYLD_INSERT_LIBRARIES', 'LEAN_OPTS', 'LEAN_SRC_PATH']:
        environment.pop(variable, None)
    environment.update(ENVIRONMENT)
    proc, timed_out, error, returncode = None, False, None, None
    with log_path.open('xb') as log:
        try:
            record['remaining_wall_seconds_at_launch'] = stage_remaining(deadline)
            proc = subprocess.Popen(command, cwd=OVERLAY, env=environment, start_new_session=True,
                                    preexec_fn=lambda: child_limits(cpu), stdin=subprocess.DEVNULL,
                                    stdout=log, stderr=subprocess.STDOUT, close_fds=True)
            record.update(native_processes_started=1, child_pid=proc.pid, child_started_unix=time.time(),
                          child_started_monotonic=time.monotonic())
            child_path = directory / 'child.json'
            save(child_path, {'pid': proc.pid, 'process_group': proc.pid,
                              'started_unix': record['child_started_unix'],
                              'started_monotonic': record['child_started_monotonic'],
                              'stage_deadline_monotonic': deadline, 'started_receipt_sha256': sha(started)})
            record['child_receipt'] = {'path': str(child_path), 'sha256': sha(child_path)}
            print(json.dumps({'stage': stage, 'status': 'RUNNING', 'pid': proc.pid,
                              'started_receipt': str(started), 'log': str(log_path)}), flush=True)
            # Popen, PID evidence writes, and logging consume this same stage budget.
            record['wait_started_monotonic'] = time.monotonic()
            timeout = max(0.0, deadline - record['wait_started_monotonic'])
            record['actual_wait_timeout_seconds'] = timeout
            try:
                returncode = proc.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                timed_out = True
                returncode = kill_child(proc)
        except BaseException as exc:
            error = type(exc).__name__ + ': ' + str(exc)
            if proc is not None:
                returncode = kill_child(proc)
    collected = time.monotonic()
    record.update(returncode=returncode, timed_out=timed_out, execution_error=error,
                  child_collected_unix=time.time(), child_collected_monotonic=collected,
                  collection_deadline_overrun=collected > deadline,
                  log=str(log_path), log_sha256=sha(log_path),
                  started_receipt={'path': str(started), 'sha256': sha(started)})
    passed = returncode == 0 and not timed_out and error is None and not record['collection_deadline_overrun']
    verification_errors = []
    try:
        after = input_snapshot(config)
        save(after_path, after)
        need(after == before, 'Input103/source/runtime bytes changed during native stage')
        record.update(source_after_sha256=sha(target['source']), snapshot_after_sha256=sha(target['compile_source']))
        if kind == 'compile':
            candidate = directory / 'candidate.olean'
            regular(candidate)
            record['object_sha256'] = sha(candidate)
        else:
            record['object_after_sha256'] = sha(obj)
            record['object_sha256'] = record['object_after_sha256']
            need(record['object_before_sha256'] == record['object_after_sha256'], 'Target object changed during replay/audit')
        if kind in ['compile', 'audit']:
            record['axioms'] = axiom_inventory(log_path.read_text(), symbols)
        if audit:
            check_file(audit, record['audit_source_sha256'])
        check_runtime()
    except (GateError, OSError, UnicodeError) as exc:
        passed = False
        verification_errors.append(str(exc))
        if not after_path.exists():
            save(after_path, {'status': 'UNAVAILABLE', 'error': str(exc)})
        candidate = directory / 'candidate.olean'
        if candidate.is_file():
            record['object_sha256'] = sha(candidate)
    record['inputs_after'] = {'path': str(after_path), 'sha256': sha(after_path)}
    record['verification_errors'] = verification_errors
    record.update(completed_unix=time.time(), completed_monotonic=time.monotonic())
    record['elapsed_seconds'] = record['completed_monotonic'] - stage_start
    record['postcheck_deadline_overrun'] = record['completed_monotonic'] > deadline
    record['deadline_overrun'] = record['collection_deadline_overrun'] or record['postcheck_deadline_overrun']
    passed = passed and not record['deadline_overrun']
    if passed:
        try:
            verify_stage_timing(record)
        except GateError as exc:
            passed = False
            verification_errors.append(str(exc))
    record['status'] = 'PASS' if passed else 'FAILED_OR_INCOMPLETE'
    save(final, record)
    print(json.dumps({'stage': stage, 'status': 'NATIVE_PASS_PENDING_FINALIZATION' if passed else record['status'], 'returncode': returncode,
                      'receipt': str(final), 'elapsed_seconds': record['elapsed_seconds']}), flush=True)
    need(passed, 'Native stage failed; all evidence preserved: ' + str(final))
    # The receipt above is only native/postcheck evidence. Reuse additionally
    # requires this completion seal after validation and any object promotion.
    completion = {key: record[key] for key in ['schema', 'stage', 'module', 'symbols', 'limits',
                  'controller_sha256', 'stage_started_monotonic', 'stage_deadline_monotonic']}
    completion.update(status='FINALIZATION_PENDING', stage_receipt={'path': str(final), 'sha256': sha(final)},
                      canonical_object=target['object'], object_sha256=record['object_sha256'],
                      validation_finished_monotonic=None, promotion_finished_monotonic=None,
                      execution_error=None)
    completion_path = directory / 'completion.json'
    try:
        stage_remaining(deadline)
        verify_success(config, final, stage, symbols, before, require_completion=False)
        completion['validation_finished_monotonic'] = time.monotonic()
        stage_remaining(deadline)
        if kind == 'compile':
            promote(config, final, record)
            completion['promotion_finished_monotonic'] = time.monotonic()
        check_file(target['object'], record['object_sha256'])
        completion['completed_monotonic'] = time.monotonic()
        need(completion['completed_monotonic'] <= deadline,
             'Acceptance finalization exceeded the per-stage deadline')
        completion.update(status='PASS', completed_unix=time.time())
    except BaseException as error:
        completion.update(status='FAILED_OR_INCOMPLETE', completed_monotonic=time.monotonic(),
                          completed_unix=time.time(), execution_error=type(error).__name__ + ': ' + str(error))
        save(completion_path, completion)
        raise
    # Seal publication is still inside the stage budget. Only a subsequent
    # timely observation licenses acceptance, including after an interruption.
    save(completion_path, completion)
    observation = {'stage_receipt': {'path': str(final), 'sha256': sha(final)},
                   'completion_receipt': {'path': str(completion_path), 'sha256': sha(completion_path)},
                   'stage_deadline_monotonic': deadline}
    observation['observed_monotonic'] = time.monotonic()
    need(observation['observed_monotonic'] <= deadline,
         'Completion seal publication exceeded the per-stage deadline')
    config.setdefault('_stage_completions', {})[str(final)] = observation
    return str(final)


def slot_reference(value):
    need(value and value.strip() == value and len(value) <= 4096 and
         not any(ord(character) < 32 for character in value), 'A nonempty slot event reference is required')
    result = {'reference': value}
    path = Path(value)
    try:
        local_file = path.is_file()
    except OSError:
        local_file = False
    if local_file:
        digest = sha(path)
        saved = OUT / 'slots' / (digest + '.receipt')
        if saved.exists():
            check_file(saved, digest)
        else:
            data = path.read_bytes()
            need(hashlib.sha256(data).hexdigest() == digest, 'Slot receipt changed while reading')
            write_new(saved, data)
        result.update(path=str(path.absolute()), snapshot=str(saved), sha256=digest)
    return result


def run_requested(plan, config, slot):
    invocation = numbered(OUT / 'invocations')
    record = {'schema': SCHEMA, 'status': 'REQUESTED_NOT_ACCEPTED', 'module': MODULE, 'slot_receipt': slot,
              'controller_sha256': sha(__file__), 'started_unix': time.time(),
              'prepared_sha256': json_sha(plan), 'receipts': []}
    save(invocation / 'started.json', record)
    try:
        need(config is not None and not plan['blockers'], 'Preflight blocked: ' + '; '.join(plan['blockers']))
        need(delta_review_status()['status'] == 'PASS', 'Independent depth2 controller review is pending or differs')
        need(dependency_gate()['status'] == 'PASS', 'Exact accepted dependency evidence is invalid')
        for index, (stage, symbols) in enumerate(stage_specs(config)):
            record['receipts'].append(run_stage(config, stage, symbols, slot))
            progress = {'schema': SCHEMA, 'status': 'STAGE_COMPLETIONS_OBSERVED', 'module': MODULE,
                        'controller_sha256': sha(__file__), 'slot_receipt': slot, 'observed_unix': time.time(),
                        'receipts': list(record['receipts']),
                        'stage_completions': list(config.get('_stage_completions', {}).values())}
            save(invocation / ('observed-stage-' + str(index).zfill(2) + '.json'), progress)
        inputs = input_snapshot(config)
        accepted = state_check(config, inputs)
        need(len(accepted) == len(stage_specs(config)), 'Full target gate lacks a completed exact stage')
        prerequisite = dependency_gate()
        need(prerequisite['status'] == 'PASS', 'Accepted dependency evidence no longer validates')
        need(delta_review_status()['status'] == 'PASS', 'Independent depth2 controller review no longer validates')
        record.update(status='FULL_GATE_PASS', object_sha256=sha(config['target']['object']), dependency_gate=prerequisite,
                      endpoints=config['target']['endpoints'], input_snapshot_sha256=json_sha(inputs))
    except BaseException as error:
        record.update(status='BLOCKED_OR_FAILED', error=type(error).__name__ + ': ' + str(error))
        raise
    finally:
        record['stage_completions'] = list(config.get('_stage_completions', {}).values()) if config is not None else []
        record['completed_unix'] = time.time()
        record['native_processes_started'] = sum(
            read(path).get('native_processes_started', 0) for path in (OUT / 'attempts').glob('*/attempt*/final.json')
            if read(path).get('started_unix', 0) >= record['started_unix'])
        save(invocation / 'final.json', record)
    print(json.dumps({'status': 'FULL_GATE_PASS', 'module': MODULE, 'receipt': str(invocation / 'final.json')}), flush=True)


@contextlib.contextmanager
def lock_controller():
    OUT.mkdir(parents=True, exist_ok=True)
    with (OUT / 'controller.lock').open('a+') as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise GateError('Another depth2 controller holds the serialization lock') from exc
        yield


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run', action='store_true')
    parser.add_argument('--slot-receipt')
    args = parser.parse_args()
    if args.run and not args.slot_receipt:
        parser.error('--run requires --slot-receipt; no native execution is permitted without it')
    if args.slot_receipt and not args.run:
        parser.error('--slot-receipt requires --run')
    with lock_controller():
        plan, config, _ = prepare()
        print(json.dumps({'status': plan['status'], 'readiness': plan['readiness'],
                          'native_processes_launched': 0, 'manifest': str(OUT / 'prepared.json'),
                          'blockers': plan['blockers']}), flush=True)
        if args.run:
            def interrupted(signum, frame):
                raise KeyboardInterrupt('Controller received signal ' + str(signum))
            signal.signal(signal.SIGTERM, interrupted)
            signal.signal(signal.SIGHUP, interrupted)
            run_requested(plan, config, slot_reference(args.slot_receipt))


if __name__ == '__main__':
    try:
        main()
    except (GateError, OSError, KeyError, ValueError) as error:
        print(json.dumps({'status': 'BLOCKED_OR_FAILED', 'error': type(error).__name__ + ': ' + str(error)}), file=sys.stderr)
        raise SystemExit(2)
