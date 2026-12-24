#!/usr/bin/env python3
"""Validate seven actual new modules and reuse three established objects; no native execution."""
from datetime import datetime
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import tarfile
import zipfile
from portable_common import (ALLOWED_AXIOMS, LIMITS, STRICT_FLAGS, audit_text, digest,
    imports, pin, require, safe_member, save_json, source_endpoints, stage_evidence, uncomment, verify)
from typed_header_parser import parse_checked_headers
ROOT = Path('/workspace/scratch/daec73a8d73c/p196-r60-bindings')
HERE = Path(__file__).resolve().parent
BUNDLE = ROOT / 'hosted_retry2'
ACTUAL = ROOT / 'first10_continuation_actual'
STD_SOURCES = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/src/lean')
COMMIT = 'a63d625ed9b278de483aa4ef7e7fb5bf0e0b5c9a'
PINS_SHA = '8496ad5d128f53ed8b845aec7ed4cc4fdb8204cb0d1b91983a68b11674153a37'
ZIP_SHA = '356a13d0327bda4151a6e84e82e3f4e8eecba4ae265c2d02d3f9083a088fb2ec'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
MODULES = [PREFIX + n for n in ['SavedRupDirect19963','SavedRupDirect19950']] + [PREFIX + f'SavedRupTransports{a}_{a+7}' for a in range(19912,19976,8)]
DEPENDENCIES = [PREFIX + n for n in ['RupComposition','SignedRenaming','SavedRupDirect19853','SavedRupDirect19869','SavedRupDirect19871']]
STAGES = ('compile','replay','audit')

def identity(raw): return {'bytes': len(raw), 'sha256': digest(raw)}

def pair(row): return {key: row[key] for key in ('bytes', 'sha256')}

def checked(raw, expected):
    require(identity(raw) == pair(expected), 'exact retained byte identity')
    return raw

def record(path): return {'path': str(path), **pin(path)}

def context(pins, row, sources, known, runtime):
    closure = {}
    def visit(module):
        if module in closure: return
        if module.startswith('P196.'):
            require(module in known and module in sources, 'unaccepted custom import')
            expected, text = known[module], sources[module]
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
    return {'module': row['module'], 'source': row['source'], 'audit': row['audit'], 'imports': closure,
        'compiler_sha256': pins['runtime']['compiler_sha256'], 'checker_sha256': pins['runtime']['checker_sha256'],
        'strict_flags': pins['strict_flags'], 'resource_limits': pins['resource_limits'], 'endpoints': row['endpoints']}

def validate_new(row, observed, expected, pins, runtime, read, previous_finish):
    module = row['module']; stem = module.rsplit('.', 1)[1]
    object_member = f'stages/{stem}/compile/attempt_0001/owned.olean'
    object_pin = identity(read(object_member))
    require(observed['module'] == module and observed['status'] == 'THREE_STAGES_PASSED' and
            observed['source'] == row['source'] and observed['object'] == object_pin and
            observed['endpoints'] == row['endpoints'], 'actual new module acceptance identity')
    stages, members, headers = [], [], None
    for stage in STAGES:
        base = f'stages/{stem}/{stage}/attempt_0001'; member = base + '/receipt.json'
        raw = read(member); receipt = json.loads(raw); members.append(member)
        require(receipt['module'] == module and receipt['stage'] == stage and receipt['status'] == 'PASSED' and
                receipt['returncode'] == 0 and receipt['origin_pins_sha256'] == PINS_SHA and
                receipt['input_pins'] == receipt['after_pins'] == expected and receipt['resource_limits'] == LIMITS and
                'after_state_capture_error' not in receipt and 'error' not in receipt,
                'actual successful new stage and unchanged complete input context')
        start, finish = datetime.fromisoformat(receipt['started_at']), datetime.fromisoformat(receipt['finished_at'])
        require(finish >= start and receipt['seconds'] >= 0 and isinstance(receipt['native_pid'], int) and
                (previous_finish is None or start >= previous_finish), 'actual serial native timing')
        previous_finish = finish
        read(base + '/source.lean.snapshot', row['source']); read(base + '/audit.lean.snapshot', row['audit'])
        require(receipt['owned_object']['file'] == object_member and pair(receipt['owned_object']) == object_pin,
                'one retained object for all three native stages')
        env = receipt['environment']; objects = env['LEAN_PATH']; work = str(PurePosixPath(objects).parent)
        require(objects == work + '/objects' and work.endswith('/r60-native22-work'), 'one exact package namespace')
        output = str(PurePosixPath(work).parent / 'r60-native22-result')
        sysroot = work + '/runtime/' + runtime['prefix']
        expected_env = {'PATH': sysroot + '/bin:/usr/bin:/bin', 'LEAN_PATH': objects, 'LEAN_SYSROOT': sysroot,
            'LEAN_NUM_THREADS': '1', 'KERNEL_REPLAY_JOBS': '1', 'KERNEL_REPLAY_BATCH_SIZE': '1',
            'LD_LIBRARY_PATH': sysroot + '/lib/lean:' + sysroot + '/lib', 'OMP_NUM_THREADS': '1',
            'OPENBLAS_NUM_THREADS': '1', 'LC_ALL': 'C.UTF-8', 'TZ': 'UTC', 'TMPDIR': output + '/' + base + '/tmp'}
        require(env == expected_env, 'exact actual runtime environment')
        command = [sysroot + '/bin/lean', *STRICT_FLAGS, '--root=' + objects]
        if stage == 'compile':
            command += ['-o', output + '/' + object_member, objects + '/' + module.replace('.', '/') + '.lean']
            require(receipt['object_before'] is None, 'new compilation has no predecessor object')
        elif stage == 'replay': command = [work + '/runtime/lean4checker', '--verbose', module]
        else: command += [objects + '/_audits/' + stem + '.lean']
        require(receipt['command'] == command, 'exact strict native command')
        if stage != 'compile':
            alias = {'module': module, **object_pin}
            require(receipt['object_before'] == object_pin and receipt['target_alias_before'] ==
                    receipt['target_alias_after'] == alias, 'same replay/audit object before and after')
        if stage == 'audit':
            require(receipt['executed_audit_before'] == receipt['executed_audit_after'] == row['audit'] and
                    receipt['executed_audit_path'] == command[-1], 'actual imported audit identity')
        log = read(receipt['log']['file'], receipt['log']).decode()
        evidence = stage_evidence(stage, log, module, row['endpoints'])
        require(evidence == receipt['evidence'], 'actual typed/axiom/replay log evidence')
        if stage == 'audit': headers = parse_checked_headers(log, row['endpoints'])
        stages.append({'stage': stage, 'original_status': 'PASSED', 'native_returncode': 0,
            'receipt': {'member': member, **identity(raw)}, 'log': receipt['log'],
            'source_snapshot_member': base + '/source.lean.snapshot', 'audit_snapshot_member': base + '/audit.lean.snapshot',
            'object': {'member': object_member, **object_pin}, 'evidence': evidence,
            'seconds': receipt['seconds'], 'command': command, 'new_native_processes': 0})
    require([s['stage'] for s in observed['stages']] == list(STAGES) and
            all(s['disposition'] == 'NEW_ACCEPTED_STAGE' and s['new_native_processes'] == 1 for s in observed['stages']),
            'exact three actual new native stages')
    return {'module': module, 'status': 'THREE_ACTUAL_NATIVE_STAGES_VALIDATED',
        'source': row['source'], 'audit': row['audit'], 'object': {'member': object_member, **object_pin},
        'source_member': f'stages/{stem}/compile/attempt_0001/source.lean.snapshot',
        'endpoints': row['endpoints'], 'endpoint_count': len(row['endpoints']), 'stages': stages,
        'actual_printed_statements': headers, 'complete_verified_context': expected,
        'import_identity_count': len(expected['imports'])}, previous_finish, members

def main():
    raw_pins = (BUNDLE / 'pins.json').read_bytes(); require(digest(raw_pins) == PINS_SHA, 'exact released continuation profile')
    pins = json.loads(raw_pins)
    require(not pins['preparation_hold'] and pins['coordination_reference'] and
            [r['module'] for r in pins['targets']] == MODULES and pins['accepted_modules'] == DEPENDENCIES and
            pins['reused_modules'] == MODULES[:3] and pins['remaining_modules'] == MODULES[3:] and
            pins['endpoint_counts'] == {'total': 190, 'reused': 28, 'remaining': 162} and
            pins['strict_flags'] == STRICT_FLAGS and pins['resource_limits'] == LIMITS and
            pins['allowed_axioms'] == sorted(ALLOWED_AXIOMS), 'exact released source/resource scope')
    for name, expected in pins['prepared_files'].items(): verify(BUNDLE / name, expected)
    for name in ['portable_common.py', 'typed_header_parser.py']: verify(HERE / name, pins['prepared_files'][name])
    held_raw = (BUNDLE / pins['held_profile_file']).read_bytes()
    require(digest(held_raw) == pins['held_profile_sha256'] == 'b10afb3aab151914448d3c4ca4137567c8c0d77934024efb3576bafa214e59f7',
            'original independently reviewed held profile')
    held = json.loads(held_raw); review_spec = pins['independent_review']; verify(BUNDLE / review_spec['file'], review_spec)
    review = json.loads((BUNDLE / review_spec['file']).read_text())
    require(review['status'] == 'PASS_CONTINUATION_STATIC_REVIEW' and review['reviewed_pins_sha256'] == digest(held_raw) and
            review_spec['sha256'] == '716bd83a65a359ad524a3884222e308700117ed5d714798a4cc4292103abf857', 'exact independent release review')
    allowed = {'preparation_hold','coordination_reference','independent_review','held_profile_sha256','held_profile_file'}
    require(set(held) == set(pins) and all(held[k] == pins[k] for k in held if k not in allowed), 'release changed metadata only')
    source_bytes = {}
    for row in pins['targets']:
        raw = checked((BUNDLE / row['source_file']).read_bytes(), row['source'])
        audit = checked((BUNDLE / row['audit_file']).read_bytes(), row['audit'])
        require(source_endpoints(raw.decode()) == row['endpoints'] and imports(raw.decode()) == row['imports'] and
                audit.decode() == audit_text(row['module'], row['endpoints']), 'exact source/imported-audit contract')
        require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b|#eval|skipKernelTC', uncomment(raw.decode())), 'no unchecked source command')
        source_bytes[row['module']] = raw
    actual_zip = ACTUAL / 'artifact.zip'; zip_pin = verify(actual_zip, {'bytes': 7307568, 'sha256': ZIP_SHA})
    candidates = json.loads((ACTUAL / 'artifacts.json').read_text())['artifacts']
    artifacts = [r for r in candidates if r['id'] == 17798116988]; require(len(artifacts) == 1, 'unique actual artifact')
    artifact = artifacts[0]; run = json.loads((ACTUAL / 'run.json').read_text())
    require(artifact['workflow_run']['id'] == 51659643138 and artifact['workflow_run']['head_sha'] == COMMIT and
            artifact['digest'] == 'sha256:' + ZIP_SHA and artifact['size_in_bytes'] == zip_pin['bytes'], 'actual artifact/run/source identity')
    require(run['id'] == 51659643138 and run['head_sha'] == COMMIT and run['run_attempt'] == 1 and
            run['status'] == 'completed' and run['conclusion'] == 'success', 'actual successful workflow')
    with zipfile.ZipFile(actual_zip) as archive:
        names = archive.namelist(); require(len(names) == len(set(names)) and archive.testzip() is None, 'unique CRC-valid actual ZIP')
        for item in archive.infolist():
            safe_member(item.filename); require(not stat.S_ISLNK(item.external_attr >> 16), 'regular relative evidence members')
        def read(name, expected=None):
            raw = archive.read(name)
            return checked(raw, expected) if expected is not None else raw
        require(read('pins.json') == raw_pins, 'actual executed profile identical')
        result = json.loads(read('run.json'))
        require(result['status'] == 'PASS_EXPLICIT_FIRST10_SCOPE_WITH_THREE_PRIOR_OBJECTS' and
                result['pins_sha256'] == PINS_SHA and result['native_processes_started'] == 21 and
                result['prior_native_processes'] == 9 and result['prior_completed_stages_reexecuted'] == 0 and
                result['accepted_dependency_recompilations'] == result['accepted_dependency_replays'] == 0 and
                result['reused_module_count'] == 3 and result['remaining_module_count'] == 7 and
                result['endpoint_counts'] == pins['endpoint_counts'] and
                [r['module'] for r in result['modules']] == MODULES and
                result['registered_prior_runs'] == [51655127097,51656787785] and
                not result['global_refutation_claim'] and not result['P196_resolved_claim'], 'exact actual continuation boundary')
        dependency_spec = pins['dependency_archive']; verify(BUNDLE / dependency_spec['file'], dependency_spec)
        dependency_raw = read('original_dependency_manifest.json')
        require(digest(dependency_raw) == dependency_spec['manifest_sha256'], 'unchanged accepted dependency manifest')
        dependency = json.loads(dependency_raw)
        require([r['module'] for r in dependency['modules']] == DEPENDENCIES, 'exact five established dependencies')
        known, sources = {}, {}
        with tarfile.open(BUNDLE / dependency_spec['file'], 'r:gz') as package:
            require(package.extractfile('MANIFEST.json').read() == dependency_raw, 'original accepted package')
            for row in dependency['modules']:
                known[row['module']] = {field: pair(row[field]) for field in ['source','object']}
                sources[row['module']] = checked(package.extractfile(row['source_member']).read(), row['source']).decode()
                checked(package.extractfile(row['object_member']).read(), row['object'])
        runtime_manifest_raw = read('runtime_provenance/MANIFEST.json')
        require(digest(runtime_manifest_raw) == pins['runtime']['manifest_sha256'], 'accepted runtime export manifest')
        runtime_manifest = json.loads(runtime_manifest_raw)
        require(runtime_manifest['status'] == 'OFFICIAL_RUNTIME_AND_SOURCE_EXPORT_PASSED', 'official accepted runtime export')
        execution = json.loads(read('runtime_provenance/execution.json', runtime_manifest['files']['execution.json']))
        runtime_raw = read('runtime_provenance/runtime-files.json', runtime_manifest['files']['runtime-files.json'])
        require(digest(runtime_raw) == pins['runtime']['runtime_files_sha256'] and
                execution['compiler_sha256'] == pins['runtime']['compiler_sha256'] and
                execution['checker_sha256'] == pins['runtime']['checker_sha256'] and
                execution['checker_commit'] == pins['runtime']['checker_source_commit'] and
                digest(read('runtime_provenance/lean4checker-source.bundle')) == pins['runtime']['checker_bundle_sha256'],
                'same official runtime/compiler/checker identities')
        runtime = json.loads(runtime_raw)
        prior = pins['prior_hosted']; prior_raw = read('prior_hosted/artifact.zip', prior)
        require(prior['sha256'] == '3b356de2be4ea0fbcdedffd56766b92a67650aa46ae72084ab3eb4ac6344a5cf', 'same established prior artifact')
        recovery_raw = read('prior_hosted/actual_audit_recovery.json', prior['recovery_receipt'])
        require(digest(recovery_raw) == '57c9aebe6a5b39bec9ac2fc107b66b3f0fda78a511c476b8393f40b1abc0fec1', 'existing original acceptance receipt')
        recovery = json.loads(recovery_raw)
        review_raw = read('prior_hosted/recovery_independent_review.json', prior['recovery_review'])
        require(digest(review_raw) == 'fedc48051550c8f11c802b72989c63bc944f2ecccceb489132effef8d17d196b', 'existing independent acceptance review')
        require(recovery['status'] == 'EXACT_ACTUAL_NATIVE_EVIDENCE_RECOVERED_NO_REEXECUTION' and
                recovery['native_processes_in_this_recovery'] == 0 and
                [r['module'] for r in recovery['modules']] == MODULES[:3], 'established prior acceptance scope')
        reused = []
        with zipfile.ZipFile(io.BytesIO(prior_raw)) as original:
            for old, target, observed in zip(recovery['modules'], pins['targets'][:3], result['modules'][:3]):
                module = target['module']
                raw_source = checked(original.read(old['source_member']), target['source'])
                require(raw_source == source_bytes[module] and old['source'] == target['source'] and
                        old['audit'] == target['audit'] and old['endpoints'] == target['endpoints'], 'same prior theorem source/audit')
                checked(original.read(old['object']['member']), old['object'])
                require(observed['status'] == 'REUSED_ACTUAL_PRIOR_ACCEPTANCE' and observed['module'] == module and
                        observed['new_native_processes'] == 0 and observed['source'] == old['source'] and
                        observed['object'] == pair(old['object']) and observed['endpoints'] == old['endpoints'] and
                        observed['prior_run_id'] == 51656787785 and observed['recovery_receipt'] == prior['recovery_receipt'] and
                        observed['original_receipt_members'] == [s['receipt']['member'] for s in old['stages']] and
                        observed['audit_false_negative_recovered'] == old['audit_recovery_required'], 'actual reuse of established object')
                expected = context(pins, target, sources, known, runtime['files'])
                for old_stage in old['stages']:
                    receipt = json.loads(checked(original.read(old_stage['receipt']['member']), old_stage['receipt']))
                    require(receipt['input_pins'] == receipt['after_pins'] == expected,
                            'prior accepted source/import/runtime context equals current restore')
                known[module] = {'source': old['source'], 'object': pair(old['object'])}
                sources[module] = raw_source.decode()
                reused.append({'module': module, 'status': 'PRIOR_ACCEPTANCE_REUSED_WITH_MATCHING_CURRENT_CONTEXT',
                    'source': old['source'], 'audit': old['audit'], 'object': old['object'],
                    'source_member': old['source_member'], 'endpoints': old['endpoints'], 'endpoint_count': old['endpoint_count'],
                    'original_archive': prior, 'acceptance_receipt': prior['recovery_receipt'],
                    'independent_review': prior['recovery_review'], 'current_context': expected,
                    'new_native_processes': 0, 'old_native_phases_rerun': False, 'old_endpoint_audits_recomputed': False})
        modules, seen, previous_finish = [], [], None
        for row, observed in zip(pins['targets'][3:], result['modules'][3:]):
            expected = context(pins, row, sources, known, runtime['files'])
            accepted, previous_finish, receipts = validate_new(row, observed, expected, pins, runtime, read, previous_finish)
            modules.append(accepted); seen.extend(receipts)
            known[row['module']] = {'source': row['source'], 'object': pair(accepted['object'])}
            sources[row['module']] = source_bytes[row['module']].decode()
        require(len(modules) == 7 and sum(r['endpoint_count'] for r in modules) == 162 and
                sum(r['endpoint_count'] for r in reused) == 28, 'exact new and retained endpoint scopes')
        require(set(seen) == {name for name in names if re.fullmatch(r'stages/.+/(compile|replay|audit)/attempt_\d+/receipt\.json', name)},
                'all and only 21 new native receipts')
        allowed_prefixes = [f'stages/{m.rsplit(".",1)[1]}/{s}/attempt_0001/' for m in MODULES[3:] for s in STAGES]
        require(all(any(name.startswith(prefix) for prefix in allowed_prefixes) for name in names
                    if name.startswith('stages/') and not name.endswith('/')), 'no extra modules, attempts or old phases')
        require(not result['runtime_reuse']['runtime_rebuilt'] and not result['runtime_reuse']['checker_rebuilt'], 'runtime/checker reused')
        all_endpoints = [name for row in pins['targets'] for name in row['endpoints']]
        counts = {suffix: sum(n.endswith(suffix) for n in all_endpoints)
                  for suffix in ['.saved_local_unsat','.saved_clause_entailment','.localFormula_clausewise']}
        require(counts == {'.saved_local_unsat':64,'.saved_clause_entailment':64,'.localFormula_clausewise':62}, 'complete local theorem families')
        acceptance = {'schema':'p196-r60-first10-continuation-actual-acceptance-v1',
            'status':'SEVEN_NEW_NATIVE_MODULES_ACCEPTED_THREE_PRIOR_OBJECTS_REUSED',
            'source_commit':COMMIT,'run_id':run['id'],'artifact_id':artifact['id'],'run_attempt':1,
            'whole_workflow_status':run['status'],'whole_workflow_conclusion':run['conclusion'],
            'actual_archive':{'path':str(actual_zip),**zip_pin},'released_profile':record(BUNDLE/'pins.json'),
            'api_run_metadata':record(ACTUAL/'run.json'),'api_artifact_metadata':record(ACTUAL/'artifacts.json'),
            'validator':record(Path(__file__)),'helper_files':{n:record(HERE/n) for n in ['portable_common.py','typed_header_parser.py']},
            'modules':modules,'reused_modules':reused,'new_module_count':7,'reused_module_count':3,
            'new_endpoint_count':162,'reused_endpoint_count':28,'total_endpoint_count':190,
            'original_scope_theorem_family_counts':counts,
            'native_processes_in_original_run':21,'prior_completed_native_processes_reused':9,
            'native_processes_in_this_validation':0,'network_requests':0,'reference_mutations':0,
            'accepted_dependency_recompilations':0,'accepted_dependency_replays':0,
            'old_native_phases_rerun':False,'old_endpoint_audits_recomputed':False,
            'original_candidate_or_artifact_modified':False,'P196_resolved':False,'global_refutation_proved':False,
            'mathematical_scope':'Completes the original64 local saved-step UNSAT and entailment proofs for actions19912..19975, including62 clausewise transport theorems. Global trace bindings are not asserted here.'}
    require(verify(actual_zip, zip_pin) == zip_pin and digest((BUNDLE/'pins.json').read_bytes()) == PINS_SHA, 'inputs remain unchanged')
    save_json(HERE/'acceptance.json',acceptance)
    print(json.dumps({'acceptance':record(HERE/'acceptance.json'),'new_modules':7,'new_endpoints':162,
                      'reused_modules':3,'reused_endpoints':28,'new_native_processes':0,'network_requests':0},indent=2))

if __name__ == '__main__': main()
