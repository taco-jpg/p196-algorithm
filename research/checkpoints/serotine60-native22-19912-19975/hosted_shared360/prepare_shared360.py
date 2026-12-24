#!/usr/bin/env python3
"""Recover the held shared360 packet from exact existing files; no native/network/ref actions."""
import ast
import gzip
import io
import json
from pathlib import Path
import tarfile
from portable_common import (ALLOWED_AXIOMS, LIMITS, PREFIX, STRICT_FLAGS, audit_text,
    digest, imports, pin, require, save_json, source_endpoints, verify)

OUT = Path(__file__).resolve().parent
ROOT = OUT.parent
RESTORED = ROOT / 'checkpoint4_payload'
PEER = Path('/workspace/scratch/4afafa01ec65/rup19592_19719')
TARGET = PREFIX + 'SavedRup19592_19719CoreHints'
CORE = PREFIX + 'CoreData'
SMALL = [PREFIX + 'RupComposition', PREFIX + 'SavedRup19528_19591CoreHints']
FIRST10_COMMIT = '5877b0e5de4f5cf017e0981b49a06efa8d6ec876'

def actual(path):
    path = Path(path)
    try:
        relative = path.relative_to('/tmp/p196-r60-bindings')
        return ROOT / relative if (ROOT / relative).exists() else RESTORED / relative
    except ValueError: return path

def copied(source, relative, expected=None):
    source = Path(source); data = verify(source, expected) if expected else pin(source)
    target = OUT / relative; target.parent.mkdir(parents=True, exist_ok=True)
    raw = source.read_bytes()
    if target.exists(): require(target.read_bytes() == raw, 'changed prepared file')
    else: target.write_bytes(raw)
    return {'file': relative, 'origin_path': str(source), **data}

def accepted_subset(base, delta):
    rup = next(r for r in base['modules'] if r['module'] == SMALL[0])
    hints = {k: delta[k] for k in ['module', 'source', 'object', 'imports']}
    hints['acceptance'] = {'kind': 'existing_three_stage_acceptance',
        'stages': delta['stages'], 'summary_receipt': delta['summary_receipt'],
        'import_closure_matches_frozen_base': delta['import_closure_matches_frozen_base'],
        'original_delta_status': delta['status'], 'new_gates': 0}
    files, crosswalk, hashes = {}, {}, {}
    def add(descriptor, member=None):
        path = Path(descriptor['path']); data = verify(actual(path), descriptor)
        member = member or hashes.get(data['sha256']) or ('evidence/' + data['sha256'] + '/' + path.name)
        if member in files: require(files[member]['sha256'] == data['sha256'], 'archive collision')
        files.setdefault(member, {'path': str(path), 'member': member, **data})
        crosswalk[str(path)] = member; hashes.setdefault(data['sha256'], member)
        return member
    def collect(value):
        if isinstance(value, dict):
            if isinstance(value.get('path'), str) and 'sha256' in value: add(value)
            for child in value.values(): collect(child)
        elif isinstance(value, list):
            for child in value: collect(child)
    modules = []
    for row in [rup, hints]:
        stem = 'lean/' + row['module'].replace('.', '/')
        source = add(row['source'], stem + '.lean'); obj = add(row['object'], stem + '.olean')
        collect(row['acceptance'])
        modules.append({**row, 'source_member': source, 'object_member': obj})
    for name in ['dependency_reuse.json', 'dependency_reuse_corehints21_delta.json']:
        path = Path('/tmp/p196-r60-bindings/reviews') / name
        add({'path': str(path), **pin(actual(path))}, 'evidence/' + name)
    manifest = {'schema': 'p196-r60-shared360-accepted-small-dependencies-v1',
        'status': 'EXACT_PREVIOUSLY_ACCEPTED_BYTES_NO_NEW_PROOF_ACCEPTANCE', 'modules': modules,
        'evidence_path_crosswalk': crosswalk,
        'files': [{k: v for k, v in row.items() if k != 'path'} for row in files.values()],
        'new_native_processes': 0, 'new_proof_acceptance': False,
        'excluded_large_object': CORE, 'large_object_route': 'original accepted artifact17776743590'}
    raw = (json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode()
    archive = OUT / 'shared360-small-accepted.tar.gz'; require(not archive.exists(), 'preserve existing archive')
    def info(name, size):
        value = tarfile.TarInfo(name); value.size = size; value.mode = 0o644; return value
    with archive.open('xb') as stream, gzip.GzipFile(fileobj=stream, mode='wb', filename='', mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode='w|') as bundle:
            bundle.addfile(info('MANIFEST.json', len(raw)), io.BytesIO(raw))
            for member, row in sorted(files.items()):
                with actual(row['path']).open('rb') as incoming: bundle.addfile(info(member, row['bytes']), incoming)
                verify(actual(row['path']), row)
    (OUT / 'small_dependency_manifest.json').write_bytes(raw)
    return {'file': archive.name, **pin(archive), 'manifest_sha256': digest(raw),
            'module_count': 2, 'uncompressed_bytes': sum(r['bytes'] for r in files.values())}

def main():
    require(not (OUT / 'pins.json').exists(), 'never overwrite a frozen candidate profile')
    base_path = RESTORED / 'reviews/dependency_reuse.json'
    delta_path = RESTORED / 'reviews/dependency_reuse_corehints21_delta.json'
    verify(base_path, {'sha256': 'd4fb507669982bf90dcfd7b843d817e39038bc916e08b0e8aec16241c7296dbd'})
    verify(delta_path, {'sha256': '438b22e6c59a667f3a4b234128f270af00887127a5f8cbaa01b805d928cdc554'})
    base, delta = json.loads(base_path.read_text()), json.loads(delta_path.read_text())
    require(base['status'] == 'PASS_EXACT_EXISTING_DEPENDENCIES' and
            delta['status'] == 'PASS_EXACT_EXISTING_DEPENDENCY_ADDITION', 'accepted dependency evidence')
    origins = {'runner.py': 'fc878abf9d04387ffd0ac36637246031c7e89ae79dbd65873bb609d168af95d7',
        'stage_engine.py': 'bd3dd6f8c3af976882ed72447d1c951c0272e3d44a25670400446e5e79d123ea',
        'runtime_reuse.py': '01713de85a5cc180b40438d17490931449f33e58db148b0f3cbb8d4b0198867a',
        'accepted_export.py': '4cbeb3eb3b4f0737f56b30410d64805b482fd652f68182346a770f01192a29ca'}
    for name, sha in origins.items(): verify(OUT / name, {'sha256': sha})
    evidence = []
    for source, relative, sha in [
        (PEER / 'core_binding/generation.json', 'evidence/generation.json', '3711ffbd2a7726f5b1e5e06c32d501f0aedfc932add1983446fa5f8d813b29e8'),
        (PEER / 'reviews/core_source_independent_review.json', 'evidence/core_source_independent_review.json', 'acafdf2b797b5418633f9231581dccbc534cc674360d325cb616590615d31b64'),
        (RESTORED / 'checkpoint4/shared360_dependency_routes.json', 'evidence/shared360_dependency_routes.json', '888f1b1560e4ac7afdd2b4db7e17e932ee2233f95bd18010fb37b80cd484fead'),
        (PEER / 'isolated_ci/evidence/coredata_artifact_api.json', 'evidence/coredata_artifact_api.json', '6fc988b2efb465a24e8b7ab66d051f44fe8d0f14839c6d2edc7ce030472df676'),
        (PEER / 'isolated_ci/evidence/coredata_actual_archive_layout.json', 'evidence/coredata_actual_archive_layout.json', 'c6dfbcc0161491e9a4c05af5b89bca13ed212585cc1f82014bc98050189be1fe')]:
        evidence.append(copied(source, relative, {'sha256': sha}))
    name = TARGET.split('.')[-1]
    original = PEER / 'core_binding/lean' / Path(TARGET.replace('.', '/')).with_suffix('.lean')
    source = copied(original, 'sources/' + name + '.lean',
        {'bytes': 289969, 'sha256': 'f901cc656c44fe138a30f208de6fd6567b4677b68a758ae812de612b300f7542'})
    text = (OUT / source['file']).read_text(); endpoints = source_endpoints(text)
    require(len(endpoints) == 1080, 'original endpoint count')
    audit = OUT / 'audits' / (name + '.lean'); audit.parent.mkdir(exist_ok=True)
    audit.write_text(audit_text(TARGET, endpoints))
    target = {'module': TARGET, 'source_file': source['file'], 'source': pin(OUT / source['file']),
        'audit_file': str(audit.relative_to(OUT)), 'audit': pin(audit), 'imports': imports(text), 'endpoints': endpoints}
    historical = PEER / 'isolated_ci/history/four_target_controls_50b9e06b.tar.gz'
    with tarfile.open(historical, 'r:gz') as bundle:
        original_plan = json.loads(bundle.extractfile('plan.json').read())
    core = dict(next(r for r in original_plan['artifacts'] if r['name'] == 'coredata'))
    core.update(expected_conclusion='failure', run_attempt=1,
        workflow_status_provenance='Parent verified actual whole-run failure; hosted execution validates it again.',
        acceptance_basis='Exact passed individual report, accepted module key, source/object/trace hashes.')
    require(core['id'] == 17776743590 and core['run'] == 51608119836 and
        core['head_sha'] == '05bfcd0ca7e55877a57e72bbbd31121beedb983a' and
        core['source_commit'] == 'aefd53aaa9ed266b87250b0f4fe0bdf256e0299a', 'original artifact identities')
    accepted = {}
    for module in [CORE] + SMALL:
        row = delta if module == SMALL[1] else next(r for r in base['modules'] if r['module'] == module)
        accepted[module] = {field: {key: row[field][key] for key in ['bytes', 'sha256']}
                            for field in ['source', 'object']}
    archive = accepted_subset(base, delta)
    def segments(text):
        return {n.name: ast.get_source_segment(text, n) for n in ast.parse(text).body if isinstance(n, ast.FunctionDef)}
    before = segments((PEER / 'isolated_ci/restore_inputs.py').read_text())
    after = segments((OUT / 'accepted_export.py').read_text())
    require(all(before[n] == after[n] for n in ['validate_export_zip', 'restore_export']), 'exact accepted-export bodies')
    save_json(OUT / 'implementation_provenance.json', {
        'schema': 'p196-r60-shared360-recovered-implementation-provenance-v1',
        'first10_immutable_commit': FIRST10_COMMIT, 'recovered_control_hashes': origins,
        'recovered_runner_matches_recorded_pre_reset_bytes': True,
        'stage_engine_origin': 'Byte-exact first10 runner restored by parent from immutable publication.',
        'runtime_origin': {'file': 'runtime_reuse.py', **pin(OUT / 'runtime_reuse.py')},
        'runtime_transport_review': {'file': 'evidence/retry_transport_independent_review.json',
                                    **pin(OUT / 'evidence/retry_transport_independent_review.json')},
        'runtime_before_transport_fix': {'file': 'provenance/runtime_reuse_before_transport_fix.py.txt',
                                        **pin(OUT / 'provenance/runtime_reuse_before_transport_fix.py.txt')},
        'original_accepted_export_bodies_unchanged': ['validate_export_zip', 'restore_export'],
        'source_generation': evidence[0], 'source_review': evidence[1],
        'coredata_transport': 'Same reviewed ArtifactRuntime.download as runtime; no separate downloader.',
        'workflow_head_is_transport_source_commit': core['head_sha'],
        'accepted_proof_source_commit_is_separate': core['source_commit'],
        'storage_recovery_record': {'file': 'storage_recovery_state.json', **pin(OUT / 'storage_recovery_state.json')},
        'new_native_processes': 0, 'downloads': 0, 'reference_mutations': 0,
        'fresh_final_profile_review_required': True})
    files = [str(p.relative_to(OUT)) for p in sorted(OUT.glob('*.py'))]
    files += ['implementation_provenance.json', 'storage_recovery_state.json', 'small_dependency_manifest.json',
              target['source_file'], target['audit_file']]
    files += [str(p.relative_to(OUT)) for folder in ['evidence', 'provenance'] for p in sorted((OUT / folder).rglob('*')) if p.is_file()]
    pins = {'schema': 'p196-r60-shared360-held-candidate-v1', 'repository': 'taco-jpg/p196-algorithm',
        'toolchain': 'leanprover/lean4:v4.19.0',
        'runtime': json.loads((ROOT / 'hosted_candidate/pins.json').read_text())['runtime'],
        'targets': [target], 'accepted_modules': [CORE] + SMALL, 'accepted_imports': accepted,
        'dependency_archive': archive, 'coredata_artifact': core,
        'prepared_files': {name: pin(OUT / name) for name in files},
        'resource_limits': LIMITS, 'strict_flags': STRICT_FLAGS, 'allowed_axioms': sorted(ALLOWED_AXIOMS),
        'execution_ownership': {'reference': 'Serotine:1304', 'sole_executor': 60, 'previous_owner': 22,
                                'scope': 'Only unchanged shared360 CoreHints22 source.'},
        'preparation_hold': True, 'release_reference': None, 'workflow_file': 'research-r60-shared360.yml',
        'source_state': 'GENERATED_UNCOMPILED_PENDING_THREE_NATIVE_STAGES',
        'first10_immutable_commit': FIRST10_COMMIT,
        'scope_exclusions': ['all first10 source modules', 'all initial/global/consumer source modules',
                             'all previously accepted dependency recompilations and replays'],
        'continuation_contract': 'First hosted launch only. Fresh-job continuation requires actual prior-artifact intake and separate review.',
        'recovery_status': 'Original proof/control bytes checked; new reconstructed held profile requires fresh independent review.',
        'claims': {'P196_resolved': False, 'global_native22_refutation': False, 'new_results_verified': False}}
    save_json(OUT / 'pins.json', pins)
    save_json(OUT / 'source_scope_receipt.json', {'status': 'RECOVERED_HELD_PREPARED_NOT_EXECUTED',
        'pins': pin(OUT / 'pins.json'), 'source': source, 'source_modules': 1, 'hints': 360,
        'endpoints': 1080, 'accepted_custom_dependencies': 3, 'small_archive': archive,
        'new_native_processes': 0, 'downloads': 0, 'reference_mutations': 0})
    print(json.dumps({'pins': pin(OUT / 'pins.json'), 'archive': archive, 'native_processes': 0}, indent=2))

if __name__ == '__main__': main()
