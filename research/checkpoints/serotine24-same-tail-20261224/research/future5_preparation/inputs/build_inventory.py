#!/usr/bin/env python3
"""Read existing source/JSON/ZIP bytes and write preparation-only metadata.

This helper has no network, compiler, checker, extraction, or subprocess entry.
It does not materialize an overlay or admit the pending certificate object.
"""
from __future__ import annotations

import collections
import copy
import hashlib
import json
from pathlib import Path
import re
import stat
import zipfile


ROOT = Path('/workspace/scratch/ee28969dc423')
OUT = Path('/tmp/p196-r24-future5-inputs')
RECOVERY = ROOT / 'recovery2050'
OVERLAY = ROOT / 'evidence/future5_preparation/overlay'
PENDING_MODULE = 'P196.NeutralNineCap.EightBulkWidthTwoActualInletPathExclusion'
ADDITIONAL_COMMIT = '361fdff2f1eed499384c2c637e2be07d4c48c7e6'
ADDITIONAL_PATH = 'research/checkpoints/serotine24-same-tail-20261224/research/depth2_lean_source/depth2_additional13.zip'
ARCHIVE_PINS = {
    'e8': {
        'path': str(RECOVERY / '17787307302.zip'),
        'bytes': 102722671,
        'sha256': 'dd93f4c3b21ad1b97b45f1c2ebff3df8f48bb87d2890e96bb68a9f4c9db1e05e',
        'provider': 'github_actions_artifact',
        'repository': 'taco-jpg/p196-algorithm',
        'artifact_id': 17787307302,
        'run_id': 51633133342,
        'selected_pairs': 99,
    },
    'additional13': {
        'path': str(RECOVERY / 'depth2_additional13.zip'),
        'bytes': 1615685,
        'sha256': '529c204e0119e70b8a71df12493cb61ecfd2683306adb04d40074052f75eec7d',
        'provider': 'github_repository',
        'repository': 'taco-jpg/p196-algorithm',
        'commit': ADDITIONAL_COMMIT,
        'repository_path': ADDITIONAL_PATH,
        'selected_pairs': 13,
    },
    'suffix_inspected_unused': {
        'path': str(RECOVERY / '17787243031.zip'),
        'bytes': 44966745,
        'sha256': '95fc11855d24e2f1cac921a9fab191c087fb755062609ef7939d9830b73a3f4b',
        'provider': 'github_actions_artifact',
        'repository': 'taco-jpg/p196-algorithm',
        'artifact_id': 17787243031,
        'run_id': 51634671985,
        'selected_pairs': 0,
    },
}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_record(path: Path, expected_sha: str | None = None) -> dict:
    data = path.read_bytes()
    result = {'path': str(path), 'bytes': len(data), 'sha256': sha(data)}
    if expected_sha is not None:
        assert result['sha256'] == expected_sha, (str(path), result['sha256'])
    return result


def load_json(path: Path, expected_sha: str | None = None):
    record = file_record(path, expected_sha)
    return json.loads(path.read_bytes()), record


def header_imports(raw: bytes) -> list[str]:
    """Read import commands after removing nested Lean comments."""
    s = raw.decode('utf-8')
    clean = []
    i = 0
    depth = 0
    while i < len(s):
        if depth:
            if s.startswith('/-', i):
                depth += 1
                i += 2
            elif s.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                if s[i] == '\n':
                    clean.append('\n')
                i += 1
        elif s.startswith('/-', i):
            depth = 1
            clean.append(' ')
            i += 2
        elif s.startswith('--', i):
            end = s.find('\n', i)
            i = len(s) if end == -1 else end
        else:
            clean.append(s[i])
            i += 1
    assert depth == 0, 'Unclosed Lean block comment'
    imports = []
    for line in ''.join(clean).splitlines():
        line = line.strip()
        if not line or line == 'prelude':
            continue
        match = re.fullmatch(r'import\s+(.+)', line)
        if match is None:
            break
        names = match.group(1).split()
        assert all(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*', name) for name in names), line
        imports.extend(names)
    assert len(imports) == len(set(imports)), imports
    return imports


def keyed_imports(manifest: dict) -> dict:
    rows = manifest['imports']
    result = {row['module']: row for row in rows}
    assert len(result) == len(rows)
    return result


def identity(row: dict):
    return row['source_sha256'], row['object_sha256'], sorted(row['imports'])


def write_json(name: str, value: dict) -> dict:
    path = OUT / name
    data = (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + '\n').encode()
    path.write_bytes(data)
    return {'path': str(path), 'bytes': len(data), 'sha256': sha(data)}


def main():
    physical_review, physical_review_pin = load_json(
        ROOT / 'evidence/future5_preparation/reviews/physical_consumer_review.json',
        'c273f061d0aafbfbabd71a2ba405ce433753549dc3f4573c236c47007043f2f2')
    forced_review, forced_review_pin = load_json(
        ROOT / 'evidence/future5_preparation/reviews/forced_prefix_inlet_review.json',
        '87f752691ff5149e2473a415fe69db487c2993227e6fc05fc907a6c6a3648f6f')
    assert physical_review['status'] == forced_review['status'] == 'SOURCE_ONLY_PASS'
    assert forced_review['reused_accepted_closure_review']['sha256'] == physical_review_pin['sha256']
    closure = {r['module']: r for r in physical_review['dependency_closure']['accepted_project_sources']}
    assert len(closure) == 112
    depth2, depth2_pin = load_json(ROOT / 'evidence/depth2_gate/input_manifest.json',
        '7f73221a440ce6acc167128f42be237921adb4203dd35fb97182a25fcbd964fa')
    repair, repair_pin = load_json(ROOT / 'evidence/depth2_repair_gate/input_manifest.json',
        '8833fb8acec4d3c8e6a69eba11c66fe685e094d5b796ae1131f7122adc9e13da')
    v2, v2_pin = load_json(Path('/tmp/p196-r24-repair-hosted-recovery/reference/input_manifest.json'),
        '4b7c3a33f23e460054ce195ee96cb0b8165374accec1b1baa2014d1a5c34436b')
    depth2_rows, repair_rows, v2_rows = map(keyed_imports, (depth2, repair, v2))
    assert len(depth2_rows) == len(repair_rows) == 103 and len(v2_rows) == 155
    assert depth2_rows.keys() == repair_rows.keys()
    assert all(identity(depth2_rows[m]) == identity(repair_rows[m]) for m in depth2_rows)
    assert all(identity(depth2_rows[m]) == identity(v2_rows[m]) for m in depth2_rows.keys() & v2_rows.keys())
    bindings = {m: depth2_rows.get(m, v2_rows.get(m)) for m in closure}
    assert all(bindings.values())
    assert all(r['source_sha256'] == bindings[m]['source_sha256'] for m, r in closure.items())
    assert set(depth2_rows) <= set(closure)
    prefix_only = sorted(set(closure) - depth2_rows.keys())
    additional13 = sorted(set(closure) - v2_rows.keys())
    assert len(prefix_only) == 9 and len(additional13) == 13

    old_depth_locators, old_depth_locators_pin = load_json(
        RECOVERY / 'original_failure/hosted-packet/input_byte_locators.json',
        '2a083f0a65484db3b77a44a342c6eb3f315d5389aaf2ae739b01ab41d364f8a3')
    old_v2_locators, old_v2_locators_pin = load_json(
        Path('/tmp/p196-r24-repair-hosted-recovery/original/input_byte_locators.json'),
        'fb2f91a980c4bfeeef4ad82849d9250800075d0d4bf9aca7cb5f3c6720708b2a')
    depth_provider_rows = {(r['module'], r['role']): r for r in old_depth_locators['required_overlay_files']}
    v2_provider_rows = {(r['module'], r['role']): r for r in old_v2_locators['required_overlay_files']}
    host_manifest, host_manifest_pin = load_json(RECOVERY / 'original_failure/hosted-packet/host_manifest.json')
    recorded_carrier = next(r for r in host_manifest['repository_carriers'] if r['path'] == ADDITIONAL_PATH)
    assert recorded_carrier['commit'] == ADDITIONAL_COMMIT
    assert recorded_carrier['sha256'] == ARCHIVE_PINS['additional13']['sha256']
    assert recorded_carrier['bytes'] == ARCHIVE_PINS['additional13']['bytes']

    archives = {}
    archive_receipts = {}
    for key, pin in ARCHIVE_PINS.items():
        record = file_record(Path(pin['path']), pin['sha256'])
        assert record['bytes'] == pin['bytes']
        archives[key] = zipfile.ZipFile(pin['path'])
        names = archives[key].namelist()
        assert len(names) == len(set(names)), ('Duplicate archive member', key)
        archive_receipts[key] = {**pin, 'member_count': len(names),
            'current_local_archive_bytes_verified': True,
            'remote_availability_checked_this_inventory': False}

    member_index = {}
    def read_member(key, member, expected_sha=None, expected_size=None):
        z = archives[key]
        assert not member.startswith('/') and '..' not in Path(member).parts
        info = z.getinfo(member)
        assert not info.is_dir()
        assert stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)
        raw = z.read(info)
        record = {'archive_key': key, 'archive_member': member,
            'bytes': len(raw), 'sha256': sha(raw)}
        if expected_sha is not None:
            assert record['sha256'] == expected_sha, record
        if expected_size is not None:
            assert len(raw) == expected_size, record
        member_index[(key, member)] = record
        return raw

    rows = []
    source_bytes = {}
    pair_rows = []
    for module in sorted(closure):
        pair = bindings[module]
        provider_rows = depth_provider_rows if module in additional13 else v2_provider_rows
        key = 'additional13' if module in additional13 else 'e8'
        pair_out = {
            'module': module,
            'source_sha256': pair['source_sha256'],
            'object_sha256': pair['object_sha256'],
            'historical_review_source_path': closure[module]['source'],
            'accepted_binding_manifests': [],
            'provider_archive_key': key,
        }
        if module in depth2_rows:
            pair_out['accepted_binding_manifests'].extend([depth2_pin['sha256'], repair_pin['sha256']])
        if module in v2_rows:
            pair_out['accepted_binding_manifests'].append(v2_pin['sha256'])
        for role, extension in [('source', '.lean'), ('object', '.olean')]:
            old = provider_rows[(module, role)]
            assert old['expected_sha256'] == pair[role + '_sha256']
            locator = copy.deepcopy(old['locator'])
            assert locator['repository'] == 'taco-jpg/p196-algorithm'
            assert len(locator['archive_member_chain']) == 1
            if key == 'e8':
                assert locator['provider'] == 'github_actions_artifact'
                assert locator['artifact_id'] == 17787307302 and locator['run_id'] == 51633133342
            else:
                assert locator['provider'] == 'github_repository'
                assert locator['commit'] == ADDITIONAL_COMMIT and locator['path'] == ADDITIONAL_PATH
            member = locator['archive_member_chain'][0]
            raw = read_member(key, member, old['expected_sha256'], old['expected_bytes'])
            pair_out[role + '_bytes'] = len(raw)
            relative = module.replace('.', '/') + extension
            rows.append({
                'module': module, 'role': role,
                'destination': str(OVERLAY / relative),
                'expected_sha256': old['expected_sha256'], 'expected_bytes': len(raw),
                'locator': locator,
                'verification_archive_key': key,
                'provider_bytes_read_and_hash_verified': True,
            })
            if role == 'source':
                source_bytes[module] = raw
        imports = header_imports(source_bytes[module])
        assert sorted(imports) == sorted(pair['imports']), (module, imports, pair['imports'])
        pair_out['imports'] = imports
        pair_rows.append(pair_out)
    assert len(rows) == 224
    assert len({r['destination'] for r in rows}) == 224
    assert PENDING_MODULE not in {r['module'] for r in rows}
    assert collections.Counter(r['verification_archive_key'] for r in rows) == {'e8': 198, 'additional13': 26}

    consumers = []
    for module, review, review_pin in [
        ('P196.NeutralNineCap.EightBulkWidthTwoPhysicalReturnExclusion', physical_review, physical_review_pin),
        ('P196.NeutralNineCap.EightBulkForcedPrefixInletMismatch', forced_review, forced_review_pin),
    ]:
        path = ROOT / 'evidence/future5_preparation/sources' / (module.replace('.', '/') + '.lean.txt')
        pin = file_record(path, review['source']['sha256'])
        assert pin['bytes'] == review['source']['bytes']
        imports = header_imports(path.read_bytes())
        assert imports == [PENDING_MODULE, 'P196.NeutralNineCap.EightBulkPrefixReturn']
        consumers.append({'module': module, **pin, 'imports': imports,
            'reused_source_review': review_pin, 'endpoints': review['endpoints'],
            'source_review_repeated': False})
    assert sum(len(c['endpoints']) for c in consumers) == 5

    old_pending_path = ROOT / 'evidence/depth2_gate/source/P196/NeutralNineCap/EightBulkWidthTwoActualInletPathExclusion.lean'
    old_pending_pin = file_record(old_pending_path,
        '703ea3e02342a4e087a239ea399114dbd6af7e37f710334a549b8a980fd45d7f')
    assert old_pending_pin['bytes'] == 23322
    pending_path = ROOT / 'completewidth/depth2_saved_filter/revisions/compile_repair001/P196/NeutralNineCap/EightBulkWidthTwoActualInletPathExclusion.lean'
    pending_pin = file_record(pending_path,
        'a364df36d5624385ee542891e31d23abcf78b92676ac9005672fded40c7ca72d')
    assert pending_pin['bytes'] == 23326
    pending_imports = header_imports(pending_path.read_bytes())
    assert pending_imports == header_imports(old_pending_path.read_bytes())
    assert pending_imports == ['P196.NeutralNineCap.EightBulkBaseDomainCache']
    pending_review, pending_review_pin = load_json(
        ROOT / 'completewidth/depth2_saved_filter/revisions/compile_repair001/root_source_repair_review.json',
        'a919aa98d555917589e216dc0799e10fb8124c25a3c7aedc1beb141ed67c4dc8')
    assert pending_review['status'] == 'PASS_SOURCE_REPAIR_REVIEW_NATIVE_PENDING'
    assert repair['target']['source_sha256'] == pending_pin['sha256']
    assert repair['target']['module'] == PENDING_MODULE
    assert len(repair['target']['endpoints']) == 31
    pending = {
        'module': PENDING_MODULE,
        'status': 'PENDING_ACTUAL_ACCEPTANCE_NOT_AN_ACCEPTED_INPUT',
        'historical_consumer_review_source': old_pending_pin,
        'current_source_candidate': pending_pin,
        'imports': pending_imports,
        'repair_source_review': pending_review_pin,
        'repair_gate_input_manifest': repair_pin,
        'declared_endpoint_count': 31,
        'compile_printed_endpoint_count': len(repair['target']['compile_endpoints']),
        'future_accepted_dependency_ordinal': 113,
        'object_admitted': False,
        'object_sha256': None,
        'object_locator': None,
        'acceptance_receipt': None,
        'requires_actual_source_object_acceptance_before_inclusion': True,
        'continuation_v2_module_is_not_this_dependency': True,
    }

    graph = {p['module']: p['imports'] for p in pair_rows}
    graph[PENDING_MODULE] = pending_imports
    reached = set()
    active = set()
    topological = []
    runtime_imports = set()
    def visit(module):
        if not module.startswith('P196.'):
            runtime_imports.add(module)
            return
        assert module in graph, ('Unresolved project dependency', module)
        assert module not in active, ('Cyclic project dependency', module)
        if module in reached:
            return
        active.add(module)
        for imported in graph[module]:
            visit(imported)
        active.remove(module)
        reached.add(module)
        topological.append(module)
    for consumer in consumers:
        for imported in consumer['imports']:
            visit(imported)
    assert reached - {PENDING_MODULE} == set(closure)
    assert len(reached) == 113
    assert all(not m.startswith('Mathlib') for m in runtime_imports)

    dependencies, dependencies_pin = load_json(ROOT / 'evidence/depth2_gate/dependencies.json',
        'ebe01e91c4107aaa298851125739e17de2467544b9bc027f0d61a2f79576cb99')
    evidence_rows = []
    for name, pin_key in [('modules.json', 'module_manifest'), ('intake.json', 'intake_manifest')]:
        expected = dependencies[pin_key]
        raw = read_member('additional13', name, expected['sha256'], expected['bytes'])
        evidence_rows.append({**member_index[('additional13', name)], 'binding': pin_key})
    receipts = []
    for module, expected in sorted(dependencies['additional_original_receipts'].items()):
        prefix = 'receipts/' + module.replace('.', '_') + '/'
        raw = read_member('additional13', prefix + 'target.json', expected['sha256'])
        receipt = json.loads(raw)
        assert receipt['status'] == 'passed'
        assert receipt['module'] == module
        assert receipt['source_sha256'] == bindings[module]['source_sha256']
        assert receipt['object_sha256'] == bindings[module]['object_sha256']
        assert receipt['axioms'] == expected['axioms']
        stages = {}
        for stage in ['build', 'replay', 'endpoint_audit']:
            stage_expected = expected['stages'][stage]
            member = prefix + stage + '.log'
            read_member('additional13', member, stage_expected['sha256'], stage_expected['bytes'])
            actual_stage = receipt[stage]
            assert actual_stage['status'] == 'passed' and actual_stage['exit_code'] == 0
            assert actual_stage['log_sha256'] == stage_expected['sha256']
            stages[stage] = {**member_index[('additional13', member)],
                'historical_status': actual_stage['status'], 'historical_exit_code': actual_stage['exit_code']}
        receipts.append({'module': module, 'receipt': member_index[('additional13', prefix + 'target.json')],
            'historical_status': receipt['status'], 'source_sha256': receipt['source_sha256'],
            'object_sha256': receipt['object_sha256'], 'stages': stages,
            'new_execution_performed': False})
    assert len(receipts) == 4
    assert len([r for r in member_index.values() if r['archive_key'] == 'additional13']) == 44

    constraints = {
        'native_processes_launched': 0, 'accepted_proofs_rebuilt': 0,
        'accepted_proofs_replayed': 0, 'github_calls': 0,
        'runtime_files_read_or_modified_by_this_helper': 0,
        'archives_downloaded': 0, 'archives_created': 0,
        'source_or_controller_files_modified': 0, 'overlay_files_materialized': 0,
        'refs_or_jobs_created': 0, 'new_proof_credit': 0,
    }
    inventory = {
        'schema': 'p196.future5.accepted112.inventory.v1',
        'status': 'SOURCE_ONLY_PREPARATION_ACCEPTED_BYTES_VERIFIED_CERTIFICATE_PENDING',
        'accepted_pair_count': 112, 'accepted_file_count': 224,
        'consumer_module_count': 2, 'consumer_endpoint_count': 5,
        'consumer_sources': consumers, 'pending_dependency': pending,
        'reused_reviewed_closure': physical_review_pin,
        'accepted_binding_manifests': [depth2_pin, repair_pin, v2_pin],
        'closure_matches_reviewed_112_modules': True,
        'old_depth2_and_repair_accepted_import_identities_equal': True,
        'overlapping_v2_and_depth2_import_identities_equal': True,
        'all_112_source_import_headers_match_pinned_manifests': True,
        'calculated_project_dependency_count_including_pending': 113,
        'runtime_imports': sorted(runtime_imports),
        'accepted_topological_order': [m for m in topological if m != PENDING_MODULE],
        'nine_prefix_return_dependencies_beyond_depth2_closure': prefix_only,
        'thirteen_pairs_supplied_by_existing_repository_archive': additional13,
        'imports': pair_rows, 'constraints': constraints,
    }
    locators = {
        'schema': 'p196.future5.accepted112.byte-locators.v1',
        'status': 'PREPARATION_ONLY_NO_OVERLAY_MATERIALIZED',
        'pair_count': 112, 'file_count': 224,
        'planned_overlay_root': str(OVERLAY),
        'current_provider_bytes_verified': True,
        'current_destination_files_verified': False,
        'destination_files_materialized': False,
        'remote_availability_checked': False,
        'allowed_artifact_ids': [17787307302],
        'allowed_repository_commits': [ADDITIONAL_COMMIT],
        'partition': {'existing_e8_pairs': 99, 'existing_e8_files': 198,
            'additional13_pairs': 13, 'additional13_files': 26, 'suffix_files_required': 0},
        'local_archives_indexed': archive_receipts,
        'reused_provider_map_pins': [old_depth_locators_pin, old_v2_locators_pin],
        'additional13_recorded_carrier_manifest': host_manifest_pin,
        'pending_certificate_included': False,
        'required_overlay_files': rows, 'constraints': constraints,
    }
    historical_evidence = {
        'schema': 'p196.future5.additional13.historical-evidence.v1',
        'status': 'EXISTING_BYTES_MATCH_PINNED_HISTORICAL_ACCEPTANCE_RECORDS',
        'source_manifest': dependencies_pin,
        'archive': archive_receipts['additional13'],
        'metadata_members': evidence_rows, 'four_original_target_receipts': receipts,
        'archive_member_index': [v for k, v in sorted(member_index.items()) if k[0] == 'additional13'],
        'constraints': constraints,
    }
    OUT.mkdir(parents=True, exist_ok=True)
    products = [
        write_json('accepted_input_manifest.json', inventory),
        write_json('input_byte_locators.json', locators),
        write_json('additional13_acceptance_evidence.json', historical_evidence),
    ]
    validation = {
        'schema': 'p196.future5.accepted112.validation.v1',
        'status': 'PASS_SOURCE_ONLY_BYTE_AND_CLOSURE_INVENTORY',
        'accepted_pairs': 112, 'accepted_source_files': 112, 'accepted_object_files': 112,
        'all_224_existing_archive_member_bytes_matched': True,
        'all_112_source_import_headers_matched': True,
        'reviewed_closure_and_actual_import_closure_equal': True,
        'two_consumers_and_five_endpoints_preserved': True,
        'physical_review_sha256': physical_review_pin['sha256'],
        'forced_review_sha256': forced_review_pin['sha256'],
        'pending_certificate_module': PENDING_MODULE,
        'pending_certificate_source_sha256': pending_pin['sha256'],
        'pending_certificate_admitted': False,
        'unresolved_accepted_byte_locators': [],
        'products': products, 'helper': file_record(Path(__file__)),
        'constraints': constraints,
    }
    products.append(write_json('closure_validation.json', validation))
    for z in archives.values():
        z.close()
    print(json.dumps({'status': validation['status'], 'accepted_pairs': 112,
        'verified_files': 224, 'provider_pairs': {'e8': 99, 'additional13': 13},
        'pending_certificate': pending_pin, 'products': products}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
