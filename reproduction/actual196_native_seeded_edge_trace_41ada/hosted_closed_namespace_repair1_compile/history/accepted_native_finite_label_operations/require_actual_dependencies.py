#!/usr/bin/env python3
"""Bind accepted PoolTransport evidence and the unchanged finite-label source before restoration."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/41adaf5a294f')
MODULE = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement'
POOL = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport'
SOURCE = 'd4fc9273b4193451e5aa65655e07a505766e4288cfc525ad03a8689fcb548832'
API = 'be723b885aad98489227e823fa35af2630032c432b3452cd12bcb5aaf8129263'
FULL = '6ad93cc0fef5b3822ae3739b9140129dd70e8462a421d897dcd2a3052f856997'
OLD_PLAN = 'b88adcc8f21f233fc1cad4e892068e0a7c5d2e2e71e8d5301712224bc342c19b'
OLD_GUARD = '6d2e7277f7428a711c8f91e4f27df0aa989a810648e02d1b2e46ce51ef42dec0'
OLD_COORDINATOR = 'f1c1cb9fc47c8446e2f666410c61f4b3741b1105d3da22aeb145c2b9c6307306'

def need(value, message):
    if not value:
        raise RuntimeError(message)

def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def relative(name):
    path = Path(name)
    need(type(name) is str and path.parts and not path.is_absolute() and
         '..' not in path.parts and '\\' not in name and path.as_posix() == name,
         'Canonical owned source evidence path')
    return path

def read(package, name, pin, size=None):
    path = package / relative(name)
    need(path.is_file() and not path.is_symlink(), 'Regular source evidence')
    need(size is None or path.stat().st_size == size, 'Exact evidence size')
    need(sha(path) == pin, 'Exact source evidence digest')
    return json.loads(path.read_bytes())

def module_from(path, name, pin):
    need(path.is_file() and not path.is_symlink() and sha(path) == pin,
         'Exact inherited metadata guard source')
    spec = importlib.util.spec_from_file_location(name, path)
    need(spec is not None and spec.loader is not None, 'Metadata guard loader')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def require_dependencies(package, plan):
    need(plan['module'] == MODULE and plan['source_sha256'] == SOURCE and plan['source_bytes'] == 9623 and
         plan['accepted_dependencies'] == plan['required_dependencies'] == 33 and
         plan['target_closure'] == 34 and plan['pending_full_dependencies'] == 0 and
         plan['source_api_review_pending'] is False and plan['pool_full_acceptance_pending'] is False,
         'All 33 current imports and source/API must be accepted')
    donor = package / 'reference/accepted_pool_compile'
    original = read(donor, 'plan.json', OLD_PLAN)
    old_coordinator = module_from(donor / 'run_first_compile.py',
                                  'accepted_pool_compile_data_selectors', OLD_COORDINATOR)
    lookup = old_coordinator.require_lookup_full(donor, original)
    need(lookup['status'] == 'PASS_GENUINE_LOOKUP_FULL_SAME_OBJECT_GATE' and
         lookup['old_import_compiles'] == lookup['old_proof_replays'] == 0,
         'Inherited genuine Lookup FULL remains bound')
    old_guard = module_from(donor / 'require_actual_dependencies.py',
                            'accepted_pool_compile_dependencies', OLD_GUARD)
    inherited = old_guard.require_dependencies(donor, original)
    need(inherited['status'] == 'PASS_EXACT_ACCEPTED_LOOKUP_FULL_IMPORT_BINDING' and
         inherited['accepted_dependency_modules'] == 32 and inherited['complete_target_closure'] == 33 and
         inherited['protected_paths'] == 86 and inherited['distinct_payloads'] == 85 and
         inherited['compiler_calls'] == inherited['checker_calls'] == inherited['restoration_calls'] ==
         inherited['old_import_compiles'] == inherited['old_proof_replays'] == 0,
         'The exact accepted 32-pair donor metadata remains intact')
    full = read(package, 'reference/pool_full_acceptance.json', FULL, 6697)
    need(full['schema'] == 'p196.root.native_lookup_pool_transport.original_full_acceptance.v1' and
         full['status'] == 'PASS_NATIVE_LOOKUP_POOL_TRANSPORT_ORIGINAL_FULL_ACCEPTANCE' and
         full['root_full_adoption'] is True and full['module'] == POOL and
         full['source'] == {"git_blob":"32884fc9115771c4785d0ca0ecc64678369396e0","sha256":"bbc2646384a63fa6433809b657691551a3b56ae4129c95e294178b0d5dc59959","bytes":6763} and
         full['object'] == {"git_blob":"30f29d6fb2fec250dbd48f5a78946305536ccbc7","sha256":"4a02d14ad7d4ba74058727fc88ee9137b5ff53bdeb6bfbf97da23bd03689e4f4","bytes":241712} and
         full['accepted_imports'] == 32 and full['total_closure'] == 33 and
         full['official_kernel_returncode'] == full['imported_axiom_returncode'] == 0 and
         full['actual_intake_closed']['log_requests'] == full['actual_intake_closed']['decoder_invocations'] == 1 and
         full['actual_intake_closed']['artifact_reads'] == 0 and
         full['source_commit'] == 'fc27e0512d87868278a9c71c9e7e983b637a3177' and
         full['run_id'] == 52005736406 and full['job_id'] == 160796161820 and full['attempt'] == 1,
         'Genuine accepted PoolTransport same-object FULL evidence')
    need(full['ordered_endpoints'] == original['endpoints'] and
         set(full['ordered_axioms']) == set(original['endpoints']) and
         all(set(values) <= {'propext', 'Classical.choice', 'Quot.sound'}
             for values in full['ordered_axioms'].values()),
         'Exact accepted PoolTransport endpoint scope')
    api = read(package, 'compile_source/independent_source_API_review.json', API, 3928)
    need(api['status'] == 'PASS_NATIVE_FINITE_LABEL_AGREEMENT_SOURCE_API' and
         api['reviewed_commit'] == '1ab274bd6b8995ce3f7776934eaee4c72f20d536' and api['module'] == MODULE and
         api['source_sha256'] == SOURCE and api['source_bytes'] == 9623 and
         api['source_git_blob'] == '032ddde338027fcf11298b26cd98f67d0b8621d0' and
         api['endpoint_count'] == 2 and api['endpoints'] == plan['endpoints'] and
         api['accepted_dependency_modules'] == api['accepted_import_module_count'] == 33 and
         api['pending_dependency_modules'] == 0 and
         api['complete_target_closure'] == api['prospective_total_module_closure'] == 34 and
         api['direct_p196_imports'] == [POOL] and
         api['source_only'] is True and api['execution_authorized'] is False and
         api['target_compiled'] is False,
         'Exact accepted unchanged finite-label mathematical source/API')
    inventory = read(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    old_inventory = read(donor, 'compile_source/harness/import_inventory.json', original['inventory_sha256'])
    need(inventory['module'] == MODULE and inventory['direct_p196_imports'] == [POOL] and
         inventory['direct_standard_imports'] == ['Init.Data.List.OfFn'] and
         inventory['accepted_dependency_modules'] == inventory['required_dependency_modules'] == 33 and
         inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == 34,
         'Exact 33-import current inventory')
    by_name = {row['module']: row for row in inventory['modules']}
    old_by_name = {row['module']: row for row in old_inventory['modules']}
    need(len(by_name) == len(inventory['modules']) == 33 and len(old_by_name) == 32 and
         set(by_name) == set(old_by_name) | {POOL} and
         all(by_name[name] == row for name, row in old_by_name.items()),
         'All 32 historical dependency rows are byte-value unchanged')
    own = by_name[POOL]
    need(own['source_sha256'] == full['source']['sha256'] and own['source_bytes'] == full['source']['bytes'] and
         own['object_sha256'] == full['object']['sha256'] and own['object_bytes'] == full['object']['bytes'] and
         own['direct_p196_imports'] == old_inventory['direct_p196_imports'],
         'The sole added pair is the accepted PoolTransport module')
    pins = dict(inherited['accepted_module_pins'])
    need(POOL not in pins, 'No duplicate imported target')
    pins[POOL] = {'source': full['source']['sha256'], 'object': full['object']['sha256']}
    expected_imports = []
    for name, row in by_name.items():
        need(pins[name] == {'source': row['source_sha256'], 'object': row['object_sha256']},
             'Actual accepted pair pin')
        for kind, extension in [('source', '.lean'), ('object', '.olean')]:
            expected_path = 'anchored_successor_normalization/native/lean/' + name.replace('.', '/') + extension
            need(row[kind] == expected_path, 'Canonical physical import path')
            expected_imports.append({'path': str(ROOT / expected_path),
                                     'sha256': row[kind + '_sha256'], 'bytes': row[kind + '_bytes']})
    expected_imports.sort(key=lambda row: row['path'])
    accepted = read(package, 'accepted_imports.json', plan['accepted_import_receipt_sha256'])
    need(accepted['schema'] == 'p196-native-finite-label-agreement-accepted-imports-v1' and
         accepted['status'] == 'FROZEN_33_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS' and
         accepted['accepted_dependency_modules'] == accepted['required_dependency_modules'] == 33 and
         accepted['pending_full_dependency_modules'] == 0 and accepted['target_closure_modules'] == 34 and
         len(expected_imports) == 66 and accepted['protected_files'] == expected_imports,
         'Exactly 66 accepted source/object physical paths')
    old_requirements = read(donor, 'requirements.json', original['requirements_sha256'])
    requirements = read(package, 'requirements.json', plan['requirements_sha256'])
    additions = read(package, 'restoration_additions.json', plan['restoration_additions_sha256'])
    need(requirements['schema'] == 'p196-native-finite-label-agreement-restoration-requirements-v1' and
         requirements['status'] == 'BOUND_EXACT_ACCEPTED_IMPORTS' and
         requirements['accepted_dependencies'] == requirements['required_dependencies'] == 33 and
         requirements['pending_full_dependencies'] == 0 and requirements['target_closure'] == 34 and
         requirements['source_api_review_pending'] is False and requirements['pool_full_acceptance_pending'] is False and
         requirements['artifacts'] == old_requirements['artifacts'] and
         requirements['runtime'] == old_requirements['runtime'],
         'Unchanged artifact/runtime identities and genuinely accepted current scope')
    old_paths = {row['path']: row for row in old_requirements['destinations']}
    paths = {row['path']: row for row in requirements['destinations']}
    need(len(old_paths) == 86 and len(paths) == len(requirements['destinations']) == 94 and
         all(paths.get(path) == row for path, row in old_paths.items()) and
         all(requirements['contents'].get(key) == value for key, value in old_requirements['contents'].items()),
         'All 86 previous paths and 85 payload locators remain exactly unchanged')
    new_rows = {row['destination']: row['row'] for row in additions['additions']}
    need(len(new_rows) == len(additions['additions']) == 8 and set(new_rows).isdisjoint(old_paths) and
         paths == dict(old_paths, **new_rows) and requirements['required_paths'] == 94 and
         len(requirements['contents']) == requirements['distinct_payloads'] == 93,
         'Exactly eight explicit additive evidence and accepted-pair inputs')
    for entry in additions['additions']:
        row = entry['row']
        need(row['path'] == entry['destination'] and row['content_key'] == row['sha256'] and
             requirements['contents'][row['content_key']] == entry['content'],
             'Each new payload locator is explicitly frozen')
    inputs = read(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    expected_files = [{'path': row['path'], 'sha256': row['sha256'], 'bytes': row['bytes']}
                      for row in sorted(paths.values(), key=lambda row: row['path'])]
    need(inputs['schema'] == 'p196-native-finite-label-agreement-execution-inputs-v1' and
         inputs['status'] == 'FROZEN_FULL_IMPORTS_AND_SAME_LABEL_SOURCE' and
         inputs['module'] == MODULE and inputs['source_sha256'] == SOURCE and inputs['source_bytes'] == 9623 and
         inputs['dependency_count'] == 33 and inputs['complete_closure_count'] == 34 and
         inputs['protected_files'] == expected_files and
         plan['protected_paths'] == len(expected_files) == 94,
         'Exact new compile protection map includes all original evidence')
    for row in expected_imports:
        need(paths.get(row['path']) is not None and
             {key: paths[row['path']][key] for key in ('path', 'sha256', 'bytes')} == row,
             'Every current import is protected')
    index = read(package, 'checkout_payload_index.json', plan['checkout_payload_index_sha256'])
    old_index = read(donor, 'checkout_payload_index.json', original['checkout_payload_index_sha256'])
    entries = {row['sha256']: row for row in index['entries']}
    needed = {}
    for content in requirements['contents'].values():
        candidate = content if content['kind'] == 'git_blob' else content.get('carrier')
        if candidate is not None:
            need(candidate['kind'] == 'git_blob' and candidate['repository'] == 'taco-jpg/p196-algorithm',
                 'Same-repository immutable checkout only')
            pin = {'bytes': candidate['bytes'], 'git_blob': candidate['blob'], 'sha256': candidate['sha256']}
            need(pin['sha256'] not in needed or needed[pin['sha256']] == pin, 'Consistent payload alias')
            needed[pin['sha256']] = pin
    need(entries == needed and len(entries) == len(index['entries']) == plan['checkout_payload_count'] == 63 and
         all(entries.get(row['sha256']) == row for row in old_index['entries']) and
         index['git_tree'] == plan['checkout_payload_tree'] and
         index['origin_requirements']['sha256'] == plan['requirements_sha256'],
         'All 55 previous checkout records plus exact current additions')
    return {'schema': 'p196-native-finite-label-actual-dependency-readback-v1',
            'status': 'PASS_EXACT_ACCEPTED_POOL_FULL_FINITE_LABEL_IMPORT_BINDING',
            'accepted_dependency_modules': 33, 'complete_target_closure': 34,
            'protected_paths': 94, 'distinct_payloads': 93, 'accepted_module_pins': pins,
            'source_api_review_sha256': API, 'pool_full_acceptance_sha256': FULL,
            'old_import_compiles': 0, 'old_proof_replays': 0, 'compiler_calls': 0,
            'checker_calls': 0, 'restoration_calls': 0, 'native_enablement': False}
