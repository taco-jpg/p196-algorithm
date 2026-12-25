#!/usr/bin/env python3
"""Derive the distinct same-size inactive-tail constructor from frozen original36.

Only exact source bytes and previously completed receipts are read. This program
does not import an adapter, proof guard, native runtime, or constructor.
"""
from pathlib import Path
import argparse
import ast
import copy
import hashlib
import json
import pprint

HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
PARENT = WORK / 'first36_reachable_constructor/packet'
SOURCE = PARENT / 'source/dfa196_search'
ADAPTER = HERE.parent / 'inactive_tail_adapter.py'
CONTROLS = HERE.parent / 'controls/result.json'
PREDECESSOR = WORK / 'first36_reachable_constructor/terminal_intake/run_51697895953/original_terminal_readback.json'
ORDER = 'anchor20-symbol19-slot11-inactive-tail-reset-start0'
ADAPTER_SHA = 'd07ccce00a604868d498fed1dcb8329560d6a81189b1b4405cb7943a64ba6db9'
CONTROLS_SHA = 'ca5738384612861ff0c0068ff9a28c3597adaa8513c4aa1717d764629f150739'
PREDECESSOR_SHA = '76f0c8ce22bc674bd188ceac920e2dd8420f98a677d49ba80cb72a84de0d085f'
PREDECESSOR_COMMIT = 'a91570104cb3329ddc9214723996f745bd10fc13'
PINS = {
    'run_actual196_direct36.py': 'd5e81bbe056139ad9c8ceee365eff4ba6a934be83463fb817a870476685a4050',
    'direct36_records.py': '9c7f0be5e3ab6323f7a6e1c5331c50f4bbdfc6ca996bd2e88b062122afce3e3f',
    'prefix_exclusion_direct36.py': '39621b5523dd29bc66169fcb3074bfd4797cb87d4722efa552ef76a0af6fd1db',
    'direct36_binding.json': '1fd6bc81707e82eb202a040df93dbfc97af092d240486f32d39a01c17e1ee904',
}
IMMUTABLE_LINEAGE = (
    'samples', 'cache', 'recovery_receipt', 'final_logical_query_sha256',
    'last_committed_query_sha256', 'evidence_counts', 'completed_refinements',
    'unapplied_legacy_delta', 'native_search_state_reused',
)
INHERITED_PROOFS = ('incoming_profile_gate', 'anchored_successor_gate',
                    'anchored_successor_order', 'reachable_cutoff_gate', 'reachable_cutoff_order')

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def encode(value):
    return (json.dumps(value, indent=2) + '\n').encode()

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)

def frozen(name):
    raw = (SOURCE / name).read_bytes()
    need(sha(raw) == PINS[name], 'Original36 source differs: ' + name)
    return raw.decode()

def retain(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    need(not path.exists() or path.read_bytes() == raw, 'Different existing file: ' + str(path))
    if not path.exists():
        path.write_bytes(raw)

def edit(text, before, after, log, label, count=1):
    actual = text.count(before)
    need(actual > 0 and (count is None or count == actual), 'Forward edit differs: ' + label)
    log.append({'label': label, 'before': before, 'after': after, 'occurrences': actual})
    return text.replace(before, after)

def exact_inverse(original, current, edits):
    for row in reversed(edits):
        need(current.count(row['after']) == row['occurrences'], 'Ambiguous inverse: ' + row['label'])
        current = current.replace(row['after'], row['before'])
    need(current == original, 'Exact source inverse failed')

def function_dump(source, name):
    node = next(x for x in ast.parse(source).body if isinstance(x, ast.FunctionDef) and x.name == name)
    return ast.dump(node, include_attributes=False)

def actual_inputs(pin_raw, guard, proof_readback):
    pin = json.loads(pin_raw)
    need(type(pin) is dict and pin.get('schema') == 'p196-inactive-tail-proof-pin-v1'
         and pin.get('status') == 'FULL_KERNEL_PASS'
         and type(pin.get('module_count')) is int and pin['module_count'] == 2
         and type(pin.get('endpoint_count')) is int and pin['endpoint_count'] == 19,
         'Actual accepted InactiveTail1/14 plus NativeWitness1/5 pin required')
    ast.parse(guard, filename='inactive_tail_gate.py')
    need(sha(ADAPTER.read_bytes()) == ADAPTER_SHA, 'Reviewed inactive-tail adapter changed')
    need(sha(CONTROLS.read_bytes()) == CONTROLS_SHA, 'Original sole adapter control receipt changed')
    controls = json.loads(CONTROLS.read_bytes())
    need(controls['status'] == 'PASS_NEW_ADAPTER_FUNCTIONAL_CONTROLS'
         and controls['adapter_sha256'] == ADAPTER_SHA and controls['old_controls_repeated'] == 0
         and controls['solver_calls'] == controls['native_queries'] == controls['Lean_calls'] == 0,
         'Original new-adapter controls do not match')
    rows = [x for x in controls['sizes'] if x['states'] == 36]
    need(len(rows) == 1, 'Unique previously checked N36 accounting required')
    extension = rows[0]['record']
    need(extension['order'] == ORDER and extension['clauses'] == 480
         and extension['literals'] == 960 and extension['maximum_clause_length'] == 2
         and extension['new_variables'] == 0 and extension['cutoff_interval'] == [20, 36]
         and extension['cutoff_fixed_in_advance'] is False,
         'Tail accounting or unknown cutoff differs')
    # The producer owns the actual proof-data readback; its exact bytes are frozen
    # by the caller. No proof guard is executed by this source transformation.
    need(type(proof_readback) is dict and isinstance(proof_readback.get('identity'), dict)
         and proof_readback['identity'].get('modules') == 2
         and proof_readback['identity'].get('endpoints') == 19,
         'Actual two-module nineteen-endpoint metadata readback required')
    return pin, extension

def derive(pin_raw, guard, proof_readback):
    pin, extension = actual_inputs(pin_raw, guard, proof_readback)
    original_binding = frozen('direct36_binding.json')
    old = json.loads(original_binding)
    need(old['states'] == 36 and old['completed_refinements'] == 6805,
         'Original36 state/sample cursor differs')
    prior_raw = PREDECESSOR.read_bytes()
    need(sha(prior_raw) == PREDECESSOR_SHA, 'Completed original36 intake differs')
    prior = json.loads(prior_raw)
    need(prior['status'] == 'PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS'
         and prior['outcome'] == 'UNKNOWN' and prior['run_id'] == 51697895953
         and prior['source_commit'] == 'bb2fb5349218c4476f2b090e7eac25bdb41f401b'
         and prior['terminal'] is None and prior['candidate_ready_for_existing_intake'] is False,
         'Wrong actual original36 predecessor')
    binding = copy.deepcopy(old)
    binding.update(inactive_tail_order=ORDER, inactive_tail_gate=pin,
        predecessor_construction={
            'run': prior['run_id'], 'source_commit': prior['source_commit'],
            'outcome': 'UNKNOWN', 'repeated': False, 'artifact': prior['artifact_id'],
            'artifact_sha256': prior['artifact_sha256'],
            'original_query_sha256': prior['query']['query_sha256'],
            'independent_readback_sha256': PREDECESSOR_SHA,
            'result_commit': PREDECESSOR_COMMIT,
            'independent_proof_check': 'NOT_APPLICABLE_UNKNOWN', 'new_refinements': 0,
            'native_search_state_reused': False, 'structural_predecessor_only': True,
            'preceding_constructor': old['predecessor_construction']})
    inverse = copy.deepcopy(binding)
    del inverse['inactive_tail_order']
    del inverse['inactive_tail_gate']
    inverse['predecessor_construction'] = old['predecessor_construction']
    need(encode(inverse).decode() == original_binding, 'Binding inverse is not exact original bytes')
    for key in IMMUTABLE_LINEAGE + INHERITED_PROOFS:
        need(canonical(binding[key]) == canonical(old[key]), 'Inherited binding differs: ' + key)
    files = {
        'dfa196_search/direct36_tail_binding.json': encode(binding),
        'dfa196_search/inactive_tail_adapter.py': ADAPTER.read_bytes(),
        'dfa196_search/inactive_tail_gate.py': guard,
    }
    deltas = {}
    prefix_old = frozen('prefix_exclusion_direct36.py')
    log = []
    prefix = edit(prefix_old, 'direct36_binding.json', 'direct36_tail_binding.json', log, 'owned_binding_path')
    files['dfa196_search/prefix_exclusion_direct36_tail.py'] = prefix.encode()
    deltas['prefix'] = log
    records_old = frozen('direct36_records.py')
    records = records_old
    log = []
    before = 'from reachable_cutoff_gate import check_run_gate as check_reachable_run_gate\n'
    records = edit(records, before, before +
        'from inactive_tail_gate import check_run_gate as check_inactive_run_gate\n',
        log, 'separate_actual_inactive_tail_guard')
    before = "            'Reachable-cutoff normalization declaration absent')\n"
    records = edit(records, before, before +
        "    inactive_gate = check_inactive_run_gate(rd, cfg['inactive_tail_gate'])\n"
        "    require(enc(inactive_gate) == enc(cfg['sources']['inactive_tail_lean_gate']),\n"
        "            'Saved inactive-tail proof gate differs')\n"
        "    require(cfg.get('inactive_tail_order') == '" + ORDER + "',\n"
        "            'Inactive-tail normalization declaration absent')\n",
        log, 'saved_actual_tail_proof_and_order_binding')
    before = "    proof = audit_native_proof(rd, cfg, query['query_sha256'])\n"
    records = edit(records, before,
        "    require(enc(extension.get('inactive_tail_order')) == enc(" +
        pprint.pformat(extension, sort_dicts=False, width=90) + "),\n"
        "            'Exact inactive-tail constraint block is incomplete')\n" + before,
        log, 'exact_tail_record_from_original_new_adapter_control')
    files['dfa196_search/direct36_tail_records.py'] = records.encode()
    deltas['records'] = log
    # The driver additions follow below; inherited code is kept verbatim outside
    # the declared reversible edits.
    driver_old = frozen('run_actual196_direct36.py')
    driver = driver_old
    log = []
    driver = edit(driver, 'direct36', 'direct36_tail', log, 'owned_paths', None)
    before = 'import reachable_cutoff_gate\n'
    driver = edit(driver, before, before + 'import inactive_tail_adapter\nimport inactive_tail_gate\n',
                  log, 'new_adapter_and_proof_guard_imports')
    driver = edit(driver, 'SOURCES = {\n', 'SOURCES = {\n'
        "    'inactive_tail_adapter': ('dfa196_search/inactive_tail_adapter.py', '" + ADAPTER_SHA + "'),\n"
        "    'inactive_tail_gate_guard': ('dfa196_search/inactive_tail_gate.py', '" + sha(guard) + "'),\n",
        log, 'new_source_pins')
    before = "    out['reachable_cutoff_lean_gate'] = reachable_cutoff_gate.check_gate(WORK, prefix_exclusion.BINDING['reachable_cutoff_gate'])\n"
    driver = edit(driver, before, before +
        "    out['inactive_tail_lean_gate'] = inactive_tail_gate.check_gate(WORK, prefix_exclusion.BINDING['inactive_tail_gate'])\n",
        log, 'separate_source_proof_identity')
    before = "            'Reachable-cutoff proof gate binding differs')\n"
    driver = edit(driver, before, before +
        "    require(enc(cfg['inactive_tail_gate']) == enc(prefix_exclusion.BINDING['inactive_tail_gate'])\n"
        "            and cfg.get('inactive_tail_order') == '" + ORDER + "',\n"
        "            'Inactive-tail proof gate binding differs')\n",
        log, 'separate_worker_proof_binding')
    before = "            'Reachable-cutoff row-family accounting differs')\n"
    driver = edit(driver, before, before +
        "    inactive_extension = inactive_tail_adapter.add_inactive_tail_canonicalization(learner, reachable_extension)\n"
        "    require(inactive_extension['clauses'] == 480\n"
        "            and inactive_extension['new_variables'] == 0\n"
        "            and inactive_extension['literals'] == 960\n"
        "            and inactive_extension['maximum_clause_length'] == 2,\n"
        "            'Inactive-tail row-family accounting differs')\n",
        log, 'tail_block_after_unchanged_reachable_ordering')
    before = '        reachable_cutoff_order=reachable_extension,\n'
    driver = edit(driver, before, before + '        inactive_tail_order=inactive_extension,\n',
                  log, 'save_exact_tail_encoding_record')
    before = "            reachable_cutoff_order='anchor20-symbol19-reachable-prefix-first-occurrence',\n"
    driver = edit(driver, before, before +
        "            inactive_tail_gate=prefix_exclusion.BINDING['inactive_tail_gate'],\n"
        "            inactive_tail_order='" + ORDER + "',\n",
        log, 'bind_actual_tail_proof_and_order_in_config')
    before = "        reachable_cutoff_gate.copy_gate_receipts(WORK, rd, cfg['reachable_cutoff_gate'])\n"
    driver = edit(driver, before, before +
        "        inactive_tail_gate.copy_gate_receipts(WORK, rd, cfg['inactive_tail_gate'])\n",
        log, 'copy_actual_tail_evidence_before_worker')
    for old_pin, new_pin, label in [
        (PINS['prefix_exclusion_direct36.py'], sha(prefix.encode()), 'prefix_source_pin'),
        (PINS['direct36_records.py'], sha(records.encode()), 'records_source_pin'),
        (PINS['direct36_binding.json'], sha(files['dfa196_search/direct36_tail_binding.json']), 'binding_source_pin'),
    ]:
        driver = edit(driver, old_pin, new_pin, log, label)
    files['dfa196_search/run_actual196_direct36_tail.py'] = driver.encode()
    deltas['driver'] = log
    for key, original, current in [('prefix', prefix_old, prefix), ('records', records_old, records),
                                    ('driver', driver_old, driver)]:
        exact_inverse(original, current, deltas[key])
    for path, raw in files.items():
        if path.endswith('.py'):
            ast.parse(raw, filename=path)
    need(function_dump(records, 'checked_terminal') == function_dump(records_old, 'checked_terminal'),
         'Original terminal/candidate semantics changed')
    need(function_dump(driver, 'add_global_safety') == function_dump(driver_old, 'add_global_safety'),
         'Original safety encoder changed')
    need(function_dump(prefix, 'validate_inputs') == function_dump(prefix_old, 'validate_inputs')
         and function_dump(prefix, 'apply_prefix_exclusions') == function_dump(prefix_old, 'apply_prefix_exclusions'),
         'Recovered sample/probe or prefix checks changed')
    sources_node = next(n for n in ast.parse(driver).body if isinstance(n, ast.Assign)
                        and any(isinstance(t, ast.Name) and t.id == 'SOURCES' for t in n.targets))
    source_group_count = len(ast.literal_eval(sources_node.value)) + 5
    need(source_group_count == 36, 'Complete source group count differs')
    return files, {
        'schema': 'p196-direct36-tail-exact-source-delta-v1',
        'status': 'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW',
        'states': 36, 'predecessor_states': 36, 'source_groups': source_group_count,
        'predecessor_source_commit': prior['source_commit'],
        'predecessor_result_commit': PREDECESSOR_COMMIT,
        'predecessor_readback_sha256': PREDECESSOR_SHA,
        'deltas': deltas, 'inverse_recovery': 'EXACT', 'binding_inverse_recovery': 'EXACT_ORIGINAL_BYTES',
        'binding_changed_fields': ['predecessor_construction', 'inactive_tail_order', 'inactive_tail_gate'],
        'structural_predecessor_is_not_sample_probe_cursor': True,
        'unchanged_sample_probe_lineage_fields': list(IMMUTABLE_LINEAGE),
        'inherited_proof_binding_fields_unchanged': list(INHERITED_PROOFS),
        'tail_clauses': 480, 'tail_new_variables': 0, 'tail_literals': 960,
        'tail_maximum_clause_length': 2, 'cutoff_fixed_in_advance': False,
        'closure_clauses': 15247441, 'global_safety_clauses': 97633,
        'anchored_clauses': 23956, 'anchored_new_variables': 6096,
        'reachable_clauses': 12951, 'reachable_new_variables': 16,
        'original_source_unchanged_outside_declared_delta': True,
        'all_original_finishing_sources_retained': True,
        'sample_seed_safety_refinement_prefix_candidate_checks_retained': True,
        'native_proof_capture_unchanged': True,
        'new_tail_gate_modules': 2, 'new_tail_gate_endpoints': 19,
        'original_adapter_controls_sha256': CONTROLS_SHA,
        'resources_proposed': {'memory_mib':6144, 'total_seconds':1800,
                               'solve_seconds':1500, 'storage_reserve_mib':512},
        'native_queries': 0, 'solver_calls': 0, 'guard_calls': 0, 'adapter_calls': 0,
        'controls_repeated': False, 'Lean_calls': 0, 'p196_status':'UNRESOLVED',
    }

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--pin', type=Path, required=True)
    parser.add_argument('--pin-sha256', required=True)
    parser.add_argument('--guard', type=Path, required=True)
    parser.add_argument('--guard-sha256', required=True)
    parser.add_argument('--proof-readback', type=Path, required=True)
    parser.add_argument('--proof-readback-sha256', required=True)
    args = parser.parse_args()
    raw = args.pin.read_bytes()
    guard = args.guard.read_bytes()
    rb = args.proof_readback.read_bytes()
    need(sha(raw) == args.pin_sha256 and sha(guard) == args.guard_sha256
         and sha(rb) == args.proof_readback_sha256, 'Actual evidence inputs differ')
    files, receipt = derive(raw, guard, json.loads(rb))
    receipt.update(inactive_tail_pin_sha256=sha(raw), inactive_tail_guard_sha256=sha(guard),
                   inactive_tail_proof_readback_sha256=sha(rb),
                   generator_sha256=sha(Path(__file__).read_bytes()))
    for name, digest in PINS.items():
        retain(HERE/'original36/dfa196_search'/name, (SOURCE/name).read_bytes())
    retain(HERE/'original36/original_terminal_readback.json', PREDECESSOR.read_bytes())
    retain(HERE/'original36/manifest.json', (PARENT/'manifest.json').read_bytes())
    retain(HERE/'original36/preparation_pass.json', (PARENT/'preparation_pass.json').read_bytes())
    retain(HERE/'original36/source_review.json', (PARENT/'source_review.json').read_bytes())
    for path, data in files.items():
        retain(HERE/'packet/source'/path, data)
    receipt['files'] = [{'path':p, 'bytes':len(b), 'sha256':sha(b)} for p,b in sorted(files.items())]
    retain(HERE/'packet/source_derivation.json', encode(receipt))
    print(json.dumps({'status':receipt['status'], 'source_files':len(files),
                      'source_derivation_sha256':sha(encode(receipt)), 'native_queries':0}))

if __name__ == '__main__':
    main()
