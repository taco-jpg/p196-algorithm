#!/usr/bin/env python3
"""Source-only original37-to36 derivative; never invoke a native constructor."""
from pathlib import Path
import argparse
import ast
import copy
import hashlib
import json
import pprint

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE / 'original37'
ADAPTER_SHA = '0e2f956ae6d87209153718dd79996bb477f2d2a771ed89a0c19199b8fee405b4'
PREDECESSOR_SHA = 'edbe0442996443146c20429421edf769b6c2d4a0d3a25fe9d45f3303aadaf7e1'
ORDER = 'anchor20-symbol19-reachable-prefix-first-occurrence'
PINS = {
    'run_actual196_direct37.py': '1e2083cc46390d01dde6e0b18f37b2b6c6ac893b259e4551a4de29aef679c2c8',
    'direct37_records.py': 'c85ff5b79aa418f9e2b441bcfab38de2f743d6a2b541492fad97bf835b257dcb',
    'prefix_exclusion_direct37.py': 'aaf387036f7dfb6ea7fd1d087702e32df5f22d4dc52055e616e262958e46c9e0',
    'direct37_binding.json': 'e4cdd1252d79957da80c3df2c1ae56191c3f61a50d8ca20d50ce6c7404ccb09e',
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(value):
    return (json.dumps(value, indent=2) + '\n').encode()


def frozen(name):
    raw = (ORIGINAL / 'dfa196_search' / name).read_bytes()
    need(sha(raw) == PINS[name], 'Frozen37 changed: ' + name)
    return raw.decode()


def edit(text, before, after, log, label, count=1):
    actual = text.count(before)
    need(actual > 0 and (count is None or actual == count), 'Delta mismatch: ' + label)
    log.append(dict(label=label, before=before, after=after, occurrences=actual))
    return text.replace(before, after)


def retain(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    need(not path.exists() or path.read_bytes() == raw,
         'Different existing bytes retained: ' + str(path))
    if not path.exists():
        path.write_bytes(raw)


def extension_record():
    """Literal expected36 metadata, without importing or running the emitter."""
    return {
        'schema': 'p196-original-anchor20-symbol19-reachable-cutoff-v1',
        'states': 36, 'anchor_labels': 20, 'pair_symbols': 19,
        'order': ORDER, 'cutoff_interval': [20, 36],
        'cutoff_fixed_in_advance': False,
        'cutoff_membership_tag': 'P196AnchoredReachableCutoffV1',
        'cutoff_membership_key': ['P196AnchoredReachableCutoffV1', 'q'],
        'clause_families': {'cutoff_prefix': 15, 'upward_closure': 8360,
                            'earlier_source_discovery': 16, 'reachable_predecessor': 4560},
        'clauses': 12951, 'literals': 2460166, 'maximum_clause_length': 685,
        'new_variables': 16, 'new_transition_variables': 0,
        'new_prefix_seen_variables': 0, 'anchor_clauses_reemitted': 0,
        'all_states_reachable_requirement': False,
        'unreachable_tail_outgoing_constraints': False,
        'unused_state_occurrence_requirement': False,
        'original_transition_and_final_constraints_replaced': False,
        'native_query_calls': 0, 'solver_solve_calls': 0,
        'actual_reachable_and_joint_bridge_gates_required_before_dispatch': True,
        'original_candidate_checks_still_required': True,
        'lean_theorem_asserted_by_this_program': False,
    }


def derive(pin, guard):
    need(type(pin) is dict and pin.get('schema') == 'p196-reachable-cutoff-proof-pin-v1'
         and pin.get('project') == 'AnchoredReachableOrder'
         and pin.get('status') == 'FULL_KERNEL_PASS'
         and type(pin.get('module_count')) is int and pin['module_count'] == 4
         and type(pin.get('endpoint_count')) is int and pin['endpoint_count'] == 10,
         'Actual accepted3/7 plus jointBridge1/3 pin required')
    ast.parse(guard, filename='reachable_cutoff_gate.py')
    adapter = (HERE / 'reviewed/reachable_cutoff_adapter.py').read_bytes()
    need(sha(adapter) == ADAPTER_SHA, 'Reviewed reachable-cutoff adapter changed')
    ast.parse(adapter, filename='reachable_cutoff_adapter.py')
    old_text = frozen('direct37_binding.json')
    old = json.loads(old_text)
    need(old['states'] == 37 and old['completed_refinements'] == 6805,
         'Wrong inherited original37 cursor')
    prior_raw = (ORIGINAL / 'original_terminal_readback.json').read_bytes()
    need(sha(prior_raw) == PREDECESSOR_SHA, 'Original37 terminal intake changed')
    prior = json.loads(prior_raw)
    need(prior['status'] == 'PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS'
         and prior['outcome'] == 'UNKNOWN' and prior['run_id'] == 51686311290
         and prior['source_commit'] == '8d91d3b8cb0c5ff5a715035e8bdcfba575d3b26a'
         and prior['terminal'] is None
         and prior['candidate_ready_for_existing_intake'] is False,
         'Wrong actual original37 outcome')
    binding = copy.deepcopy(old)
    binding.update(states=36, reachable_cutoff_order=ORDER, reachable_cutoff_gate=pin,
        predecessor_construction=dict(run=prior['run_id'], source_commit=prior['source_commit'],
          outcome='UNKNOWN', repeated=False, artifact=prior['artifact_id'],
          artifact_sha256=prior['artifact_sha256'],
          original_query_sha256=prior['query']['query_sha256'],
          independent_readback_sha256=PREDECESSOR_SHA,
          independent_proof_check='NOT_APPLICABLE_UNKNOWN', new_refinements=0,
          native_search_state_reused=False,
          preceding_constructor=old['predecessor_construction']))
    inverse = copy.deepcopy(binding)
    del inverse['reachable_cutoff_order']
    del inverse['reachable_cutoff_gate']
    inverse['states'] = 37
    inverse['predecessor_construction'] = old['predecessor_construction']
    need(encode(inverse).decode() == old_text, 'Binding inverse is not byte-exact')
    for key in ['incoming_profile_gate', 'anchored_successor_gate', 'anchored_successor_order']:
        need(encode(binding[key]) == encode(old[key]), 'Inherited proof binding changed: ' + key)
    files = {'dfa196_search/direct36_binding.json': encode(binding),
             'dfa196_search/reachable_cutoff_adapter.py': adapter,
             'dfa196_search/reachable_cutoff_gate.py': guard}
    deltas = {}
    prefix = frozen('prefix_exclusion_direct37.py')
    log = []
    prefix = edit(prefix, 'direct37', 'direct36', log, 'owned_binding_path', None)
    prefix = edit(prefix, "BINDING['states']==37", "BINDING['states']==36", log, 'exact_state')
    files['dfa196_search/prefix_exclusion_direct36.py'] = prefix.encode()
    deltas['prefix'] = log
    records = frozen('direct37_records.py')
    log = []
    for before, after, label in [
        ("cfg['states'] == 37", "cfg['states'] == 36", 'exact_state'),
        ('Direct37', 'Direct36', 'state_label'),
        ("closure.get('states') == 37", "closure.get('states') == 36", 'closure_state'),
        ('16530676', '15247441', 'closure_count'),
        ('75*37**2+12*37+1', '75*36**2+12*36+1', 'safety_count'),
        ('at37', 'at36', 'inapplicable21_label'),
        ("'states': 37, 'anchor_labels'", "'states': 36, 'anchor_labels'", 'anchor_record_states'),
        ("'initial': 17, 'forward': 6460, 'destination': 6460,\n"
         "                            'reverse': 6460, 'predecessor': 6080",
         "'initial': 16, 'forward': 6080, 'destination': 6080,\n"
         "                            'reverse': 6080, 'predecessor': 5700", 'anchor_family_counts'),
        ("'clauses': 25477, 'new_variables': 6477", "'clauses': 23956, 'new_variables': 6096",
         'anchor_totals'),
    ]:
        records = edit(records, before, after, log, label)
    before = 'from anchored_successor_gate import check_run_gate as check_anchored_run_gate\n'
    records = edit(records, before, before +
        'from reachable_cutoff_gate import check_run_gate as check_reachable_run_gate\n',
        log, 'additional_accepted_guard_import')
    before = "            'Anchored-successor normalization declaration absent')\n"
    records = edit(records, before, before +
        "    reachable_gate = check_reachable_run_gate(rd, cfg['reachable_cutoff_gate'])\n"
        "    require(enc(reachable_gate) == enc(cfg['sources']['reachable_cutoff_lean_gate']),\n"
        "            'Saved reachable-cutoff proof gate differs')\n"
        "    require(cfg.get('reachable_cutoff_order') == '" + ORDER + "',\n"
        "            'Reachable-cutoff normalization declaration absent')\n",
        log, 'additional_saved_guard_identity')
    before = "    proof = audit_native_proof(rd, cfg, query['query_sha256'])\n"
    literal = pprint.pformat(extension_record(), sort_dicts=False, width=90)
    records = edit(records, before,
        "    require(enc(extension.get('reachable_cutoff_order')) == enc(" + literal + "),\n"
        "            'Exact reachable-cutoff constraint block is incomplete')\n" + before,
        log, 'exact_additional_encoding_receipt')
    files['dfa196_search/direct36_records.py'] = records.encode()
    deltas['records'] = log
    driver = frozen('run_actual196_direct37.py')
    log = []
    for before, after, label in [
        ('direct37', 'direct36', 'owned_paths'),
        ('at37', 'at36', 'inapplicable21_label'),
        ("parser.add_argument('--states', type=int, default=37)",
         "parser.add_argument('--states', type=int, default=36)", 'default_state'),
        ('args.states == 37', 'args.states == 36', 'exact_state'),
        ('16530676', '15247441', 'closure_count'),
        ("anchored_extension['clauses'] == 25477", "anchored_extension['clauses'] == 23956",
         'anchor_clause_count'),
        ("anchored_extension['new_variables'] == 6477", "anchored_extension['new_variables'] == 6096",
         'anchor_variable_count'),
    ]:
        driver = edit(driver, before, after, log, label, None)
    before = 'import anchored_successor_gate\n'
    driver = edit(driver, before, before +
        'import reachable_cutoff_adapter\nimport reachable_cutoff_gate\n',
        log, 'additional_reviewed_adapter_and_guard_imports')
    driver = edit(driver, 'SOURCES = {\n', 'SOURCES = {\n'
        "    'reachable_cutoff_adapter': ('dfa196_search/reachable_cutoff_adapter.py', '" + ADAPTER_SHA + "'),\n"
        "    'reachable_cutoff_gate_guard': ('dfa196_search/reachable_cutoff_gate.py', '" + sha(guard) + "'),\n",
        log, 'additional_source_pins')
    before = "    out['anchored_successor_lean_gate'] = anchored_successor_gate.check_gate(WORK, prefix_exclusion.BINDING['anchored_successor_gate'])\n"
    driver = edit(driver, before, before +
        "    out['reachable_cutoff_lean_gate'] = reachable_cutoff_gate.check_gate(WORK, prefix_exclusion.BINDING['reachable_cutoff_gate'])\n",
        log, 'additional_source_evidence_check')
    before = "            'Anchored-successor proof gate binding differs')\n"
    driver = edit(driver, before, before +
        "    require(enc(cfg['reachable_cutoff_gate']) == enc(prefix_exclusion.BINDING['reachable_cutoff_gate'])\n"
        "            and cfg.get('reachable_cutoff_order') == '" + ORDER + "',\n"
        "            'Reachable-cutoff proof gate binding differs')\n",
        log, 'additional_worker_binding')
    before = "            'Anchored-successor row-family accounting differs')\n"
    driver = edit(driver, before, before +
        "    reachable_extension = reachable_cutoff_adapter.add_reachable_cutoff_order(learner, anchored_extension)\n"
        "    require(reachable_extension['clauses'] == 12951\n"
        "            and reachable_extension['new_variables'] == 16\n"
        "            and reachable_extension['literals'] == 2460166\n"
        "            and reachable_extension['maximum_clause_length'] == 685,\n"
        "            'Reachable-cutoff row-family accounting differs')\n",
        log, 'add_after_unchanged_anchored_block')
    before = '        anchored_successor_order=anchored_extension,\n'
    driver = edit(driver, before, before + '        reachable_cutoff_order=reachable_extension,\n',
        log, 'save_additional_encoding_receipt')
    before = "            anchored_successor_order='anchor20-symbol19-source-major-first-occurrence',\n"
    driver = edit(driver, before, before +
        "            reachable_cutoff_gate=prefix_exclusion.BINDING['reachable_cutoff_gate'],\n"
        "            reachable_cutoff_order='" + ORDER + "',\n",
        log, 'additional_config_binding')
    before = "        anchored_successor_gate.copy_gate_receipts(WORK, rd, cfg['anchored_successor_gate'])\n"
    driver = edit(driver, before, before +
        "        reachable_cutoff_gate.copy_gate_receipts(WORK, rd, cfg['reachable_cutoff_gate'])\n",
        log, 'copy_actual_accepted_evidence_before_worker')
    for oldpin, newpin, label in [
        (PINS['prefix_exclusion_direct37.py'], sha(prefix.encode()), 'prefix_source_pin'),
        (PINS['direct37_records.py'], sha(records.encode()), 'records_source_pin'),
        (PINS['direct37_binding.json'], sha(files['dfa196_search/direct36_binding.json']), 'binding_pin'),
    ]:
        driver = edit(driver, oldpin, newpin, log, label)
    files['dfa196_search/run_actual196_direct36.py'] = driver.encode()
    deltas['driver'] = log
    originals = {'prefix': frozen('prefix_exclusion_direct37.py'),
                 'records': frozen('direct37_records.py'),
                 'driver': frozen('run_actual196_direct37.py')}
    outputs = {'prefix': prefix, 'records': records, 'driver': driver}
    for key, original in originals.items():
        recovered = outputs[key]
        for change in reversed(deltas[key]):
            need(recovered.count(change['after']) == change['occurrences'],
                 'Inverse ambiguous: ' + key + '/' + change['label'])
            recovered = recovered.replace(change['after'], change['before'])
        need(recovered == original, 'Inverse failed: ' + key)
    for path, raw in files.items():
        if path.endswith('.py'):
            ast.parse(raw, filename=path)
    def function_dump(source, name):
        node = next(n for n in ast.parse(source).body
                    if isinstance(n, ast.FunctionDef) and n.name == name)
        return ast.dump(node, include_attributes=False)
    need(function_dump(records, 'checked_terminal') ==
         function_dump(originals['records'], 'checked_terminal'),
         'Original completed-terminal/candidate semantics changed')
    need(1 + 310*36**3 + 605*36**2 == 15247441, 'Closure polynomial mismatch')
    need(75*36**2 + 12*36 + 1 == 97633, 'Safety polynomial mismatch')
    need(16 + 3*380*16 + 380*15 == 23956 and 381*16 == 6096,
         'Inherited anchor accounting mismatch')
    need(15 + 19*(20*16 + 120) + 16 + 19*16*15 == 12951,
         'New reachable-cutoff accounting mismatch')
    return files, dict(
        schema='p196-direct36-exact-source-delta-v1',
        status='SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW', states=36, predecessor_states=37,
        predecessor_source_commit=prior['source_commit'], predecessor_readback_sha256=PREDECESSOR_SHA,
        deltas=deltas, inverse_recovery='EXACT', binding_inverse_recovery='EXACT_ORIGINAL_BYTES',
        binding_changed_fields=['states', 'predecessor_construction',
                                'reachable_cutoff_order', 'reachable_cutoff_gate'],
        closure_clauses=15247441, global_safety_clauses=97633,
        anchored_clauses=23956, anchored_new_variables=6096,
        reachable_clauses=12951, reachable_new_variables=16,
        reachable_literals=2460166, reachable_maximum_clause_length=685,
        original_driver_unchanged_outside_declared_delta=True,
        inherited_9_module_62_endpoint_pin_unchanged=True,
        inherited_4_module_16_endpoint_pin_unchanged=True,
        new_reachable_gate_modules=4, new_reachable_gate_endpoints=10,
        all_45_original_finishing_sources_retained=True,
        samples_cache_seed_safety_prefix_candidate_checks_retained=True,
        native_proof_capture_unchanged=True,
        resources_proposed=dict(memory_mib=6144, total_seconds=1800,
                                solve_seconds=1500, storage_reserve_mib=512),
        native_queries=0, solver_calls=0, guard_calls=0,
        adapter_calls=0, controls_repeated=False, Lean_calls=0, p196_status='UNRESOLVED')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--pin', type=Path, required=True)
    parser.add_argument('--pin-sha256', required=True)
    parser.add_argument('--guard', type=Path, required=True)
    parser.add_argument('--guard-sha256', required=True)
    args = parser.parse_args()
    pin_raw = args.pin.read_bytes()
    guard = args.guard.read_bytes()
    need(sha(pin_raw) == args.pin_sha256, 'Actual accepted pin differs')
    need(sha(guard) == args.guard_sha256, 'Actual reviewed guard differs')
    files, receipt = derive(json.loads(pin_raw), guard)
    receipt.update(reachable_gate_pin_sha256=sha(pin_raw), reachable_guard_sha256=sha(guard),
                   generator_sha256=sha(Path(__file__).read_bytes()))
    for path, raw in files.items():
        retain(HERE / 'packet/source' / path, raw)
    receipt['files'] = [dict(path=p, bytes=len(b), sha256=sha(b))
                        for p, b in sorted(files.items())]
    retain(HERE / 'packet/source_derivation.json', encode(receipt))
    print(json.dumps(dict(status=receipt['status'], source_files=len(files), states=36,
                          source_derivation_sha256=sha(encode(receipt)), native_queries=0)))


if __name__ == '__main__':
    main()
