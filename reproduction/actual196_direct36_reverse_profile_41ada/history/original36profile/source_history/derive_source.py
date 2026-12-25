#!/usr/bin/env python3
"""Freeze a distinct original196 profile-support constructor source delta.

Only source bytes and completed receipts are read. This program never imports
an encoder, invokes a proof guard, emits a clause, or starts a native query.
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
PARENT = WORK / 'inactive_tail_constructor/derivative/packet'
SOURCE = PARENT / 'source/dfa196_search'
PREDECESSOR = WORK / 'inactive_tail_constructor/derivative/terminal_intake/run_51707123790/original_terminal_readback.json'
PREDECESSOR_SHA = '8987f613a15089619b3bd006bed3f747acaf8aca922b7af5c1ea7e506f9a9d13'
PREDECESSOR_COMMIT = '3dd4a8417e0f67db6f0c6c90a40593ef774f683a'
PROFILE_ORDER = 'anchor20-profile27-rc-both-coordinates-raw4-active-support'
COLLECTOR_ORDER = 'existing-pool-collector-support-left-before-right-diagonal-once'
ADAPTERS = {
    'inactive_profile_adapter.py': 'b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a',
    'inactive_collector_adapter.py': '4cb7a1c22a3e1acda364b92447dd6dd2e58f7828e1a0804005f365d802b4c948',
}
PINS = {
    'run_actual196_direct36_tail.py': '000ab996c2d9a3efa75dd5e20846d72599257ab0155e01e8120d29956cde085c',
    'direct36_tail_records.py': '8607fdc859d8851213273dc484d899dac6b4270c0cbc9b9f09fd097fd7d3e1e9',
    'prefix_exclusion_direct36_tail.py': '52f9ef7646a8b80ad88b92601c4d085335eb2fee89e40ad6eff93d4b0c31dd76',
    'direct36_tail_binding.json': '7fd1b75dada35c87fbcd5ede75250677f1b448be74408d1a1baf2f12527adcc2',
}
IMMUTABLE_LINEAGE = (
    'samples', 'cache', 'recovery_receipt', 'final_logical_query_sha256',
    'last_committed_query_sha256', 'evidence_counts', 'completed_refinements',
    'unapplied_legacy_delta', 'native_search_state_reused',
)
INHERITED_PROOFS = (
    'incoming_profile_gate', 'anchored_successor_gate', 'anchored_successor_order',
    'reachable_cutoff_gate', 'reachable_cutoff_order', 'inactive_tail_gate',
    'inactive_tail_order',
)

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
    need(sha(raw) == PINS[name], 'Completed36tail source differs: ' + name)
    return raw.decode()

def retain(path, raw):
    need(not path.is_symlink(), 'Symlink destination: ' + str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    need(not path.exists() or path.read_bytes() == raw, 'Different frozen file: ' + str(path))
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

def actual_inputs(pin_raw, guard, proof_readback_raw, controls_raw):
    pin = json.loads(pin_raw)
    need(type(pin) is dict and pin.get('schema') == 'p196-inactive-profile-proof-pin-v1'
         and pin.get('status') == 'FULL_KERNEL_PASS'
         and type(pin.get('module_count')) is int and pin['module_count'] == 1
         and type(pin.get('endpoint_count')) is int and pin['endpoint_count'] == 9,
         'Actual accepted ProfileWitness1/9 pin required')
    ast.parse(guard, filename='inactive_profile_gate.py')
    for name, digest in ADAPTERS.items():
        need(sha((HERE.parent/name).read_bytes()) == digest, 'Reviewed adapter changed: ' + name)
    controls = json.loads(controls_raw)
    need(controls['status'] == 'PASS_NEW_PROFILE_AND_COLLECTOR_CONTROLS'
         and controls['old_controls_repeated'] == 0
         and controls['solver_calls'] == controls['native_queries'] == controls['Lean_calls'] == 0,
         'Actual new-extension controls required')
    rows = [x for x in controls['sizes'] if x['states'] == 36]
    need(len(rows) == 1, 'Unique actual N36 control record required')
    narrow, collector = rows[0]['narrow_record'], rows[0]['collector_record']
    for record, order, clauses in ((narrow, PROFILE_ORDER, 30736),
                                    (collector, COLLECTOR_ORDER, 361552)):
        need(record['states'] == 36 and record['order'] == order
             and record['clauses'] == clauses and record['literals'] == 2*clauses
             and record['new_variables'] == 0 and record['maximum_clause_length'] == 2
             and record['cutoff_interval'] == [20,36]
             and record['cutoff_fixed_in_advance'] is False,
             'Actual support accounting or unknown cutoff differs')
    readback = json.loads(proof_readback_raw)
    need(type(readback.get('identity')) is dict
         and readback['identity'].get('modules') == 1
         and readback['identity'].get('endpoints') == 9,
         'Actual new1/9 metadata readback required')
    return pin, narrow, collector

def derive(pin_raw, guard, proof_readback_raw, controls_raw):
    pin, narrow, collector = actual_inputs(pin_raw, guard, proof_readback_raw, controls_raw)
    original_binding = frozen('direct36_tail_binding.json')
    old = json.loads(original_binding)
    need(old['states'] == 36 and old['completed_refinements'] == 6805,
         'Original36tail state/sample cursor differs')
    prior_raw = PREDECESSOR.read_bytes()
    need(sha(prior_raw) == PREDECESSOR_SHA, 'Original36tail terminal intake differs')
    prior = json.loads(prior_raw)
    need(prior['status'] == 'PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS'
         and prior['outcome'] == 'UNKNOWN' and prior['run_id'] == 51707123790
         and prior['source_commit'] == '8057a81802cc002d5c627beafe649dc5a03e1ad1'
         and prior['terminal'] is None and prior['candidate_ready_for_existing_intake'] is False
         and prior['query']['query_sha256'] == '23c933e4786a0d2769b66ed7563d390ab33d66eae7bb82eb2727b46ee92cbf9f',
         'Wrong completed original36tail predecessor')
    binding = copy.deepcopy(old)
    binding.update(inactive_profile_order=PROFILE_ORDER,
        inactive_collector_order=COLLECTOR_ORDER, inactive_profile_gate=pin,
        predecessor_construction={
            'run':prior['run_id'], 'source_commit':prior['source_commit'],
            'outcome':'UNKNOWN', 'repeated':False, 'artifact':prior['artifact_id'],
            'artifact_sha256':prior['artifact_sha256'],
            'original_query_sha256':prior['query']['query_sha256'],
            'independent_readback_sha256':PREDECESSOR_SHA,
            'result_commit':PREDECESSOR_COMMIT,
            'independent_proof_check':'NOT_APPLICABLE_UNKNOWN', 'new_refinements':0,
            'native_search_state_reused':False, 'structural_predecessor_only':True,
            'preceding_constructor':old['predecessor_construction']})
    inverse = copy.deepcopy(binding)
    for key in ('inactive_profile_order','inactive_collector_order','inactive_profile_gate'):
        del inverse[key]
    inverse['predecessor_construction'] = old['predecessor_construction']
    need(encode(inverse).decode() == original_binding, 'Binding inverse differs from original bytes')
    for key in IMMUTABLE_LINEAGE + INHERITED_PROOFS:
        need(canonical(binding[key]) == canonical(old[key]), 'Inherited binding differs: ' + key)
    files = {'dfa196_search/direct36_profile_binding.json':encode(binding),
             'dfa196_search/inactive_profile_gate.py':guard}
    for name in ADAPTERS:
        files['dfa196_search/'+name] = (HERE.parent/name).read_bytes()
    deltas = {}

    prefix_old = frozen('prefix_exclusion_direct36_tail.py')
    log = []
    prefix = edit(prefix_old, 'direct36_tail_binding.json', 'direct36_profile_binding.json',
                  log, 'owned_binding_path')
    files['dfa196_search/prefix_exclusion_direct36_profile.py'] = prefix.encode()
    deltas['prefix'] = log

    records_old = frozen('direct36_tail_records.py')
    records, log = records_old, []
    before = 'from inactive_tail_gate import check_run_gate as check_inactive_run_gate\n'
    records = edit(records, before, before +
        'from inactive_profile_gate import check_run_gate as check_profile_support_run_gate\n',
        log, 'separate_actual_profile_support_guard')
    before = "            'Inactive-tail normalization declaration absent')\n"
    records = edit(records, before, before +
        "    supported_gate = check_profile_support_run_gate(rd, cfg['inactive_profile_gate'])\n"
        "    require(enc(supported_gate) == enc(cfg['sources']['inactive_profile_lean_gate']),\n"
        "            'Saved simultaneous profile-support proof differs')\n"
        "    require(cfg.get('inactive_profile_order') == '" + PROFILE_ORDER + "'\n"
        "            and cfg.get('inactive_collector_order') == '" + COLLECTOR_ORDER + "',\n"
        "            'Simultaneous witness-support declaration absent')\n",
        log, 'saved_actual_profile_proof_and_order_binding')
    before = "    proof = audit_native_proof(rd, cfg, query['query_sha256'])\n"
    records = edit(records, before,
        "    require(enc(extension.get('inactive_profile_support')) == enc(" +
        pprint.pformat(narrow, sort_dicts=False, width=90) + "),\n"
        "            'Exact Rc/raw support block is incomplete')\n"
        "    require(enc(extension.get('inactive_collector_support')) == enc(" +
        pprint.pformat(collector, sort_dicts=False, width=90) + "),\n"
        "            'Exact collector support block is incomplete')\n" + before,
        log, 'actual_complete_support_records')
    files['dfa196_search/direct36_profile_records.py'] = records.encode()
    deltas['records'] = log

    driver_old = frozen('run_actual196_direct36_tail.py')
    driver, log = driver_old, []
    driver = edit(driver, 'direct36_tail', 'direct36_profile', log, 'owned_paths', None)
    before = 'import inactive_tail_gate\n'
    driver = edit(driver, before, before +
        'import inactive_profile_adapter\nimport inactive_collector_adapter\nimport inactive_profile_gate\n',
        log, 'new_support_adapters_and_proof_guard_imports')
    driver = edit(driver, 'SOURCES = {\n', 'SOURCES = {\n' +
        ''.join("    '"+name.removesuffix('.py')+"': ('dfa196_search/"+name+"', '"+digest+"'),\n"
                for name,digest in ADAPTERS.items()) +
        "    'inactive_profile_gate_guard': ('dfa196_search/inactive_profile_gate.py', '" + sha(guard) + "'),\n",
        log, 'new_support_source_pins')
    before = "    out['inactive_tail_lean_gate'] = inactive_tail_gate.check_gate(WORK, prefix_exclusion.BINDING['inactive_tail_gate'])\n"
    driver = edit(driver, before, before +
        "    out['inactive_profile_lean_gate'] = inactive_profile_gate.check_gate(WORK, prefix_exclusion.BINDING['inactive_profile_gate'])\n",
        log, 'new_actual_profile_proof_identity')
    before = "            'Inactive-tail proof gate binding differs')\n"
    driver = edit(driver, before, before +
        "    require(enc(cfg['inactive_profile_gate']) == enc(prefix_exclusion.BINDING['inactive_profile_gate'])\n"
        "            and cfg.get('inactive_profile_order') == '" + PROFILE_ORDER + "'\n"
        "            and cfg.get('inactive_collector_order') == '" + COLLECTOR_ORDER + "',\n"
        "            'Simultaneous profile-support proof binding differs')\n",
        log, 'worker_actual_profile_proof_and_orders')
    before = "    require(closure_extension['closure_clauses'] == 15247441, 'Verified source-set closure block is incomplete')\n"
    driver = edit(driver, before, before +
        "    profile_support = inactive_profile_adapter.add_inactive_profile_guards(\n"
        "        learner, ROOT/'vendor', reachable_extension, inactive_extension, closure_extension, extension)\n"
        "    require(profile_support['clauses'] == 30736 and profile_support['new_variables'] == 0\n"
        "            and profile_support['literals'] == 61472 and profile_support['maximum_clause_length'] == 2,\n"
        "            'Rc/raw support accounting differs')\n"
        "    collector_support = inactive_collector_adapter.add_inactive_collector_guards(\n"
        "        learner, ROOT/'vendor', profile_support)\n"
        "    require(collector_support['clauses'] == 361552 and collector_support['new_variables'] == 0\n"
        "            and collector_support['literals'] == 723104 and collector_support['maximum_clause_length'] == 2,\n"
        "            'Collector support accounting differs')\n",
        log, 'guards_after_all_original_witness_atoms_are_allocated')
    before = '        inactive_tail_order=inactive_extension,\n'
    driver = edit(driver, before, before +
        '        inactive_profile_support=profile_support,\n'
        '        inactive_collector_support=collector_support,\n',
        log, 'save_complete_support_encoding_records')
    before = "            inactive_tail_order='anchor20-symbol19-slot11-inactive-tail-reset-start0',\n"
    driver = edit(driver, before, before +
        "            inactive_profile_gate=prefix_exclusion.BINDING['inactive_profile_gate'],\n"
        "            inactive_profile_order='"+PROFILE_ORDER+"',\n"
        "            inactive_collector_order='"+COLLECTOR_ORDER+"',\n",
        log, 'config_actual_proof_and_support_orders')
    before = "        inactive_tail_gate.copy_gate_receipts(WORK, rd, cfg['inactive_tail_gate'])\n"
    driver = edit(driver, before, before +
        "        inactive_profile_gate.copy_gate_receipts(WORK, rd, cfg['inactive_profile_gate'])\n",
        log, 'copy_actual_support_evidence_before_worker')
    for old_pin,new_pin,label in [
        (PINS['prefix_exclusion_direct36_tail.py'],sha(prefix.encode()),'prefix_source_pin'),
        (PINS['direct36_tail_records.py'],sha(records.encode()),'records_source_pin'),
        (PINS['direct36_tail_binding.json'],sha(files['dfa196_search/direct36_profile_binding.json']),'binding_source_pin')]:
        driver = edit(driver, old_pin, new_pin, log, label)
    files['dfa196_search/run_actual196_direct36_profile.py'] = driver.encode()
    deltas['driver'] = log

    for key,original,current in [('prefix',prefix_old,prefix),('records',records_old,records),
                                  ('driver',driver_old,driver)]:
        exact_inverse(original,current,deltas[key])
    for path,raw in files.items():
        if path.endswith('.py'):
            ast.parse(raw,filename=path)
    need(function_dump(records,'checked_terminal') == function_dump(records_old,'checked_terminal'),
         'Original terminal/candidate semantics changed')
    need(function_dump(driver,'add_global_safety') == function_dump(driver_old,'add_global_safety'),
         'Original safety encoder changed')
    for name in ('validate_inputs','apply_prefix_exclusions'):
        need(function_dump(prefix,name) == function_dump(prefix_old,name), 'Original prefix/sample checks changed')
    sources_node = next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)
                        and any(isinstance(t,ast.Name) and t.id=='SOURCES' for t in n.targets))
    source_group_count = len(ast.literal_eval(sources_node.value)) + 6
    need(source_group_count == 40, 'Complete source group count differs')
    return files, {
        'schema':'p196-direct36-profile-exact-source-delta-v1',
        'status':'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW',
        'states':36,'predecessor_states':36,'source_groups':source_group_count,
        'predecessor_source_commit':prior['source_commit'],
        'predecessor_result_commit':PREDECESSOR_COMMIT,
        'predecessor_readback_sha256':PREDECESSOR_SHA,
        'deltas':deltas,'inverse_recovery':'EXACT','binding_inverse_recovery':'EXACT_ORIGINAL_BYTES',
        'binding_changed_fields':['predecessor_construction','inactive_profile_order',
                                  'inactive_collector_order','inactive_profile_gate'],
        'structural_predecessor_is_not_sample_probe_cursor':True,
        'unchanged_sample_probe_lineage_fields':list(IMMUTABLE_LINEAGE),
        'inherited_proof_binding_fields_unchanged':list(INHERITED_PROOFS),
        'actual_profile_support_record':narrow,'actual_collector_support_record':collector,
        'added_clauses':392288,'added_variables':0,'expected_total_clauses':24990243,
        'expected_total_variables':638502,'cutoff_interval':[20,36],
        'same_state_count_and_unknown_cutoff':True,'all_45_original_finish_sources_retained':True,
        'candidate_and_terminal_semantics_unchanged':True,
        'native_queries':0,'solver_calls':0,'Lean_calls':0,'proof_guard_calls':0,
        'controls_repeated':False,'source_imports':0,'p196_status':'UNRESOLVED',
    }

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--proof-root',type=Path,required=True)
    p.add_argument('--proof-readback',type=Path,required=True)
    p.add_argument('--controls',type=Path,required=True)
    args = p.parse_args()
    output = HERE/'packet'
    need(not (output/'source_derivation.json').exists(), 'Preserve the completed source derivation')
    pin = (args.proof_root/'inactive_profile_pin.json').read_bytes()
    guard = (args.proof_root/'source/dfa196_search/inactive_profile_gate.py').read_bytes()
    readback = args.proof_readback.read_bytes()
    controls = args.controls.read_bytes()
    files,report = derive(pin,guard,readback,controls)
    for name,digest in PINS.items():
        retain(HERE/'original36tail/dfa196_search'/name,(SOURCE/name).read_bytes())
    retain(HERE/'original36tail/original_terminal_readback.json',PREDECESSOR.read_bytes())
    for path,raw in files.items():
        retain(output/'source'/path,raw)
    report.update(proof_pin_sha256=sha(pin),proof_guard_sha256=sha(guard),
        proof_readback_sha256=sha(readback),controls_sha256=sha(controls),
        files=[{'path':n,'bytes':len(b),'sha256':sha(b)} for n,b in sorted(files.items())])
    retain(output/'source_derivation.json',encode(report))
    print(json.dumps({k:v for k,v in report.items() if k not in ['deltas','actual_profile_support_record',
                                                               'actual_collector_support_record']}))

if __name__ == '__main__':
    main()
