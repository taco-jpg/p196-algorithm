"""Construct inert source/control files; never import or invoke the extractor."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
ROOT = Path('/workspace/scratch/494839441414')
PREP = ROOT / 'frontier_free65_edge_preparation'
OLD = ROOT / 'frontier_selected16_early_graph_preparation'

def pin(raw):
    if isinstance(raw, str): raw = raw.encode()
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}

def save(name, value):
    raw = value.encode() if isinstance(value, str) else (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()
    path = PREP / name
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as handle: assert handle.write(raw) == len(raw)
    return pin(raw)

def replace_once(source, before, after):
    assert source.count(before) == 1, before[:100]
    return source.replace(before, after)

def inverse(before, after):
    old, new = before.splitlines(keepends=True), after.splitlines(keepends=True)
    edits = [{'old_start_line': i, 'old_end_line': j, 'new_start_line': k, 'new_end_line': l,
              'old': ''.join(old[i:j]), 'new': ''.join(new[k:l])}
             for tag, i, j, k, l in difflib.SequenceMatcher(None, old, new, autojunk=False).get_opcodes() if tag != 'equal']
    lines = old[:]
    for edit in reversed(edits):
        assert ''.join(lines[edit['old_start_line']:edit['old_end_line']]) == edit['old']
        lines[edit['old_start_line']:edit['old_end_line']] = edit['new'].splitlines(keepends=True)
    assert ''.join(lines) == after
    lines = new[:]
    for edit in reversed(edits):
        assert ''.join(lines[edit['new_start_line']:edit['new_end_line']]) == edit['new']
        lines[edit['new_start_line']:edit['new_end_line']] = edit['old'].splitlines(keepends=True)
    assert ''.join(lines) == before
    return {'baseline': pin(before), 'current': pin(after), 'edits': edits,
            'whole_forward_and_reverse_exact': True, 'execution': 'NOT_INVOKED'}

old_worker = (OLD / 'extract_selected16.py').read_text()
old_runner = (OLD / 'run_once.py').read_text()
old_config = json.loads((OLD / 'BINDINGS.json').read_text())
logic = (PREP / 'edge_logic.py.txt').read_text()
header = '''"""Extract fixed edge obligations from already completed FREE65 negatives.

No feasibility query or classifier is invoked. The only new mathematical
evaluation is bounded substitution of two inherited scalar carry formulas
for a requested, already negative state. Saved missing edges and shorter
negative labels remain explicit finite-proof obligations. Unknown or live
targets are never reclassified. Execution requires independent activation.
"""
from pathlib import Path
from collections import Counter
import argparse
import hashlib
import json
import os
import re
import stat
import sys
import time
ROOT = Path('/workspace/scratch/494839441414')
PREP = ROOT / 'frontier_free65_edge_preparation'
OUTPUT = ROOT / 'frontier_free65_edge_execution01'
BINDINGS = PREP / 'BINDINGS.json'
ACTIVATION = PREP / 'ACTIVATION.json'
SOURCE = PREP / 'extract_free65_edges.py'
LIMITS = {'worker_wall_seconds': 110, 'host_wall_seconds': 120,
          'address_space_bytes': 2147483648, 'aggregate_output_bytes': 268435456,
          'nodes': 250000, 'links': 500000,
          'input_file_bytes': 67108864, 'input_line_bytes': 4194304,
          'input_total_bytes': 536870912}
META_KEYS = ('flat', 'leftRows', 'firstBase', 'firstDelta', 'twoBase',
             'twoDelta', 'thirdBase', 'thirdDelta', 'lateBase', 'resume0',
             'resume1', 'stops', 'oldLateLevels', 'selectedLateDelta')
'''
shared = old_worker[old_worker.index('\ndef pin(raw):'):old_worker.index('\ndef forced_key(')]
shared = replace_once(shared, "'schema': 'p196-selected16-early-saved-graph-extraction-v1'", "'schema': 'p196-free65-negative-edge-obligation-extraction-v1'")
shared = replace_once(shared, "'status': 'COMPLETE_SAVED_GRAPH_WITH_EXPLICIT_PROVIDER_OBLIGATIONS'", "'status': 'COMPLETE_EDGE_OBLIGATIONS_WITH_EXPLICIT_PROVIDER_GAPS'")
shared = replace_once(shared, "'query_calls': 0, 'transition_evaluations': 0,", "'feasibility_query_calls': 0, 'classification_updates': 0,\n                  'full_partialEdgeB_evaluator_invocations': 0,\n                  'fixed_scalar_edge_substitutions': self.counts['fixed_scalar_edge_substitutions'],")
shared = replace_once(shared, "'qualification': 'Saved-record extraction only. Every external label remains a proof-provider obligation; no original15 exclusion or arbitrary incoming membership is established.'", "'qualification': 'Completed negative labels are copied unchanged. Two bounded fixed scalar equations are substituted per expanded node. Every absent saved edge and shorter external label remains a finite-proof obligation. No unknown or positive state is classified; no whole-cap or original15 exclusion is established.'")
shared = replace_once(shared, "'schema': 'p196-selected16-early-extraction-failure-v1'", "'schema': 'p196-free65-edge-obligation-extraction-failure-v1'")
shared = replace_once(shared, "'no_query_or_transition_evaluation': True,", "'feasibility_query_calls': 0, 'classification_updates': 0,\n                     'full_partialEdgeB_evaluator_invocations': 0,\n                     'fixed_scalar_edge_substitutions': self.counts['fixed_scalar_edge_substitutions'],")
tail = old_worker[old_worker.index('\ndef main():'):]
tail = replace_once(tail, "expected_keys = set(META_KEYS) | {'candidate_records'} | {'forced_' + str(t) for t in range(22, 25)} | {'future_' + str(t) for t in range(25, 54)}", "expected_keys = set(META_KEYS)")
tail = replace_once(tail, "'query_calls': 0, 'transition_evaluations': 0", "'feasibility_query_calls': 0, 'classification_updates': 0,\n                         'fixed_scalar_edge_substitutions': 'PENDING_BOUNDED_EXTRACTION'")
worker = header + '\n' + shared + '\n' + logic + '\n' + tail
runner = old_runner.replace('frontier_selected16_early_graph_preparation', 'frontier_free65_edge_preparation').replace('frontier_selected16_early_graph_host01', 'frontier_free65_edge_host01').replace('frontier_selected16_early_graph_execution01', 'frontier_free65_edge_execution01').replace('extract_selected16.py', 'extract_free65_edges.py').replace('p196-selected16-early-extractor-host', 'p196-free65-edge-extractor-host').replace('SAVED_GRAPH_EXTRACTION_COMPLETE', 'EDGE_OBLIGATION_EXTRACTION_COMPLETE')
ast.parse(worker)
ast.parse(runner)
for path in (ROOT / 'frontier_free65_edge_host01', ROOT / 'frontier_free65_edge_execution01', PREP / 'ACTIVATION.json'):
    assert not path.exists() and not path.is_symlink(), 'New execution and activation must remain absent'
worker_pin = save('extract_free65_edges.py', worker)
runner_pin = save('run_once.py', runner)
save('history/extract_selected16.py', old_worker)
save('history/run_once.py', old_runner)
save('WORKER_WHOLE_INVERSE.json', inverse(old_worker, worker))
save('RUNNER_WHOLE_INVERSE.json', inverse(old_runner, runner))
old_bindings = json.loads((ROOT / 'semantic_third79_controls/DRIVER_BINDINGS.json').read_text())
input_keys = ['flat', 'leftRows', 'firstBase', 'firstDelta', 'twoBase', 'twoDelta', 'thirdBase', 'thirdDelta', 'lateBase', 'resume0', 'resume1']
inputs = {}
for name in input_keys:
    desc, = [value for value in old_bindings['inputs'] if value['argument'] == name]
    inputs[name] = {key: value for key, value in desc.items() if key != 'argument'}
for name, path in [
        ('stops', ROOT / 'frontier_selected16_inherited_late_providers/PROVIDER_STATES.json'),
        ('oldLateLevels', ROOT / 'frontier_terminal65_negative_certificate/NEGATIVE_LEVELS.json'),
        ('selectedLateDelta', ROOT / 'semantic_third79_certificate_preparation/late_delta_selection/RESULT.json')]:
    inputs[name] = {'path': str(path), 'pin': pin(path.read_bytes()), 'json_field': None}
checked_inputs = []
for name, desc in inputs.items():
    path = Path(desc['path'])
    assert path.resolve(strict=True) == path
    assert pin(path.read_bytes()) == desc['pin'], name
    checked_inputs.append({'name': name, **desc, 'whole_hash_match': True})
config = {'schema': 'p196-free65-edge-obligation-bindings-v1', 'ready': False,
          'status': 'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_NOT_INVOKED',
          'worker': worker_pin, 'runner': runner_pin,
          'output': str(ROOT / 'frontier_free65_edge_execution01'),
          'host_output': str(ROOT / 'frontier_free65_edge_host01'),
          'limits': old_config['limits'], 'inputs': inputs,
          'source_review': None, 'control_review': None,
          'phase_range': [25, 65], 'initial_free65_states': 3971, 'initial_phase53_states': 227,
          'feasibility_query_calls': 0, 'classification_updates': 0,
          'full_partialEdgeB_evaluator_invocations': 0, 'Lean_invocations': 0,
          'qualification': 'Inert bounded edge-obligation extraction. Fixed scalar substitutions are explicitly authorized only by a future independent activation. No original query, state classification, guard strengthening, source compilation or payload action is performed.'}
bindings_pin = save('BINDINGS.json', config)
save('ACTIVATION_TEMPLATE.json', {'schema': 'p196-free65-edge-extraction-activation-v1', 'ready': False,
     'bindings': bindings_pin, 'source': worker_pin, 'runner': runner_pin,
     'source_review': None, 'control_review': None, 'status': 'INERT_NOT_AUTHORIZED_TO_EXECUTE'})
boundary = {'schema': 'p196-free65-edge-obligation-boundary-v1',
            'status': 'FROZEN_SOURCE_ONLY_EXTRACTION_NOT_INVOKED', 'worker': worker_pin,
            'runner': runner_pin, 'bindings': bindings_pin, 'inputs': inputs,
            'limits': old_config['limits'],
            'scope': {'initial_missing_free65': 3971, 'initial_missing_phase53': 227,
                      'already_bound_late65_states': 2, 'range': [25, 65],
                      'original_partial_histories': ['resume0', 'resume1'],
                      'forbidden_actions': ['feasibility query', 'new state classification', 'old query replay', 'incoming enumeration', 'native or Lean invocation']},
            'allowed_new_evaluation': 'At most two explicit fixed scalar carry substitutions per selected already-negative state; immutable saved target indices are copied. No full transition-predicate evaluator or search function is imported or invoked.',
            'unknown_safety': 'Missing classifications and positive targets are retained explicitly. Missing saved edges remain complete finite implication obligations, never proofs.',
            'early_interface': {'source': 'fd61c382a81f78e343d72d8904cb375bd44f09b1',
                                'checker': 'guardedTripleForestStepClaim', 'gate': 'true',
                                'actual_sequence': '2f0f1da5ac4ee79e132e155a29d10189da0613cf'},
            'late_interface': {'forest': 'W20ScalarT240.Terminal53Stronger79LateDelta.forests',
                               'steps': 'W20ScalarT240.Terminal53Stronger79LateDelta.steps',
                               'empty65': 'W20ScalarT240.Terminal53Stronger79LateDelta.empty65',
                               'same_carry_consumer': 'd61c982b003c8807c2896e6b47460eea72e40b19'},
            'independent_source_history': {'selected16_control_peer': '88ae4214e195d928b0b0accb30999cca62e31e8b',
                                           'selected16_custody': '9cf1103c28a14742896f732fab6ed9ff2329892d',
                                           'frozen_provider_map': '34d38604c35333c876ad1c2b9e2154d9ab104231'},
            'original_qualification': {'resume0': 'RSS_UNOBSERVABLE; original completed classifications retained, no host PASS claim',
                                       'resume1': 'PASS_PARTIAL; complete exported masks only, interrupted entry is not negative'},
            'command_after_review_only': 'python3 ' + str(PREP / 'run_once.py') + ' --activation-pin <exact-reviewed-activation-git-id>',
            'current_activation': 'ABSENT', 'query_calls_during_preparation': 0, 'edge_substitutions_during_preparation': 0}
save('BOUNDARY.json', boundary)
def blocks(source):
    tree = ast.parse(source)
    values = {}
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            values[node.name] = ast.get_source_segment(source, node)
            if isinstance(node, ast.ClassDef):
                for child in node.body:
                    if isinstance(child, ast.FunctionDef):
                        values[node.name + '.' + child.name] = ast.get_source_segment(source, child)
    return values
wb, rb, ow, orun = blocks(worker), blocks(runner), blocks(old_worker), blocks(old_runner)
records = []
for kind, current, prior in [('worker', wb, ow), ('runner', rb, orun)]:
    for name, full in current.items():
        records.append({'source': kind, 'name': name, 'full': full, 'pin': pin(full),
                        'predecessor_full': prior.get(name), 'predecessor_pin': pin(prior[name]) if name in prior else None,
                        'unchanged_from_predecessor': full == prior.get(name)})
save('COMPLETE_PYTHON_API.json', {'schema': 'p196-free65-complete-python-source-blocks-v1',
                               'records': records, 'worker': worker_pin, 'runner': runner_pin})
static = {'schema': 'p196-free65-inert-author-static-comparison-v1',
          'worker_AST': 'PARSE_ONLY_PASS', 'runner_AST': 'PARSE_ONLY_PASS',
          'inputs': checked_inputs, 'complete_blocks': len(records),
          'unchanged_worker_blocks': [name for name, full in wb.items() if full == ow.get(name)],
          'unchanged_runner_blocks': [name for name, full in rb.items() if full == orun.get(name)],
          'whole_worker_inverse': 'EXACT', 'whole_runner_inverse': 'EXACT',
          'host_output_absent': True, 'worker_output_absent': True, 'activation_absent': True,
          'worker_imports_or_calls': 0, 'business_logic_calls': 0, 'edge_substitutions': 0,
          'query_calls': 0, 'native_calls': 0}
save('STATIC_COMPARISON.json', static)
print(json.dumps({'worker': worker_pin, 'runner': runner_pin, 'bindings': bindings_pin,
                  'inputs': len(inputs), 'full_blocks': len(records),
                  'new_sources_not_invoked': True}, indent=2))
