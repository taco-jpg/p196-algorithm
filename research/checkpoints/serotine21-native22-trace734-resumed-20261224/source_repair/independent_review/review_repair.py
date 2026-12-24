#!/usr/bin/env python3
"""Independently compare the frozen repair with the exact failed artifact. No Lean."""
from pathlib import Path
import argparse
import difflib
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ORIGINAL = ROOT / 'actual_run51667493872/artifact/sources/SavedRup19528_19591OriginalTrace.lean.txt'
ORIGINAL_SHA = '430dd03685808ef327e9a62d6e67a2902cbc57769ed1e3eaf117a71772f8f771'
NAMESPACE = 'Agent104.DFASafety.Native22Refutation.SavedRup19528_19591OriginalTrace.'
ACTION = 'Std.Tactic.BVDecide.LRAT.Action.addRup'
INT_ACTION = 'Std.Tactic.BVDecide.LRAT.IntAction'
DECODE = 'c.toList.map (fun l => (l.natAbs - 1, decide (0 < l)))'
DOC = '/-- Existing two accepted prior-hint ranges restricted to the same owned interval. -/'

def h(data):
    return hashlib.sha256(data).hexdigest()

def pin(path):
    b = path.read_bytes()
    return {'path': str(path), 'bytes': len(b), 'sha256': h(b)}

def headers(text, kind):
    result = []
    for m in re.finditer(r'^' + kind + r'\s+(\w+)\b', text, re.M):
        end = text.index(':=', m.start())
        result.append((m.group(1), text[m.start():end]))
    return result

def definitions(text):
    return {m.group(1): m.group(0) for m in re.finditer(
        r'^def (traceClause\d+) : CNF\.Clause Nat :=\n(?:[^\n]+\n){3}', text, re.M)}

ap = argparse.ArgumentParser()
ap.add_argument('candidate', type=Path)
ap.add_argument('--expected-sha256', required=True)
args = ap.parse_args()
original_pin = pin(ORIGINAL)
candidate_pin = pin(args.candidate)
assert original_pin['sha256'] == ORIGINAL_SHA and original_pin['bytes'] == 620934
assert candidate_pin['sha256'] == args.expected_sha256
old = ORIGINAL.read_text()
new = args.candidate.read_text()

old_theorems = headers(old, 'theorem')
new_theorems = headers(new, 'theorem')
assert len(old_theorems) == 734 and old_theorems == new_theorems
old_defs = definitions(old)
new_defs = definitions(new)
assert len(old_defs) == 64 and list(old_defs) == list(new_defs)
assert headers(old, 'def') == headers(new, 'def')
assert set(old_defs) == {'traceClause' + str(i) for i in range(19528, 19592)}
endpoint_path = ROOT / 'actual_run51667493872/artifact/controls/endpoint_names.json'
endpoints = json.loads(endpoint_path.read_text())
assert endpoints == [NAMESPACE + n for n, _ in old_theorems]
assert len(set(endpoints)) == 734

part_path = HERE / 'inputs/Part000.lean.txt'
part_pin = pin(part_path)
assert part_pin['sha256'] == '7ea56d2d59af94acd38981f4465826ecb1b881628e0536d1ae81bbd7047415fa'
part = part_path.read_text()
blocks = {m.group(1): m.group(2).splitlines() for m in re.finditer(
    r'^def (traceBlock\d+) : List Std\.Tactic\.BVDecide\.LRAT\.IntAction := \[\n(.*?)\n\]',
    part, re.M | re.S)}
assert all(len(v) == 256 for v in blocks.values())
action_source = (HERE / 'inputs/Actions.lean.txt').read_text()
assert 'inductive Action (β : Type u) (α : Type v)' in action_source
assert '| addRup (id : Nat) (c : β) (rupHints : Array Nat)' in action_source
assert 'abbrev IntAction : Type := Action (Array Int) Nat' in action_source

normal = new
bindings = []
for name, previous in old_defs.items():
    repaired = new_defs[name]
    sid = int(name.removeprefix('traceClause'))
    ol = previous.splitlines()
    nl = repaired.splitlines()
    assert len(ol) == 4 and len(nl) == 4
    assert ol[0] == nl[0] and ol[3] == nl[3] == '  | _ => []'
    match = re.fullmatch(r'  match (traceBlock\d+)\[(\d+)\]\? with', ol[1])
    assert match
    block, index_s = match.groups()
    index = int(index_s)
    raw_scrutinee = block + '[' + index_s + ']?'
    typed_match = '  match (' + raw_scrutinee + ' : Option ' + INT_ACTION + ') with'
    assert nl[1] == typed_match
    original_pattern = '  | some (.addRup _ c _) => ' + DECODE
    qualified_pattern = '  | some (' + ACTION + ' _ c _) => ' + DECODE
    assert ol[2] == original_pattern and nl[2] == qualified_pattern
    assert previous != repaired
    exact_action = blocks[block][index].strip().rstrip(',')
    action_match = re.fullmatch(r'\.addRup (\d+) #\[([^\]]*)\] #\[([^\]]*)\]', exact_action)
    assert action_match and int(action_match[1]) == sid
    literals = [int(x.strip()) for x in action_match[2].split(',')]
    hints = [int(x.strip()) for x in action_match[3].split(',')]
    assert all(x != 0 for x in literals)
    theorem = re.search(r'^theorem traceAction' + str(sid) + r'_binding :\n    ([^\n]+) := by\n  rfl', new, re.M)
    assert theorem and theorem[1] == raw_scrutinee + ' = some (' + exact_action + ')'
    assert normal.count(repaired) == 1
    normal = normal.replace(repaired, previous, 1)
    bindings.append({'saved_action_id': sid, 'learned_ordinal': sid - 19463,
        'trace_block': block, 'block_offset': index,
        'global_trace_index': int(block.removeprefix('traceBlock')) * 256 + index,
        'accepted_action_text_sha256': h(exact_action.encode()),
        'original_learned_literals': literals,
        'unchanged_decoded_literals': [[abs(v) - 1, v > 0] for v in literals],
        'original_raw_hint_count': len(hints),
        'hint_order_and_signs_equal_original_trace_statement': True,
        'explicit_option_type_added': True, 'constructor_fully_qualified': True,
        'fallback_unchanged': True, 'literal_decode_bytes_unchanged': True})

ordinary_doc = DOC.replace('/--', '/-', 1)
assert old.count(DOC) == 1
assert new.count(ordinary_doc) == 1 and new.count(DOC) == 0
assert normal.count(ordinary_doc) == 1
normal = normal.replace(ordinary_doc, DOC, 1)
assert normal == old, 'A source change exists outside the64 checked decoders and the doc-only repair.'
assert not re.search(r'\b(sorry|admit|axiom)\b', new)
assert re.findall(r'^import .+$', old, re.M) == re.findall(r'^import .+$', new, re.M)
assert re.findall(r'^set_option .+$', old, re.M) == re.findall(r'^set_option .+$', new, re.M)
aggregate_headers = {n: header for n, header in new_theorems if n in ['owned_hints_prior', 'owned_local_claims']}
assert len(aggregate_headers) == 2
for header in aggregate_headers.values():
    assert '(j : Fin 11649)' in header and '65 ≤ j.val' in header and 'j.val < 129' in header

delta = ''.join(difflib.unified_diff(old.splitlines(keepends=True), new.splitlines(keepends=True),
    fromfile='original-artifact/430dd036/SavedRup19528_19591OriginalTrace.lean',
    tofile='reviewed-candidate/' + candidate_pin['sha256'] + '/SavedRup19528_19591OriginalTrace.lean'))
diff_path = HERE / 'reviewed_source.diff'
diff_path.write_text(delta)
mapping_path = HERE / 'decoder_bindings.json'
mapping_path.write_text(json.dumps({'schema': 'p196-734-repair64-original-decoder-bindings-v1',
    'original_source_sha256': original_pin['sha256'], 'candidate_source_sha256': candidate_pin['sha256'],
    'accepted_part000': part_pin, 'bindings': bindings}, indent=2) + '\n')
headers_bytes = json.dumps(old_theorems, ensure_ascii=False, separators=(',', ':')).encode()
report = {'schema': 'p196-serotine21-independent734-source-repair-review-v1',
    'status': 'PASS_STATIC_SOURCE_REPAIR_REVIEW',
    'original_source': original_pin, 'candidate_source': candidate_pin,
    'original_run_id': 51667493872,
    'original_compile_log': pin(ROOT / 'actual_run51667493872/original_compile.log'),
    'accepted_api_intake': pin(HERE / 'api_intake.json'),
    'changes': {'decoder_definitions': 64, 'doc_only_change': 'One-character declaration-doc to ordinary-comment conversion before unchanged open command.',
                'all_other_source_bytes_preserved': True},
    'public_theorems': {'count': 734, 'names_order_and_complete_type_text_identical': True,
                        'all_proof_bodies_identical': True,
                        'statement_inventory_sha256': h(headers_bytes), 'endpoint_names_file': pin(endpoint_path),
                        'duplicate_names': 0},
    'public_definitions': {'count': 64, 'names_and_declared_types_identical': True,
                          'same_original_index_for_each': True, 'same_literal_sign_and_variable_decode': True,
                          'same_fallback': True},
    'aggregate_headers': aggregate_headers,
    'dependency_imports_unchanged': True, 'compiler_options_unchanged': True,
    'sorry_admit_axiom_tokens': 0,
    'decoder_data': pin(mapping_path), 'diff': pin(diff_path), 'review_script': pin(Path(__file__)),
    'native_invocations': 0, 'remote_writes': 0, 'original_artifact_edits': 0,
    'new_proof_acceptance': False, 'candidate_compile_status': 'NOT_EXECUTED_BY_REVIEWER',
    'qualification': 'Static source preservation and actual API/data compatibility review. A successful strict compile, same-object replay and imported audit remain necessary; this review is not an acceptance claim.'}
report_path = HERE / 'final_source_review.json'
report_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')
print(json.dumps({'report': pin(report_path), 'diff': pin(diff_path), 'decoder_data': pin(mapping_path)}, indent=2))
