"""Author and statically validate inert sources; never import or run a worker."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import shutil

ROOT = Path('/workspace/scratch/494839441414')
OLD = ROOT / 'frontier_free65_edge_preparation'
PREP = ROOT / 'frontier_free65_edge_resume_preparation'
CUSTODY = ROOT / 'frontier_free65_edge_partial_custody'


def pin(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def stream_pin(path):
    size = path.stat().st_size
    git = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
    sha = hashlib.sha256()
    total = 0
    with path.open('rb') as handle:
        for block in iter(lambda: handle.read(1048576), b''):
            git.update(block)
            sha.update(block)
            total += len(block)
    assert total == size
    return {'git_blob': git.hexdigest(), 'bytes': size, 'sha256': sha.hexdigest()}


def write(name, raw):
    if not isinstance(raw, bytes):
        raw = raw.encode() if isinstance(raw, str) else (json.dumps(raw, indent=2, ensure_ascii=False) + '\n').encode()
    path = PREP / name
    path.parent.mkdir(parents=True, exist_ok=True)
    assert not path.exists(), name
    path.write_bytes(raw)
    return pin(raw)


def inverse(before, after):
    edits = []
    for tag, a, b, c, d in difflib.SequenceMatcher(None, before, after, autojunk=False).get_opcodes():
        if tag != 'equal':
            edits.append({'old_start': a, 'old_end': b, 'new_start': c, 'new_end': d,
                          'old': before[a:b], 'new': after[c:d]})
    rebuilt = before
    for item in reversed(edits):
        assert rebuilt[item['old_start']:item['old_end']] == item['old']
        rebuilt = rebuilt[:item['old_start']] + item['new'] + rebuilt[item['old_end']:]
    assert rebuilt == after
    restored = after
    for item in reversed(edits):
        assert restored[item['new_start']:item['new_end']] == item['new']
        restored = restored[:item['new_start']] + item['old'] + restored[item['new_end']:]
    assert restored == before
    return {'schema': 'p196-complete-source-whole-inverse-v1', 'before': pin(before),
            'after': pin(after), 'edits': edits, 'forward_exact': True, 'inverse_exact': True}


def blocks(text):
    lines = text.splitlines(keepends=True)
    tree = ast.parse(text)
    result = {}
    def visit(node, prefix):
        for child in ast.iter_child_nodes(node):
            if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                name = prefix + child.name
                start = sum(len(line) for line in lines[:child.lineno - 1])
                end = sum(len(line) for line in lines[:child.end_lineno])
                full = text[start:end]
                result[name] = {'name': name, 'kind': type(child).__name__, 'full': full,
                                'pin': pin(full), 'start_character': start, 'end_character': end}
                visit(child, name + '.')
    visit(tree, '')
    return result


old_worker = (OLD / 'extract_free65_edges.py').read_text()
old_runner = (OLD / 'run_once.py').read_text()
old_bindings_raw = (OLD / 'BINDINGS.json').read_bytes()
old_bindings = json.loads(old_bindings_raw)
old_activation_raw = (OLD / 'ACTIVATION.json').read_bytes()
assert pin(old_worker) == old_bindings['worker']
assert pin(old_runner) == old_bindings['runner']
assert pin(old_activation_raw)['git_blob'] == '518aacb9e07207ed601f2e50b87ab0789b5b58cc'
history_text = (PREP / 'history_logic.py.txt').read_text()
tail_text = (PREP / 'continuation_tail.py.txt').read_text()
start = old_worker.index("    records = data['stops']['records']", old_worker.index('def extract(session):'))
end = old_worker.index('\n\ndef main():', start)
worker = old_worker[:start] + tail_text.rstrip() + '\n' + old_worker[end:]
worker = worker.replace('\n\ndef extract(session):', '\n\n' + history_text.rstrip() + '\n\n\ndef extract(session):', 1)
replacements = [
    ("PREP = ROOT / 'frontier_free65_edge_preparation'", "PREP = ROOT / 'frontier_free65_edge_resume_preparation'"),
    ("OUTPUT = ROOT / 'frontier_free65_edge_execution01'", "OUTPUT = ROOT / 'frontier_free65_edge_resume_execution01'"),
    ("SOURCE = PREP / 'extract_free65_edges.py'", "SOURCE = PREP / 'continue_free65_edges.py'"),
    ("'input_file_bytes': 67108864", "'input_file_bytes': 268435456"),
    ("'resume1', 'stops', 'oldLateLevels', 'selectedLateDelta')", "'resume1', 'stops', 'oldLateLevels', 'selectedLateDelta',\n             'priorHost', 'priorInspection')\nSTREAM_KEYS = ('prior_nodes', 'prior_branches', 'prior_providers')"),
    ("LIMITS['aggregate_output_bytes'] - 131072", "LIMITS['aggregate_output_bytes'] - 262144"),
    ("expected_keys = set(META_KEYS)", "expected_keys = set(META_KEYS) | set(STREAM_KEYS)"),
    ("'p196-free65-negative-edge-obligation-extraction-v1'", "'p196-free65-compact-negative-edge-continuation-v1'"),
    ("'p196-free65-edge-obligation-extraction-failure-v1'", "'p196-free65-compact-edge-continuation-failure-v1'"),
    ("'fixed_scalar_edge_substitutions': 'PENDING_BOUNDED_EXTRACTION'", "'fixed_scalar_edge_substitutions': 'PENDING_ONLY_UNWRITTEN_NODE_OBLIGATIONS',\n                         'previous_failed_extraction': config['previous_extraction']"),
]
for before, after in replacements:
    assert worker.count(before) == 1, before
    worker = worker.replace(before, after, 1)
worker = worker.replace('"""Extract fixed edge obligations from already completed FREE65 negatives.\n',
    '"""Continue only unwritten fixed edge obligations from retained FREE65 negatives.\n', 1)
runner = old_runner.replace('frontier_free65_edge_preparation', 'frontier_free65_edge_resume_preparation')
runner = runner.replace('frontier_free65_edge_execution01', 'frontier_free65_edge_resume_execution01')
runner = runner.replace('frontier_free65_edge_host01', 'frontier_free65_edge_resume_host01')
runner = runner.replace("'extract_free65_edges.py'", "'continue_free65_edges.py'")
runner = runner.replace('p196-free65-edge-extractor-host-', 'p196-free65-compact-continuation-host-')
worker_pin = write('continue_free65_edges.py', worker)
runner_pin = write('run_once.py', runner)
write('history/extract_free65_edges.py', old_worker)
write('history/run_once.py', old_runner)
write('history/BINDINGS.json', old_bindings_raw)
write('history/ACTIVATION.json', old_activation_raw)
worker_inverse = inverse(old_worker, worker)
runner_inverse = inverse(old_runner, runner)
write('WORKER_WHOLE_INVERSE.json', worker_inverse)
write('RUNNER_WHOLE_INVERSE.json', runner_inverse)
report_raw = (CUSTODY / 'PARTIAL_INSPECTION.json').read_bytes()
report = json.loads(report_raw)
host_path = ROOT / 'frontier_free65_edge_host01' / 'PROCESS.json'
host_raw = host_path.read_bytes()
assert pin(host_raw) == report['host_process']
bindings = json.loads(old_bindings_raw)
bindings['schema'] = 'p196-free65-compact-continuation-bindings-v1'
bindings['status'] = 'INERT_COMPACT_CONTINUATION_SOURCE_ONLY_NOT_INVOKED'
bindings['worker'] = worker_pin
bindings['runner'] = runner_pin
bindings['output'] = str(ROOT / 'frontier_free65_edge_resume_execution01')
bindings['host_output'] = str(ROOT / 'frontier_free65_edge_resume_host01')
bindings['limits']['input_file_bytes'] = 268435456
bindings['inputs']['priorHost'] = {'path': str(host_path), 'pin': pin(host_raw), 'json_field': None}
bindings['inputs']['priorInspection'] = {'path': str(CUSTODY / 'PARTIAL_INSPECTION.json'), 'pin': pin(report_raw), 'json_field': None}
for key, name in [('prior_nodes', 'NODES.jsonl'), ('prior_branches', 'BRANCHES.jsonl'),
                  ('prior_providers', 'EXTERNAL_PROVIDERS.jsonl')]:
    bindings['inputs'][key] = {'path': str(ROOT / 'frontier_free65_edge_execution01' / name),
                             'pin': report['line_reports'][name]['original'], 'json_field': None,
                             'format': 'strict_complete_json_lines'}
bindings['previous_extraction'] = {
    'worker': old_bindings['worker'], 'runner': old_bindings['runner'],
    'bindings': pin(old_bindings_raw), 'activation': pin(old_activation_raw),
    'host_process': pin(host_raw), 'inspection': pin(report_raw),
    'status': 'ORIGINAL_BYTES_RETAINED_NOT_ADOPTED', 'termination': 'AGGREGATE_OUTPUT_LIMIT',
    'complete_nodes': 141284, 'complete_branches': 282568, 'pending_requests': 18245,
    'original_partial_lines': 0, 'old_scalar_substitutions_repeated': 0,
    'custody_handoff': 'e8a51ca3fbd973ebb9fc0570f91c6986825a572f',
    'custody_physical_index': 'b470d5e37dde5b6f0b3f9d4050f44dcde3594a6b',
    'custody_original_index': '7038c884fd8b1cde7f743163291b3621da7adba6'}
bindings['counter_scope'] = 'nodes/links/requested_nodes caps apply only to this distinct continuation; authenticated prior 141284/282568 records are retained and skipped, not counted as new substitutions'
bindings['qualification'] = ('Inert source-only preparation. A separate reviewed activation is required. All old complete records are reused unchanged; only the 18245 recorded pending requests and their unwritten descendants may receive fixed scalar edge obligations. No feasibility call or classification update is permitted. The original failed extraction is not adopted as a complete graph.')
input_checks = []
for key, desc in bindings['inputs'].items():
    actual = stream_pin(Path(desc['path']))
    assert actual == desc['pin'], key
    input_checks.append({'key': key, 'expected': desc['pin'], 'actual': actual, 'pass': True})
input_bytes = sum(item['actual']['bytes'] for item in input_checks)
assert input_bytes <= bindings['limits']['input_total_bytes']
assert len(bindings['inputs']) == 19
assert all(not (ROOT / name).exists() for name in ('frontier_free65_edge_resume_execution01', 'frontier_free65_edge_resume_host01'))
assert not (PREP / 'ACTIVATION.json').exists()
bindings_pin = write('BINDINGS.json', bindings)
progress = {'schema': 'p196-free65-compact-continuation-progress-boundary-v1',
            'original_host': pin(host_raw), 'inspection': pin(report_raw),
            'original_node_records': 141284, 'original_branch_records': 282568,
            'original_provider_records': 9990, 'original_pending_requests': 18245,
            'partial_lines': 0, 'incomplete_source_pairs': 0,
            'prior_phase_counts': report['node_phase_counts'],
            'prior_dispositions': report['branch_dispositions'],
            'known_original_stop': report['line_reports']['NODES.jsonl']['last_complete_record']['state'],
            'no_old_formula_replay': True, 'status': 'PREPARATION_ONLY_NOT_INVOKED'}
write('PROGRESS_BOUNDARY.json', progress)
old_wb, wb = blocks(old_worker), blocks(worker)
old_rb, rb = blocks(old_runner), blocks(runner)
unchanged_worker = [name for name in old_wb if name in wb and old_wb[name]['full'] == wb[name]['full']]
unchanged_runner = [name for name in old_rb if name in rb and old_rb[name]['full'] == rb[name]['full']]
assert all(name in unchanged_worker for name in ('decimal_exit', 'fixed_two_edges', 'mask_segments',
    'merge_completed', 'negative_at', 'full_state', 'Session.metadata', 'Session.lines',
    'Session.budget', 'Session.close', 'Session.flush'))
assert all(name in unchanged_runner for name in ('require', 'strict_json', 'pin', 'read_control',
    'pin_file', 'write_receipt', 'limits', 'current_output_bytes'))
assert 'fixed_two_edges(' not in history_text
assert worker.count('fixed_two_edges(stages, edges, data[\'leftRows\'], key, low_cache)') == 1
assert 'if key in old_nodes or key in old_provider_done:' in worker
own_api = {'schema': 'p196-free65-compact-continuation-full-python-api-v1',
           'worker': worker_pin, 'runner': runner_pin, 'worker_blocks': list(wb.values()),
           'runner_blocks': list(rb.values()), 'unchanged_worker_blocks': unchanged_worker,
           'unchanged_runner_blocks': unchanged_runner, 'native_status': 'NOT_INVOKED'}
write('COMPLETE_PYTHON_API.json', own_api)
reference_raw = (OLD / 'COMPLETE_REFERENCE_API.json').read_bytes()
write('COMPLETE_REFERENCE_API.json', reference_raw)
write('CURRENT_REFERENCE_QUALIFICATIONS.json', {
    'source_bytes_and_called_types': 'UNCHANGED_FROM_COMPLETE_REFERENCE_API',
    'ActualGuardedTripleReuse': {'source': '68f2ccd93e34cb2604b9767fa0ab24c0bd3bdd81',
                               'independent_peer': 'c5f048fb4dc6193139339b4864d1983c725a74b6',
                               'source_status': 'SOURCE_PEER_CLOSED_NATIVE_NOT_INVOKED'},
    'Terminal22Selected16InheritedLate65': {'source': 'ef0f6d7b8b170e1c206ea907206c972acb357b71',
                                         'independent_peer': 'e83110ebc58dd366ee1298a32fc0db5f037f6b30',
                                         'comparison': 'eda740b64f05f48cd82684f6d86c501b6cc2c609',
                                         'scope': 'Only two already-covered literal phase53 rows; no FREE65 exclusion'}})
boundary = {'schema': 'p196-free65-compact-continuation-preexecution-boundary-v1',
            'status': 'INERT_NOT_INVOKED_PENDING_INDEPENDENT_REVIEW', 'ready': False,
            'worker': worker_pin, 'runner': runner_pin, 'bindings': bindings_pin,
            'inputs': bindings['inputs'], 'input_count': 19, 'authenticated_input_bytes': input_bytes,
            'limits': bindings['limits'], 'counter_scope': bindings['counter_scope'],
            'previous_extraction': bindings['previous_extraction'],
            'fixed_formula_delta': 'NONE: complete decimal_exit and fixed_two_edges bodies are byte-exact',
            'input_cap_delta': 'Single streamed prior BRANCHES file is 195047323 bytes; file cap is explicitly raised from 64MiB to 256MiB. Aggregate input remains 512MiB.',
            'output_cap_delta': 'Aggregate remains exactly 256MiB. Worker payload reserve increases from 128KiB to 256KiB, leaving independent host/failure receipts room.',
            'recovery': 'Strict complete-line authentication; zero partial old lines and both old carry branches required. Original failed files remain immutable.',
            'compression': 'Raw original streams already have separately authenticated lossless gzip/base64 custody; this worker references those raw streams and emits only compact new records.',
            'stopping': 'No automatic retry. New partial output is retained, never adopted as complete. Every absent edge and external shorter provider remains an explicit proof obligation.',
            'forbidden_actions': ['feasibility search', 'state classification', 'old scalar substitution replay',
                                  'original endpoint acquisition', 'Lean invocation', 'native or workflow mutation'],
            'result_scope': 'Completed finite edge-obligation extraction only; not a whole-cap exclusion or a Lean certificate.'}
write('BOUNDARY.json', boundary)
write('ACTIVATION_TEMPLATE.json', {'schema': 'p196-free65-compact-continuation-activation-v1',
    'ready': False, 'source': worker_pin, 'runner': runner_pin, 'bindings': bindings_pin,
    'source_review': None, 'control_review': None, 'status': 'NOT_AUTHORIZED_NOT_INVOKED'})
comparison = {'schema': 'p196-free65-compact-continuation-static-comparison-v1', 'pass': True,
              'worker': worker_pin, 'runner': runner_pin, 'bindings': bindings_pin,
              'whole_worker_inverse': {'edits': len(worker_inverse['edits']), 'forward': True, 'inverse': True},
              'whole_runner_inverse': {'edits': len(runner_inverse['edits']), 'forward': True, 'inverse': True},
              'input_checks': input_checks, 'input_bytes': input_bytes,
              'full_worker_blocks': len(wb), 'full_runner_blocks': len(rb),
              'unchanged_worker_blocks': unchanged_worker, 'unchanged_runner_blocks': unchanged_runner,
              'AST_parse_only': True, 'worker_or_runner_imported': False, 'worker_or_runner_invoked': False,
              'scalar_substitution_calls': 0, 'classification_updates': 0,
              'fresh_output_and_activation_absent': True}
write('STATIC_COMPARISON.json', comparison)
print(json.dumps({'worker': worker_pin, 'runner': runner_pin, 'bindings': bindings_pin,
                  'input_count': 19, 'input_bytes': input_bytes,
                  'worker_blocks': len(wb), 'runner_blocks': len(rb),
                  'unchanged_worker_blocks': len(unchanged_worker), 'unchanged_runner_blocks': len(unchanged_runner),
                  'worker_inverse_regions': len(worker_inverse['edits']), 'runner_inverse_regions': len(runner_inverse['edits']),
                  'status': 'SOURCE_ONLY_AST_PARSE_PASS_NOT_INVOKED'}))
