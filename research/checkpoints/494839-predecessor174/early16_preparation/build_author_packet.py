"""Hash and describe inert sources/inputs. Never import or execute the extractor."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import shutil
import time

ROOT = Path('/workspace/scratch/494839441414')
P = ROOT / 'frontier_selected16_early_graph_preparation'
R = P / 'reference'
CHECKS = []
CREATED = []


def pin(raw):
    raw = bytes(raw)
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def pin_file(path):
    size = path.stat().st_size
    g = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
    h = hashlib.sha256()
    total = 0
    with path.open('rb') as f:
        for b in iter(lambda: f.read(1048576), b''):
            total += len(b)
            g.update(b)
            h.update(b)
    assert total == size
    return {'git_blob': g.hexdigest(), 'bytes': total, 'sha256': h.hexdigest()}


def check(name, value, detail=None):
    CHECKS.append({'name': name, 'pass': bool(value), 'detail': detail})
    if not value:
        raise AssertionError(name)


def save(name, value):
    path = P / name
    raw = (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as handle:
        handle.write(raw)
    CREATED.append(name)
    return pin(raw)


def inverse(old, new, label):
    a, b = old.decode(), new.decode()
    sm = difflib.SequenceMatcher(None, a.splitlines(keepends=True), b.splitlines(keepends=True), autojunk=False)
    al, bl = a.splitlines(keepends=True), b.splitlines(keepends=True)
    ao, bo = [0], [0]
    for line in al: ao.append(ao[-1] + len(line.encode()))
    for line in bl: bo.append(bo[-1] + len(line.encode()))
    records = []
    for tag, i, j, k, l in sm.get_opcodes():
        if tag == 'equal': continue
        records.append({'old_start_byte': ao[i], 'old_end_byte': ao[j],
                        'new_start_byte': bo[k], 'new_end_byte': bo[l],
                        'old': ''.join(al[i:j]), 'new': ''.join(bl[k:l])})
    forward, backward = old, new
    for x in reversed(records):
        forward = forward[:x['old_start_byte']] + x['new'].encode() + forward[x['old_end_byte']:]
        backward = backward[:x['new_start_byte']] + x['old'].encode() + backward[x['new_end_byte']:]
    check(label + '_whole_forward', forward == new)
    check(label + '_whole_inverse', backward == old)
    return {'schema': 'p196-exact-whole-source-region-inverse-v1',
            'prior': pin(old), 'current': pin(new), 'regions': records,
            'forward_and_inverse_verified': True,
            'qualification': 'Static byte reconstruction only; neither source was executed.'}


def definitions(path):
    raw = path.read_bytes()
    source = raw.decode()
    tree = ast.parse(source, filename=str(path))
    lines = raw.splitlines(keepends=True)
    offsets = [0]
    for line in lines: offsets.append(offsets[-1] + len(line))
    rows = []
    def visit(node, parents):
        for child in ast.iter_child_nodes(node):
            if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                names = parents + [child.name]
                start = offsets[child.lineno - 1] + child.col_offset
                end = offsets[child.end_lineno - 1] + child.end_col_offset
                body_start = offsets[child.body[0].lineno - 1] + child.body[0].col_offset
                full = raw[start:end]
                header, body = raw[start:body_start], raw[body_start:end]
                check('declaration_reconstruction:' + path.name + ':' + '.'.join(names), header + body == full)
                rows.append({'source_file': str(path.relative_to(P)), 'source': pin(raw),
                             'qualified_name': '.'.join(names), 'kind': type(child).__name__,
                             'start_byte': start, 'end_byte': end,
                             'full': full.decode(), 'header': header.decode(), 'body': body.decode(),
                             'full_pin': pin(full), 'header_pin': pin(header), 'body_pin': pin(body)})
                visit(child, names)
            else:
                visit(child, parents)
    visit(tree, [])
    return tree, rows


def main():
    started = time.monotonic()
    for dst, src in {
        'STRONGER79_DATA_PEER.json': ROOT / 'semantic_stronger79_data_review/REVIEW.json',
        'RECORD_PRODUCER.py': ROOT / 'semantic_stronger79_data_review/review_saved.py',
        'PRIOR_ROOT11_SELECTOR.py': ROOT / 'semantic_third79_certificate_preparation/root11_saved_frontier/select_root11_saved_frontier.py',
        'PRIOR_REVIEWED_RUNNER.py': ROOT / 'root_fourth_chosen_lift/run_once.py'
    }.items():
        target = R / dst
        with target.open('xb') as handle: handle.write(src.read_bytes())
        check('reference_exact:' + dst, target.read_bytes() == src.read_bytes())
    paths = {
        'comparison': ROOT / 'semantic_stronger79_data_review/COMPARISON.json',
        'decisions': ROOT / 'semantic_stronger79_data_review/DECISION_AND_ROOT_COMPARISON.json',
        'flat': ROOT / 'frontier_third_column_preparation/inputs/flat.json',
        'thirdBase': ROOT / 'root_third_column_execution/RESULT_DATA.json',
        'context_join': ROOT / 'semantic_selected220_same_context_cover/EXACT_SAVED_CONTEXT_JOIN.json',
        'context_records': ROOT / 'semantic_selected220_upstream_contract/SAME_CONTEXT_RECORDS.json',
        'terminal_frontier': ROOT / 'semantic_third79_certificate_preparation/root11_saved_frontier/RESULT.json',
        'provider_api': R / 'SELECTED220_COMPLETE_API.json',
        'provider_peer': R / 'SELECTED220_INDEPENDENT_PEER.json',
        'provider_source': R / 'Selected220Actual.lean.txt'
    }
    d = {k: json.loads(v.read_text()) for k, v in paths.items() if k != 'provider_source'}
    comp, details = d['comparison'], d['decisions']
    expected = {
        'comparison': {'git_blob': '258b9d2a2615b41ddde9d1f02250c9ae7a1ed5d6', 'bytes': 36752, 'sha256': '65cd1e84ad0fe2a06abce2278bc44deb5b9cb623d3d2a2b32d656175f1cd8f78'},
        'decisions': comp['decision_comparison'], 'flat': comp['inputs']['flat'],
        'thirdBase': comp['inputs']['thirdBase'],
        'context_join': {'git_blob': '45be193da6b007616ebdc4a5cdca57a7fc65def9', 'bytes': 109352, 'sha256': '9ac7cbc49500467fe41084459e3364544a38dc3b9b1281ca4c68e9e9f265b9ed'},
        'context_records': d['context_join']['prior_record_projection'],
        'terminal_frontier': d['context_records']['frontier'],
        'provider_api': {'git_blob': 'e92e78216cf94a0ce3f00b9472b022c3e994049d', 'bytes': 510903, 'sha256': 'adb7a1bc116353d8b376d1057eb3e3dde939163eb83127673c15cc20a42487fb'},
        'provider_peer': {'git_blob': '8475d3c5219aaa817cc66e2434aa53bc4fc33362', 'bytes': 2607, 'sha256': '7104dadc435ed09ae8a1a4b34e3d50a02e80bd5f609baca0503cb776dbc694e5'},
        'provider_source': {'git_blob': 'f90c7fa69bdf164fa8302122c7272b4893fdc7fa', 'bytes': 943, 'sha256': '39b2a061255641ea859b55b7ba04c6552de91b56434988274dac5a29575ef23e'}
    }
    candidate = details['candidate_comparison']
    paths['candidate_records'] = ROOT / 'semantic_stronger79_data_review' / candidate['path']
    expected['candidate_records'] = {k: candidate[k] for k in ('git_blob', 'bytes', 'sha256')}
    for row in comp['fresh_phases']:
        kind, t = row['kind'], row['phase']
        if (kind == 'forced' and 22 <= t <= 24) or (kind == 'future' and 25 <= t <= 53):
            key = kind + '_' + str(t)
            desc = row['comparisons']
            paths[key] = ROOT / 'semantic_stronger79_data_review' / desc['path']
            expected[key] = {k: desc[k] for k in ('git_blob', 'bytes', 'sha256')}
    check('exact_43_runtime_inputs', len(paths) == 43)
    inputs = {}
    for key, path in paths.items():
        observed = pin_file(path)
        check('whole_input_hash:' + key, observed == expected[key], {'path': str(path), 'pin': observed})
        check('regular_canonical_input:' + key, path.resolve(strict=True) == path and path.is_file() and not path.is_symlink())
        inputs[key] = {'path': str(path), 'pin': observed,
                       'role': 'IMMUTABLE_SAVED_COMPARISON_ROWS_NO_EVALUATION' if key.startswith(('forced_', 'future_')) or key == 'candidate_records' else 'IMMUTABLE_SAVED_METADATA_OR_SOURCE'}
    limits = {'worker_wall_seconds': 110, 'host_wall_seconds': 120,
              'address_space_bytes': 2147483648, 'aggregate_output_bytes': 268435456,
              'nodes': 250000, 'links': 500000, 'input_file_bytes': 67108864,
              'input_line_bytes': 4194304, 'input_total_bytes': 536870912}
    check('whole_input_total_within_bound', sum(x['pin']['bytes'] for x in inputs.values()) <= limits['input_total_bytes'])
    check('each_input_within_bound', all(x['pin']['bytes'] <= limits['input_file_bytes'] for x in inputs.values()))
    selected = [[171, j] for j in (1, 2, 5, 6)] + [[165, j] for j in range(4)] + [[164, j] for j in range(4)] + [[166, j] for j in range(4)]
    check('selected16_exact_order', selected == [[x['preimage_id'], x['future_identifier']] for x in d['context_join']['selected_choices']])
    definition = next(x for x in d['provider_api']['records'] if x['qualified_name'] == 'W20ScalarT240.Terminal53Stronger79LateDelta.selected53')
    selected_literal = json.loads(definition['body'])
    check('existing_selected220_full_literal', selected_literal == [x['prefix'] for x in d['terminal_frontier']['phase53_union']] and len(selected_literal) == 220)
    check('provider_source_only_status', d['provider_peer']['status'] == 'CLOSED_SOURCE_DATA_API_PEER_NOT_COMPILED')
    check('provider_source_git', d['provider_peer']['actual_source'] == inputs['provider_source']['pin']['git_blob'])
    check('terminal_frontier_input_identity', d['terminal_frontier']['input_comparison'] == inputs['comparison']['pin'])
    worker_raw = (P / 'extract_selected16.py').read_bytes()
    runner_raw = (P / 'run_once.py').read_bytes()
    old_worker = (P / 'history/initial_uninvoked_draft/extract_selected16.py').read_bytes()
    old_runner = (R / 'PRIOR_REVIEWED_RUNNER.py').read_bytes()
    wi = save('WORKER_AUTHOR_PREPARATION_INVERSE.json', inverse(old_worker, worker_raw, 'worker_preparation'))
    ri = save('RUNNER_WHOLE_INVERSE.json', inverse(old_runner, runner_raw, 'runner_adaptation'))
    own_records = []
    own_trees = {}
    for name in ('extract_selected16.py', 'run_once.py'):
        tree, records = definitions(P / name)
        own_trees[name] = tree
        own_records += records
        check('syntax_only:' + name, True, {'definition_records': len(records), 'source_executed': False})
    producer_tree, producer_records = definitions(R / 'RECORD_PRODUCER.py')
    selector_tree, selector_records = definitions(R / 'PRIOR_ROOT11_SELECTOR.py')
    check('worker_has_no_eval_exec_or_subprocess', not any(isinstance(n, ast.Call) and
        ((isinstance(n.func, ast.Name) and n.func.id in {'eval', 'exec', 'compile', '__import__'}) or
         (isinstance(n.func, ast.Attribute) and isinstance(n.func.value, ast.Name) and n.func.value.id in {'subprocess', 'os'} and n.func.attr in {'system', 'popen', 'execv', 'execve', 'Popen', 'run'}))
        for n in ast.walk(own_trees['extract_selected16.py'])))
    popens = [n for n in ast.walk(own_trees['run_once.py']) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and isinstance(n.func.value, ast.Name) and n.func.value.id == 'subprocess' and n.func.attr == 'Popen']
    check('one_owned_child_launch_site', len(popens) == 1)
    for name in ('frontier_selected16_early_graph_execution01', 'frontier_selected16_early_graph_host01'):
        path = ROOT / name
        check('uninvoked_latch_absent:' + name, not path.exists() and not path.is_symlink())
    check('activation_absent', not (P / 'ACTIVATION.json').exists())
    worker_pin, runner_pin = pin(worker_raw), pin(runner_raw)
    bindings = {'schema': 'p196-selected16-early-saved-extractor-bindings-v1',
                'ready': False, 'status': 'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_NOT_INVOKED',
                'worker': worker_pin, 'runner': runner_pin,
                'output': str(ROOT / 'frontier_selected16_early_graph_execution01'),
                'host_output': str(ROOT / 'frontier_selected16_early_graph_host01'),
                'limits': limits, 'inputs': inputs, 'selected_decisions': selected,
                'source_review': None, 'control_review': None,
                'phase_range': [22, 53], 'forced_phases': [22, 23, 24],
                'query_invocations': 0, 'transition_evaluations': 0,
                'old_selector_invocations': 0, 'Lean_invocations': 0,
                'qualification': 'Follow authenticated stored false records only. Initial omitted candidates, inherited stops, rejected saved edges and unmatched terminals remain explicit formal-provider obligations.'}
    binding_pin = save('BINDINGS.json', bindings)
    activation = {'schema': 'p196-selected16-early-saved-extractor-activation-v1',
                  'ready': False, 'source': worker_pin, 'runner': runner_pin,
                  'bindings': binding_pin, 'source_review': None, 'control_review': None,
                  'authorized_action': 'ONE_SAVED_RECORD_EXTRACTION_NO_TRANSITION_EVALUATION',
                  'output': bindings['output'], 'host_output': bindings['host_output'],
                  'qualification': 'Inert template. Parent must independently review and bind the exact activation before its sole invocation.'}
    activation_pin = save('ACTIVATION.template.json', activation)
    boundary = {'schema': 'p196-selected16-early-extraction-pre-invocation-boundary-v1',
                'status': 'PREPARED_NOT_INVOKED', 'worker': worker_pin, 'runner': runner_pin,
                'bindings': binding_pin, 'inert_activation_template': activation_pin,
                'selection': selected, 'parameters': [[15, 0, 9, 5], [15, 0, 18, 0], [15, 0, 18, 9]],
                'limits': limits, 'input_count': 43,
                'exact_input_bytes': sum(x['pin']['bytes'] for x in inputs.values()),
                'input_pins': inputs,
                'predecessor_status': 'Saved stronger79 source/data comparison is independently closed; none of its recurrence or incoming-image functions is called.',
                'actual_scope': {'width_requirement': '15 <= width',
                    'same_incoming_row': 'Exact retained context and preimage, not a union across independent carries.',
                    'carry_code': 'c22 + 2*c23 + 4*c24; each forced step drops only its consumed bit.',
                    'branch_coverage': 'Both stored eta values are preserved in original preferred order; no new transition is evaluated.',
                    'edge_storage': 'Flat source_stages[t+1].edges stores the source-t triple [source_index,source_carry,target_index].',
                    'terminal': 'Stop at phase53. Match the exact retained old-index plus three-extras key and full seven-prefix to selected220.'},
                'open_obligations': [
                    'Universal same-context actual incoming membership requires the separately reviewed caps_initial_triple_cover hcover premise.',
                    'Initial context triples omitted from candidate_indices are exported with no negative classification.',
                    'Each inherited ONE/TWO/THIRD/FREE65/LATE negative label remains an explicit formal-provider obligation.',
                    'FORCED_CARRY_MISMATCH and SAVED_PREFIX_EDGE_ABSENT are retained labels, not substituted for an actual partialEdgeB proof.',
                    'Missing requested fresh comparison rows cause failure and retained diagnostics; they never imply impossibility.',
                    'The selected220 endpoint is reviewed source only and does not itself establish earlier actual membership.'
                ],
                'fresh_outputs': [bindings['output'], bindings['host_output']],
                'no_replay': {'query_calls': 0, 'old_selector_calls': 0, 'transition_predicate_calls': 0,
                              'incoming_assignment_enumerations': 0, 'Lean_invocations': 0},
                'resource_behavior': 'One child, exclusive output/host latches, no retry, 110s worker/120s host, 2GiB child address-space cap, 256MiB total evidence cap. Partial bytes remain unadopted; final RESULT requires rc0 and no failure receipt.'}
    boundary_pin = save('BOUNDARY.json', boundary)
    api = {'schema': 'p196-selected16-early-extractor-complete-source-api-v1',
           'worker': worker_pin, 'runner': runner_pin, 'bindings': binding_pin,
           'own_full_declarations': own_records,
           'retained_record_producer_declarations': producer_records,
           'retained_old_selector_declarations': selector_records,
           'runtime_inputs': inputs,
           'terminal_selected_definition': definition,
           'terminal_actual_source_full': (R / 'Selected220Actual.lean.txt').read_text(),
           'actual_upstream_cover_source_full': (R / 'Terminal22Selected220EarlySupport.lean.txt').read_text(),
           'record_interfaces': {
               'candidate_line': ['key', 'forced_code', 'source_candidate_count', 'same_context', 'audited_prefix_length', 'records'],
               'candidate_entry': ['context_triple_index', 'integer_saved_truth', 'label'],
               'saved_node_row': ['encoded_forced_or_four_entry_future_key', 'integer_saved_truth', 'ordered_complete_branch_list'],
               'saved_branch': ['eta', 'h0', 'h1', 'h2', 'x_next', 'y_next', 'z_next', 'old_next_index', 'boolean_saved_truth', 'label'],
               'future_key': ['old_index', 'x', 'y', 'z'],
               'forced_key': '(((old_index*19+x)*19+y)*19+z)*8+remaining_code',
               'branch_order': 'Source preferred order may be [0,1] or [1,0]. Both are retained, never sorted in output.',
               'external_obligations': 'Every label is preserved with exact target state where available. No graph absence is an exclusion proof.'},
           'operations': 'Source parsing, immutable input hashing and metadata binding only. No extractor/runner/query/model/native execution.'}
    api_pin = save('COMPLETE_SOURCE_API.json', api)
    report = {'schema': 'p196-selected16-early-extractor-author-static-report-v1',
              'status': 'STATIC_BINDINGS_AND_SOURCE_PARSE_PASS_NOT_INVOKED',
              'worker': worker_pin, 'runner': runner_pin, 'bindings': binding_pin,
              'boundary': boundary_pin, 'complete_API': api_pin,
              'worker_author_preparation_inverse': wi, 'runner_whole_inverse': ri,
              'check_count': len(CHECKS), 'checks': CHECKS,
              'definitions': {'own': len(own_records), 'retained_producer': len(producer_records), 'retained_selector': len(selector_records)},
              'author_preparation_corrections': [
                  'Initial uninvoked draft incorrectly required eta order [0,1]. Exact retained producer permits preferred order [1,0]; successor checks both-bit coverage and preserves original order.',
                  'Input pinning now explicitly normalizes bytearray to bytes.',
                  'Compact lossless graph records avoid repeating whole file pins and candidate metadata in every edge; complete record schemas and global pin catalog are retained.',
                  'A requested-node cap is enforced before enqueueing; partial writes and all external/rejection labels remain fail-closed or explicit obligations.'
              ],
              'source_executions': 0, 'runner_executions': 0, 'query_calls': 0,
              'old_selector_calls': 0, 'transition_evaluations': 0, 'incoming_enumerations': 0,
              'Lean_invocations': 0, 'elapsed_static_seconds': time.monotonic() - started,
              'qualification': 'Author static construction only. Independent root review and a separate pinned activation remain mandatory before one extraction.'}
    report_pin = save('AUTHOR_STATIC_REPORT.json', report)
    files = []
    for path in sorted(P.rglob('*')):
        if path.is_file() and path.name not in {'PUBLISH_PLAN.json'}:
            files.append({'path': str(path.relative_to(P)), **pin_file(path)})
    manifest = {'schema': 'p196-selected16-early-extractor-author-manifest-v1',
                'status': 'SOURCE_ONLY_NOT_INVOKED', 'source': worker_pin, 'runner': runner_pin,
                'bindings': binding_pin, 'boundary': boundary_pin, 'full_API': api_pin,
                'static_report': report_pin, 'history_inverse': wi, 'control_inverse': ri,
                'file_count_before_manifest_index_handoff': len(files), 'files': files,
                'independent_peer': None, 'activation': None,
                'existing_outputs': {'host': False, 'extraction': False}}
    manifest_pin = save('MANIFEST.json', manifest)
    files.append({'path': 'MANIFEST.json', **manifest_pin})
    index_pin = save('INDEX.json', {'schema': 'p196-selected16-early-extractor-complete-file-index-v1',
                                  'files': files, 'count': len(files), 'manifest': manifest_pin,
                                  'source_status': 'NOT_INVOKED'})
    handoff = {'schema': 'p196-selected16-early-extractor-handoff-v1',
               'status': 'READY_FOR_INDEPENDENT_SOURCE_AND_CONTROL_REVIEW_NOT_ACTIVATED',
               'source': worker_pin, 'runner': runner_pin, 'bindings': binding_pin,
               'boundary': boundary_pin, 'complete_API': api_pin, 'manifest': manifest_pin,
               'index': index_pin, 'static_report': report_pin,
               'local_preparation': str(P), 'selected_decisions': selected,
               'readiness': {'bindings_ready': False, 'activation_exists': False,
                             'host_exists': False, 'extraction_exists': False},
               'planned_command': ['python3', str(P / 'run_once.py'), '--activation-pin', '<ROOT_REVIEWED_ACTIVATION_GIT_BLOB>'],
               'requirements_before_invocation': 'Parent independently reviews full worker/runner/input contracts, saves exact source/control review pins, then creates one exact ACTIVATION.json and invokes the runner once.',
               'mathematical_scope': 'Saved selected16 early22..53 graph with full stored branches and explicit external proof obligations; no new classification or original15 exclusion.',
               'native_scope_unchanged': True}
    handoff_pin = save('HANDOFF.json', handoff)
    plan = {'files': files + [{'path': 'INDEX.json', **index_pin}, {'path': 'HANDOFF.json', **handoff_pin}],
            'source': worker_pin, 'runner': runner_pin, 'bindings': binding_pin,
            'boundary': boundary_pin, 'API': api_pin, 'index': index_pin,
            'handoff': handoff_pin, 'manifest': manifest_pin, 'static_report': report_pin}
    (P / 'PUBLISH_PLAN.json').write_text(json.dumps(plan, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'checks': len(CHECKS), 'file_count': len(plan['files']),
                      'pins': {k: plan[k] for k in ('source', 'runner', 'bindings', 'boundary', 'API', 'index', 'handoff')},
                      'source_executions': 0, 'query_calls': 0}, indent=2))


if __name__ == '__main__':
    main()
