"""Fixed saved-obligation audit. Never imports, evaluates, or calls a query."""
import ast
import base64
import collections
import functools
import hashlib
import json
import re
import time
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
PREP = BASE / 'semantic_terminal79_preparation'
COUNTS = collections.Counter()


def pin(raw):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def pairs(items):
    result = {}
    for key, value in items:
        if key in result:
            raise ValueError('duplicate JSON key: ' + key)
        result[key] = value
    return result


def load(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=pairs)


def check(group, value, detail):
    COUNTS[group] += 1
    if not value:
        raise AssertionError(group + ': ' + str(detail))


def nat(value, lo=0, hi=18):
    return type(value) is int and lo <= value <= hi


def emit(name, value):
    raw = (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()
    with (HERE / name).open('xb') as stream:
        stream.write(raw)
    return pin(raw)


def main():
    started = time.monotonic()
    boundary = load(HERE / 'BOUNDARY.json')
    original = Path(boundary['original_directory'])
    raw = (original / 'RESULT_DATA.json').read_bytes()
    check('identity', pin(raw) == boundary['result'], 'exact complete original result')
    result = json.loads(raw, object_pairs_hook=pairs)
    check('scope', result['schema'] == 'p196-terminal65-four-prefix-through79-result-v1', 'schema')
    check('scope', result['status'] == 'COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED', 'qualification')
    check('scope', result['complete'] is True and result['forward_complete'] is True, 'complete original')
    check('scope', result['stopped'] is None and result['active'] is None, 'no interrupted suffix')
    check('scope', result['phase_interval'] == [65, 79] and result['source_phases'] == [65, 78], 'phase scope')
    check('scope', result['consumed_head_sources'] == [68, 72, 76], 'moving sources')
    expected_limits = {'max_states': 28959, 'max_transition_attempts': 57916, 'max_elapsed_ms': 10000}
    check('scope', result['limits'] == expected_limits, 'unchanged internal caps')
    check('scope', 0 <= result['elapsed_ms'] < 10000, 'observed algorithm time')
    for key in ['old_query_replays', 'phases_before65_visited', 'outgoing79_edges', 'closing239_to0_edges', 'Lean_invocations']:
        check('scope', result[key] == 0, key)

    program_raw = (PREP / 'phase65_to79.js').read_bytes()
    query_boundary_raw = (PREP / 'BOUNDARY.json').read_bytes()
    check('identity', pin(program_raw) == boundary['program'], 'exact reviewed program bytes; not evaluated')
    check('identity', pin(query_boundary_raw) == boundary['query_boundary'], 'query boundary')
    query_boundary = json.loads(query_boundary_raw, object_pairs_hook=pairs)
    check('identity', query_boundary['program'] == boundary['program'], 'boundary program')
    check('scope', query_boundary['algorithm_limits'] == expected_limits, 'boundary limits')
    check('scope', len(query_boundary['inputs']) == 1, 'single exact physical input')
    input_row = query_boundary['inputs'][0]
    check('scope', input_row['argument'] == 'leftRows' and input_row['json_field'] == 'leftRows', 'wrapped input field')
    input_raw = Path(input_row['path']).read_bytes()
    check('identity', pin(input_raw) == input_row['pin'], 'exact wrapped port rows')
    left = json.loads(input_raw, object_pairs_hook=pairs)['leftRows']
    check('scope', len(left) == 8 and all(len(row) == 20 and all(nat(x) for x in row) for row in left), 'physical 8 by 20 shape')
    for item in boundary['physical_sources']:
        check('identity', pin(Path(item['path']).read_bytes()) == item['pin'], item['name'])
    spec = (PREP / 'reference/Spec.lean.txt').read_text()
    literal = re.search(r'def leftRows : List \(List Nat\) := (\[.*?\n\])', spec, re.S)
    check('physical_source', literal is not None, 'complete Spec leftRows literal')
    check('physical_source', ast.literal_eval(literal.group(1)) == left == query_boundary['field_origin']['leftRows']['exact_rows'], 'all 160 literal coordinates')

    # Independent direct folds of the retained Lean definitions. Only the
    # fixed saved source-row/bit obligations below call these functions.
    def norm(xs, carry):
        digits = []
        for x in xs:
            total = x + carry
            digits.append(total % 10)
            carry = total // 10
        return digits, carry

    def left_row(t):
        return left[t % 8]

    def cut(t):
        return (t + 3) // 4

    def advance(t):
        return 1 if t % 4 == 0 else 0

    @functools.lru_cache(maxsize=None)
    def left_low(t, j):
        row = left_row(t)
        port = norm(row + row, 0)[1]
        return norm(row[:j % 20], port)[1]

    @functools.lru_cache(maxsize=None)
    def left_high(t, j):
        reverse = list(reversed(left_row(t)))
        port = norm(reverse + reverse, 0)[1]
        return norm(list(reversed(left_row(t)[j % 20:])), port)[1]

    def high_digit(t, j):
        return (left_row(t)[j % 20] + left_high(t, j + 1)) % 10

    def head_domain(t):
        exceptional = {25: [6, 8], 26: [12, 17], 27: [9, 14], 45: [4, 9]}
        return exceptional.get(t % 80, [left_row(t)[cut(t) % 20]])

    def head_guard(t, row):
        return (row[0] if row else 0) in head_domain(t)

    def partial_values(t, src, carry):
        low = norm(src, left_low(t, cut(t)))[0]
        reversed_digits, high_exit = norm(list(reversed(src)), carry)
        high = list(reversed(reversed_digits))
        if t % 2 == 1:
            raw_value = [low[i] + high[i] for i in range(len(src))]
        else:
            raw_value = [low[i] + (high_digit(t, cut(t) + 19) if i == 0 else high[i - 1])
                         for i in range(len(src))]
        return raw_value, high_exit

    def full_partial_checks(t, src, dst, carry, raw_value, high_exit):
        if advance(t) == 1:
            output = ((raw_value[0] if raw_value else 0) == left_row((t + 1) % 240)[cut(t) % 20]
                      and raw_value[1:] == dst)
        else:
            output = raw_value == dst
        return [t < 240, len(src) > 0, all(nat(x) for x in src), all(nat(x) for x in dst),
                nat(carry, 0, 1), high_exit == left_high(t, cut(t)), output]

    layers = result['layers']
    check('layer', len(layers) == 15, 'all phases65..79')
    maps = []
    phase_counts = []
    for offset, layer in enumerate(layers):
        phase = 65 + offset
        depth = 4 - offset // 4
        rows = layer['rows']
        check('layer', layer['phase'] == phase and layer['depth'] == depth, phase)
        check('layer', len(layer['live']) == len(rows) == len(layer['chosen']), (phase, 'labels complete'))
        check('layer', len(layer['obligations']) == (0 if phase == 79 else 2 * len(rows)), (phase, 'both-bit total'))
        row_map = {tuple(row): i for i, row in enumerate(rows)}
        check('layer', len(row_map) == len(rows), (phase, 'saved unique physical rows'))
        maps.append(row_map)
        for i, row in enumerate(rows):
            check('row', len(row) == depth and all(nat(x) for x in row), (phase, i, 'depth/bounds'))
            check('row', head_guard(phase, row), (phase, i, 'unconditional head'))
            check('row', type(layer['live'][i]) is bool, (phase, i, 'boolean label'))
            check('row', nat(layer['chosen'][i], -1, 1), (phase, i, 'chosen bit or absent'))
        phase_counts.append({'phase': phase, 'depth': depth, 'rows': len(rows),
                             'obligations': len(layer['obligations']), 'live': sum(layer['live'])})
    check('universe', len(layers[0]['rows']) == 19 ** 3, 'entire initial universe')
    for i, row in enumerate(layers[0]['rows']):
        check('universe', row == [5, i // 361, (i % 361) // 19, i % 19], i)
    check('physical_source', head_domain(65) == [5], 'unconditional phase65 head')

    stat = collections.Counter()
    obligation_digest = hashlib.sha256()
    for offset, layer in enumerate(layers[:-1]):
        phase = 65 + offset
        check('layer', layers[offset + 1]['depth'] == layer['depth'] - advance(phase), (phase, 'actual crop depth'))
        first_seen = []
        seen = set()
        for ordinal, saved in enumerate(layer['obligations']):
            i, carry = divmod(ordinal, 2)
            check('edge', saved['source_index'] == i and saved['inward'] == carry, (phase, ordinal, 'same source/both carries'))
            src = layer['rows'][i]
            raw_value, high_exit = partial_values(phase, src, carry)
            dst = raw_value[advance(phase):]
            expected_checks = full_partial_checks(phase, src, dst, carry, raw_value, high_exit)
            edge = all(expected_checks)
            guard = head_guard(phase + 1, dst)
            check('edge', saved['raw'] == raw_value, (phase, ordinal, 'complete raw output'))
            check('edge', saved['target'] == dst, (phase, ordinal, 'complete same-edge cropped output'))
            check('edge', len(saved['partial_checks']) == 7 and all(type(x) is bool for x in saved['partial_checks']), (phase, ordinal, 'all seven conjuncts'))
            for j, expected in enumerate(expected_checks):
                check('edge_conjunct', saved['partial_checks'][j] is expected, (phase, ordinal, j))
            check('edge', saved['partial_edge'] is edge, (phase, ordinal, 'full partialEdgeB'))
            check('edge', saved['target_head_guard'] is guard, (phase, ordinal, 'exact next HeadDomains'))
            if edge and guard:
                check('successor', tuple(dst) in maps[offset + 1], (phase, ordinal, 'no omitted admissible successor'))
                target = maps[offset + 1][tuple(dst)]
                check('successor', saved['target_index'] == target, (phase, ordinal, 'saved target index'))
                if target not in seen:
                    first_seen.append(target)
                    seen.add(target)
                stat['accepted_edges'] += 1
            else:
                check('successor', saved['target_index'] == -1, (phase, ordinal, 'explicit rejected bit'))
                stat['partial_edge_rejections' if not edge else 'target_head_rejections'] += 1
            stat['transition_attempts'] += 1
            obligation_digest.update(json.dumps([phase, ordinal, saved], separators=(',', ':')).encode() + b'\n')
        check('successor', first_seen == list(range(len(layers[offset + 1]['rows']))), (phase, 'all and only stored accepted targets in first-seen order'))

    # Check each saved local Boolean equation. Do not run a recurrence or
    # update a feasibility cache; all right-hand labels are original bytes.
    for offset, layer in enumerate(layers):
        phase = 65 + offset
        for i, saved_live in enumerate(layer['live']):
            if phase == 79:
                expected_live, expected_choice = True, -1
            else:
                possible = [carry for carry in (0, 1)
                            if layer['obligations'][2 * i + carry]['target_index'] >= 0
                            and layers[offset + 1]['live'][layer['obligations'][2 * i + carry]['target_index']]]
                expected_live, expected_choice = bool(possible), possible[0] if possible else -1
            check('backward', saved_live is expected_live, (phase, i, 'exact two-child Boolean equation'))
            check('backward', layer['chosen'][i] == expected_choice, (phase, i, 'first live carry'))

    roots = result['roots']
    check('root', len(roots) == 6859, 'one classification per initial prefix')
    positive_indices = []
    for i, root in enumerate(roots):
        check('root', root['prefix'] == layers[0]['rows'][i], (i, 'same initial prefix'))
        check('root', root['feasible'] is layers[0]['live'][i], (i, 'exact stored label'))
        check('root', root['status'] == ('PREFIX_PATH_EXISTS' if root['feasible'] else 'NO_GUARDED_PREFIX_PATH'), (i, 'qualification'))
        if root['feasible']:
            positive_indices.append(i)
    witnesses = result['witnesses']
    check('witness', [w['root_index'] for w in witnesses] == positive_indices, 'every positive exactly once')
    for w in witnesses:
        index = w['root_index']
        path = w['path']
        check('witness', len(path) == 15, (index, 'complete path65..79'))
        for offset, point in enumerate(path):
            layer = layers[offset]
            phase = 65 + offset
            check('witness', point['phase'] == phase and point['row'] == index, (w['root_index'], phase, 'same-row join'))
            check('witness', point['prefix'] == layer['rows'][index] and layer['live'][index] is True, (w['root_index'], phase, 'exact live prefix'))
            if phase == 79:
                check('witness', point['inward'] is None, (w['root_index'], phase, 'no outgoing79'))
            else:
                carry = layer['chosen'][index]
                check('witness', point['inward'] == carry and nat(carry, 0, 1), (w['root_index'], phase, 'chosen bit'))
                edge = layer['obligations'][2 * index + carry]
                check('witness', edge['partial_edge'] is True and edge['target_head_guard'] is True and edge['target_index'] >= 0, (w['root_index'], phase, 'previously checked edge'))
                index = edge['target_index']

    expected_counts = {'initial_universe': 6859, 'live_roots': len(positive_indices),
                       'dead_roots': 6859 - len(positive_indices), 'unknown_roots': 0,
                       'entered_states': sum(len(x['rows']) for x in layers),
                       'transition_attempts': stat['transition_attempts'],
                       'partial_edge_rejections': stat['partial_edge_rejections'],
                       'target_head_rejections': stat['target_head_rejections'],
                       'accepted_edges': stat['accepted_edges'],
                       'classified_states': sum(len(x['live']) for x in layers)}
    for key, value in expected_counts.items():
        check('count', result['counts'][key] == value, key)
    check('count', set(result['counts']) == set(expected_counts), 'complete counter shape')
    check('count', expected_counts['entered_states'] <= 28959 and expected_counts['transition_attempts'] <= 57916, 'resource maxima')

    host = load(original / 'HOST_RECEIPT.json')
    execution = load(original / 'EXECUTION_RECEIPT.json')
    authentication = load(original / 'INPUT_AUTHENTICATION.json')
    query_started = load(original / 'QUERY_STARTED.json')
    lock = load(original / 'INVOCATION_LOCK.json')
    host_auth = load(original / 'HOST_AUTHENTICATION.json')
    command = load(original / 'HOST_COMMAND.json')
    child = load(original / 'HOST_CHILD_STARTED.json')
    attempt = load(original / 'HOST_ATTEMPT_STARTED.json')
    driver = load(PREP / 'driver/DRIVER_BINDINGS.json')
    for name, metadata in [('execution', execution), ('authentication', authentication), ('query_started', query_started), ('lock', lock), ('attempt', attempt)]:
        check('custody', metadata['invocation_id'] == host['invocation_id'], (name, 'same original invocation'))
    for metadata in [execution, authentication, query_started]:
        check('custody', metadata['program'] == boundary['program'] and metadata['boundary'] == boundary['query_boundary'], 'exact program/boundary throughout')
    check('custody', execution['started'] == query_started, 'complete original started marker')
    check('custody', authentication['inputs'] == query_boundary['inputs'], 'exact sole input argument and field')
    check('custody', authentication['limits'] == result['limits'], 'input-auth limits')
    check('custody', authentication['mathematical_invocations_before_this_record'] == 0, 'original call chronology')
    for key in ['status', 'complete', 'stopped', 'counts', 'roots']:
        check('custody', execution[key] == result[key], ('full receipt projection', key))
    check('custody', {k: execution['original_result'][k] for k in ('git_blob', 'bytes', 'sha256')} == boundary['result'], 'raw identity')
    check('custody', execution['new_mathematical_invocations'] == host['mathematical_invocations'] == 1, 'one original call')
    check('custody', host['mathematical_invocation_upper_bound'] == 1 and host['retry_allowed'] is False, 'no retry')
    check('custody', host['original_result_raw_verified'] is True and host['query_started_marker_present'] is True, 'retained raw custody')
    check('custody', host['outcome'] == 'COMPLETE_COMPUTATIONAL_RESULT_RETAINED' and host['exit_code'] == 0, 'observed complete host outcome')
    check('custody', host['kill_reason'] is None and host['host_error'] is None and host['verification_error'] is None, 'no host failure reclassification')
    check('custody', host['limits'] == {k: query_boundary['host_limits'][k] for k in ['wall_seconds', 'node_old_space_mib', 'rss_bytes', 'result_bytes']}, 'exact host caps')
    check('custody', host['through_child_exit_seconds'] <= 60 and host['host_wall_seconds'] <= 60, 'observed wall bound')
    check('custody', command['command'] == lock['command'] == host['command'], 'same one child command')
    check('custody', child['pid'] == child['process_group'] == authentication['process']['pid'], 'owned child process')
    check('custody', authentication['process']['execArgv'] == ['--max-old-space-size=1536'], 'Node bound')
    for key, path in [('bindings', PREP / 'driver/DRIVER_BINDINGS.json'), ('monitor_source', PREP / 'driver/monitor_once.py'), ('worker', PREP / 'driver/run_terminal79_once.cjs'), ('source', PREP / 'phase65_to79.js'), ('boundary', PREP / 'BOUNDARY.json')]:
        check('custody', host_auth[key] == pin(path.read_bytes()), ('full authenticated file', key))
    check('custody', host_auth['worker'] == lock['worker_pin'] == driver['worker_pin'], 'unchanged worker')
    check('custody', host_auth['monitor_source'] == host['monitor_source'] == attempt['monitor_source'], 'actual activated monitor')
    check('custody', driver['ready'] is True and driver['inputs'] == query_boundary['inputs'], 'exact activated controls')
    for name, path_key in [('source_peer', 'source_review'), ('control_peer', 'control_review')]:
        item = boundary[name]
        check('custody', pin(Path(item['path']).read_bytes()) == item['pin'], name)
        check('custody', driver[path_key] == item['pin']['git_blob'], (name, 'launch binding'))
    check('custody', host['driver_review'] == driver['control_review'] and query_started['source_review'] == driver['source_review'], 'used launch reviews')
    rss = [json.loads(line, object_pairs_hook=pairs) for line in (original / 'RSS_SAMPLES.jsonl').read_text().splitlines()]
    check('custody', len(rss) == host['rss_observation']['samples'] and bool(rss), 'all original samples')
    check('custody', all(x['pid'] == child['pid'] for x in rss), 'same sampled child')
    check('custody', max(x['rss_bytes'] for x in rss) == host['rss_observation']['peak_observed_bytes'] <= 2147483648, 'sampled RSS cap')
    check('custody', max(x['hwm_bytes'] for x in rss) == host['rss_observation']['maximum_reported_VmHWM_bytes'] <= 2147483648, 'observed high water cap')
    check('custody', all(rss[i]['elapsed_seconds'] < rss[i + 1]['elapsed_seconds'] for i in range(len(rss) - 1)), 'ordered original samples')
    original_files = []
    for artifact in host['artifacts']:
        name = artifact['path']
        check('custody', Path(name).name == name and name not in [x['path'] for x in original_files], 'flat unique artifact')
        observed = pin((original / name).read_bytes())
        check('custody', observed == {k: artifact[k] for k in ('git_blob', 'bytes', 'sha256')}, name)
        original_files.append({'path': name, 'pin': observed})
    original_files.append({'path': 'HOST_RECEIPT.json', 'pin': pin((original / 'HOST_RECEIPT.json').read_bytes())})
    check('custody', len(original_files) == 13 and sorted(x['path'] for x in original_files) == sorted(p.name for p in original.iterdir()), 'all thirteen originals exactly')
    stdout = load(original / 'STDOUT.txt')
    check('custody', stdout['counts'] == result['counts'] and stdout['result'] == boundary['result'], 'original stdout summary')
    check('custody', stdout['complete'] is True and stdout['receipt']['git_blob'] == pin((original / 'EXECUTION_RECEIPT.json').read_bytes())['git_blob'], 'stdout receipt')
    check('custody', (original / 'STDERR.txt').read_bytes() == b'', 'original empty stderr')

    custody_dir = BASE / 'root_terminal79_result_custody'
    index = load(custody_dir / 'ORIGINAL_INDEX.json')
    transport = load(custody_dir / 'TRANSPORT.json')
    check('custody', pin((custody_dir / 'ORIGINAL_INDEX.json').read_bytes()) == boundary['original_index'], 'exact published original index')
    check('custody', pin((custody_dir / 'TRANSPORT.json').read_bytes()) == boundary['transport'], 'exact published lossless transport')
    check('custody', sorted((x['path'], x['pin']['git_blob']) for x in index['files']) == sorted((x['path'], x['pin']['git_blob']) for x in original_files), 'all original index identities')
    check('custody', index['original_count'] == 13 and transport['part_count'] == 6, 'exact custody scope')
    check('custody', transport['raw_blobs_materialized'] is False and transport['direct_whole_raw_fetch_claimed'] is False, 'raw remote limitations retained')
    reconstructed = []
    for item in transport['transports']:
        pieces = []
        for part in item['parts']:
            body = (custody_dir / part['path']).read_bytes()
            check('transport', pin(body) == part['pin'], part['path'])
            check('transport', part['remote_full_readback'] is True, ('owner readback receipt', part['path']))
            pieces.append(body)
        encoded = b''.join(pieces)
        check('transport', len(encoded) == item['base64_chars'], 'ordered base64 length')
        compressed = base64.b64decode(encoded, validate=True)
        check('transport', len(compressed) == item['gzip_bytes'] and hashlib.sha256(compressed).hexdigest() == item['gzip_sha256'], 'exact compressed bytes')
        declared = item['original']['pin']['bytes']
        decoder = zlib.decompressobj(16 + zlib.MAX_WBITS)
        restored = decoder.decompress(compressed, declared + 1)
        check('transport', decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail and len(restored) == declared, 'bounded single gzip member')
        check('transport', pin(restored) == item['original']['pin'], 'full reconstructed original identity')
        check('transport', restored == (original / item['original']['path']).read_bytes(), 'all original bytes exact')
        reconstructed.append({'path': item['original']['path'], 'pin': pin(restored), 'parts': len(item['parts'])})

    live_roots = [roots[i]['prefix'] for i in positive_indices]
    old_index = (18 * 19 + 9) * 19 + 7
    check('projection', roots[old_index]['prefix'] == [5, 18, 9, 7] and roots[old_index]['feasible'] is False, 'old sole53..65 chosen terminal is negative')
    check('projection', sorted(set(q[1] for q in live_roots)) == [13, 15, 17], 'exact observed second-coordinate projection')
    output = {
        'schema': 'P196.terminal79-independent-saved-data-comparison.v1',
        'status': 'PASS_COMPLETE_SAVED_DATA_AND_LOCAL_CUSTODY',
        'result': boundary['result'], 'program': boundary['program'], 'query_boundary': boundary['query_boundary'],
        'source_peer': boundary['source_peer']['pin'], 'control_peer': boundary['control_peer']['pin'],
        'check_count': sum(COUNTS.values()), 'check_groups': dict(COUNTS),
        'counts': expected_counts, 'phases': phase_counts,
        'complete_full_edge_obligations': stat['transition_attempts'],
        'seven_conjunct_comparisons': COUNTS['edge_conjunct'],
        'recorded_obligation_sequence_sha256': obligation_digest.hexdigest(),
        'complete_witnesses': len(witnesses), 'witness_points': sum(len(w['path']) for w in witnesses),
        'witness_sequence_sha256': hashlib.sha256(json.dumps(witnesses, separators=(',', ':')).encode()).hexdigest(),
        'live_roots': live_roots, 'old_terminal_5_18_9_7': 'NO_GUARDED_PREFIX_PATH',
        'port_table': [{'phase': t, 'cut': cut(t), 'clock': 1 if t % 2 == 0 else 0,
                        'advance': advance(t), 'low': left_low(t, cut(t)), 'high': left_high(t, cut(t)),
                        'previous_high_digit': high_digit(t, cut(t) + 19), 'head_domain': head_domain(t)}
                       for t in range(65, 80)],
        'original_files': original_files, 'original_index': boundary['original_index'], 'transport': boundary['transport'],
        'lossless_original_reconstructions': reconstructed,
        'host_outcome': host['outcome'], 'host_exit': host['exit_code'], 'host_kill_reason': host['kill_reason'],
        'host_wall_seconds': host['host_wall_seconds'], 'sampled_rss': host['rss_observation'],
        'raw_remote_qualification': 'The result and execution receipt are retained through six authenticated lossless parts. Separate raw Git objects and direct raw fetches are not claimed.',
        'reviewer_actions': {'mathematical_query_invocations': 0, 'query_source_evaluations': 0,
                            'recursive_search_calls': 0, 'new_feasibility_states': 0, 'new_graph_construction': 0,
                            'fixed_saved_obligation_passes': 1, 'native_invocations': 0, 'original_artifact_acquisitions': 0},
        'qualification': 'Exact complete layered prefix census only. Each edge permits both local inward bits. Terminal79 is free after the unconditional head guard; no outgoing79, scalar endpoint, whole-cap realization or240-return is asserted. Actual width>=4 transport and compiled finite certificates remain separate.',
        'elapsed_audit_seconds': time.monotonic() - started,
    }
    record = emit('COMPARISON.json', output)
    print(json.dumps({'status': output['status'], 'checks': output['check_count'], 'counts': expected_counts, 'comparison': record}))


if __name__ == '__main__':
    main()
