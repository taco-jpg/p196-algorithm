"""Continue only unwritten fixed edge obligations from retained FREE65 negatives.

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
PREP = ROOT / 'frontier_free65_edge_resume_preparation'
OUTPUT = ROOT / 'frontier_free65_edge_resume_execution01'
BINDINGS = PREP / 'BINDINGS.json'
ACTIVATION = PREP / 'ACTIVATION.json'
SOURCE = PREP / 'continue_free65_edges.py'
LIMITS = {'worker_wall_seconds': 110, 'host_wall_seconds': 120,
          'address_space_bytes': 2147483648, 'aggregate_output_bytes': 268435456,
          'nodes': 250000, 'links': 500000,
          'input_file_bytes': 268435456, 'input_line_bytes': 4194304,
          'input_total_bytes': 536870912}
META_KEYS = ('flat', 'leftRows', 'firstBase', 'firstDelta', 'twoBase',
             'twoDelta', 'thirdBase', 'thirdDelta', 'lateBase', 'resume0',
             'resume1', 'stops', 'oldLateLevels', 'selectedLateDelta',
             'priorHost', 'priorInspection')
STREAM_KEYS = ('prior_nodes', 'prior_branches', 'prior_providers')


def pin(raw):
    raw = bytes(raw)
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def strict_json(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            if key in out:
                raise ValueError('Duplicate JSON key: ' + key)
            out[key] = value
        return out
    def constant(value):
        raise ValueError('Nonfinite JSON value: ' + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value, maximum=None):
    return type(value) is int and value >= 0 and (maximum is None or value < maximum)


def regular(path):
    path = Path(path)
    require(path.is_absolute() and str(path).startswith(str(ROOT) + '/'), 'Path outside fixed workspace')
    require(path.resolve(strict=True) == path, 'Symlink or noncanonical input path')
    require(stat.S_ISREG(path.stat(follow_symlinks=False).st_mode), 'Input is not a regular file')
    return path


def read_small(path, cap=4194304):
    path = regular(path)
    require(path.stat().st_size <= cap, 'Small control file exceeds cap')
    with path.open('rb') as handle:
        raw = handle.read(cap + 1)
    require(len(raw) <= cap, 'Small control file overflow')
    return raw


class Session:
    def __init__(self, config, activation):
        self.start = time.monotonic()
        self.config = config
        self.activation = activation
        self.counts = Counter()
        self.reasons = Counter()
        self.handles = {}
        self.output_bytes = 0
        self.authenticated = []
        self.input_bytes = 0
        self.complete = False
        OUTPUT.mkdir(exist_ok=False)

    def budget(self):
        if time.monotonic() - self.start > LIMITS['worker_wall_seconds']:
            raise TimeoutError('WORKER_WALL_LIMIT')
        require(self.counts['nodes'] <= LIMITS['nodes'], 'NODE_LIMIT')
        require(self.counts['requested_nodes'] <= LIMITS['nodes'], 'REQUESTED_NODE_LIMIT')
        require(self.counts['links'] <= LIMITS['links'], 'LINK_LIMIT')

    def output(self, name, raw):
        self.budget()
        require(re.fullmatch(r'[A-Z][A-Z0-9_]*\.(json|jsonl)', name) is not None, 'Output name')
        require(self.output_bytes + len(raw) <= LIMITS['aggregate_output_bytes'] - 262144,
                'AGGREGATE_OUTPUT_LIMIT')
        if name not in self.handles:
            self.handles[name] = (OUTPUT / name).open('xb', buffering=0)
        require(self.handles[name].write(raw) == len(raw), 'Partial output write')
        self.output_bytes += len(raw)
        self.budget()

    def record(self, name, value):
        self.output(name, (json.dumps(value, ensure_ascii=False, separators=(',', ':')) + '\n').encode())

    def document(self, name, value):
        require(name not in self.handles, 'Document written twice')
        self.output(name, (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode())

    def metadata(self, key):
        desc = self.config['inputs'][key]
        path = regular(desc['path'])
        require(path.stat().st_size == desc['pin']['bytes'] <= LIMITS['input_file_bytes'], 'Input size: ' + key)
        raw = bytearray()
        with path.open('rb') as handle:
            while True:
                self.budget()
                block = handle.read(1048576)
                if not block:
                    break
                raw.extend(block)
                require(len(raw) <= desc['pin']['bytes'], 'Input overflow: ' + key)
        self.budget()
        require(pin(raw) == desc['pin'], 'Whole input identity: ' + key)
        self.input_bytes += len(raw)
        require(self.input_bytes <= LIMITS['input_total_bytes'], 'AGGREGATE_INPUT_LIMIT')
        self.authenticated.append({'key': key, **desc})
        return bytes(raw) if key == 'provider_source' else strict_json(raw)

    def lines(self, key, expected_rows=None):
        desc = self.config['inputs'][key]
        path = regular(desc['path'])
        require(path.stat().st_size == desc['pin']['bytes'] <= LIMITS['input_file_bytes'], 'Record file size: ' + key)
        git = hashlib.sha1(b'blob ' + str(desc['pin']['bytes']).encode() + b'\0')
        sha = hashlib.sha256()
        offset = 0
        count = 0
        with path.open('rb') as handle:
            while True:
                self.budget()
                raw = handle.readline(LIMITS['input_line_bytes'] + 1)
                if not raw:
                    break
                require(len(raw) <= LIMITS['input_line_bytes'] and raw.endswith(b'\n'), 'Record line bound')
                git.update(raw)
                sha.update(raw)
                start = offset
                offset += len(raw)
                require(offset <= desc['pin']['bytes'], 'Record file overflow')
                count += 1
                yield strict_json(raw), {'input_key': key, 'file': desc['pin'],
                                       'line': count, 'start_byte': start,
                                       'end_byte': offset, 'line_pin': pin(raw)}
        observed = {'git_blob': git.hexdigest(), 'bytes': offset, 'sha256': sha.hexdigest()}
        require(observed == desc['pin'], 'Whole record identity: ' + key)
        if expected_rows is not None:
            require(count == expected_rows, 'Whole record row count: ' + key)
        self.input_bytes += offset
        require(self.input_bytes <= LIMITS['input_total_bytes'], 'AGGREGATE_INPUT_LIMIT')
        self.authenticated.append({'key': key, **desc, 'rows': count})
        self.budget()

    def flush(self):
        for handle in self.handles.values():
            handle.flush()
            os.fsync(handle.fileno())

    def close(self):
        for handle in self.handles.values():
            if not handle.closed:
                handle.flush()
                os.fsync(handle.fileno())
                handle.close()

    def finalize(self, summary):
        self.close()
        artifacts = []
        for name in sorted(self.handles):
            self.budget()
            path = OUTPUT / name
            size = path.stat().st_size
            git = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
            sha = hashlib.sha256()
            actual = 0
            with path.open('rb') as handle:
                while True:
                    self.budget()
                    block = handle.read(1048576)
                    if not block:
                        break
                    git.update(block)
                    sha.update(block)
                    actual += len(block)
            require(actual == size, 'Output changed during finalization')
            artifacts.append({'path': name, 'git_blob': git.hexdigest(), 'bytes': size, 'sha256': sha.hexdigest()})
        result = {'schema': 'p196-free65-compact-negative-edge-continuation-v1',
                  'status': 'COMPLETE_EDGE_OBLIGATIONS_WITH_EXPLICIT_PROVIDER_GAPS',
                  'complete': True, 'summary': summary, 'counts': dict(self.counts),
                  'stopping_labels': dict(self.reasons), 'artifacts': artifacts,
                  'authenticated_inputs': self.authenticated,
                  'activation': self.activation,
                  'elapsed_seconds_before_final_write': time.monotonic() - self.start,
                  'source_native_status': 'NOT_INVOKED',
                  'feasibility_query_calls': 0, 'classification_updates': 0,
                  'full_partialEdgeB_evaluator_invocations': 0,
                  'fixed_scalar_edge_substitutions': self.counts['fixed_scalar_edge_substitutions'],
                  'incoming_enumerations': 0, 'Lean_invocations': 0,
                  'qualification': 'Completed negative labels are copied unchanged. Two bounded fixed scalar equations are substituted per expanded node. Every absent saved edge and shorter external label remains a finite-proof obligation. No unknown or positive state is classified; no whole-cap or original15 exclusion is established.'}
        self.document('CANDIDATE_RESULT.json', result)
        self.close()
        self.budget()
        os.replace(OUTPUT / 'CANDIDATE_RESULT.json', OUTPUT / 'RESULT.json')
        self.budget()
        self.complete = True
        return {'status': result['status'], 'counts': result['counts'],
                'elapsed_seconds': time.monotonic() - self.start,
                'result': pin((OUTPUT / 'RESULT.json').read_bytes())}

    def failure(self, error):
        try:
            self.close()
        finally:
            value = {'schema': 'p196-free65-compact-edge-continuation-failure-v1',
                     'status': 'PARTIAL_BYTES_RETAINED_NOT_ADOPTED',
                     'type': type(error).__name__, 'message': str(error)[:4096],
                     'elapsed_seconds': time.monotonic() - self.start,
                     'counts': dict(self.counts), 'stopping_labels': dict(self.reasons),
                     'authenticated_inputs': self.authenticated,
                     'feasibility_query_calls': 0, 'classification_updates': 0,
                     'full_partialEdgeB_evaluator_invocations': 0,
                     'fixed_scalar_edge_substitutions': self.counts['fixed_scalar_edge_substitutions'],
                     'result_not_adopted_even_if_present': True}
            raw = (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()
            require(len(raw) <= 131072, 'Failure receipt reserve')
            with (OUTPUT / 'FAILURE.json').open('xb') as handle:
                handle.write(raw)
                handle.flush()
                os.fsync(handle.fileno())


def mask_segments(data, stages, dimensions, origin, field, session):
    """Index only exported completed bits; retain every exact original locator."""
    levels = data[field]
    expected = set(range(22, 66 if origin in ('resume0', 'resume1') else 54))
    require(len(levels) == len(expected), 'Complete phase-list length: ' + origin)
    result = {}
    phases = set()
    for level_ordinal, level in enumerate(levels):
        session.budget()
        phase = level['phase']
        require(phase in expected and phase not in phases, 'Unique original phase: ' + origin)
        phases.add(phase)
        row_count = len(stages[phase]['states'])
        if dimensions == 1:
            names = ('visited', 'live', 'witness_eta_one') if origin == 'firstBase' else ('visited_added', 'live_added', 'witness_eta_one_added')
            require(all(len(level[name]) == row_count for name in names), 'One-column original row count')
            entries = ((i, level[names[0]][i], level[names[1]][i], level[names[2]][i]) for i in range(row_count))
        else:
            entries = level['entries']
        seen = set()
        for entry_ordinal, entry in enumerate(entries):
            if entry_ordinal % 1024 == 0:
                session.budget()
            require(len(entry) == dimensions + 3, 'Complete saved mask-row shape')
            coordinates = tuple(entry[:dimensions])
            visited, live, choice = entry[dimensions:]
            require(integer(coordinates[0], row_count) and all(integer(x, 19) for x in coordinates[1:]), 'Saved mask coordinate bounds')
            require(coordinates not in seen, 'Duplicate original mask bucket')
            seen.add(coordinates)
            require(all(integer(v, 1 << 19) for v in (visited, live, choice)), 'Unsigned nineteen-bit masks')
            require(live & visited == live and choice & live == choice, 'Completed mask subsets')
            key = (phase,) + coordinates
            if visited:
                result[key] = {'origin': origin, 'field': field, 'level_ordinal': level_ordinal,
                               'entry_ordinal': entry_ordinal, 'complete_saved_row': list(entry),
                               'visited': visited, 'live': live}
    require(phases == expected, 'Complete original phase domain')
    return result


def merge_completed(first, second, session):
    """Merge disjoint saved domains without assigning any new truth value."""
    result = {key: [value] for key, value in first.items()}
    for ordinal, (key, value) in enumerate(second.items()):
        if ordinal % 1024 == 0:
            session.budget()
        previous = result.setdefault(key, [])
        require(all(item['visited'] & value['visited'] == 0 for item in previous), 'Saved deltas overlap')
        previous.append(value)
    return result


def negative_at(table, key, bit):
    """Return an original negative-bit locator, or None; absence is unknown."""
    require(integer(bit, 19), 'Mask-bit coordinate')
    for saved in table.get(key, ()):
        if saved['visited'] & (1 << bit):
            if saved['live'] & (1 << bit):
                return None
            return {**saved, 'tested_bit': bit, 'value': 'COMPLETE_SAVED_NEGATIVE'}
    return None


def full_state(stages, key):
    phase, index, x, y, z = key
    require(phase in stages and integer(index, len(stages[phase]['states'])), 'Saved full-state row index')
    require(all(integer(a, 19) for a in (x, y, z)), 'Saved full-state extra bounds')
    base = stages[phase]['states'][index]
    prefix = base + [x, y, z]
    require(len(prefix) == 15 - ((phase - 1) // 4 - 5), 'Actual retained full depth')
    return {'phase': phase, 'key': list(key[1:]), 'old_index': index,
            'extras': [x, y, z], 'prefix': prefix, 'full_depth': len(prefix)}


def decimal_exit(coefficients, carry):
    return (carry + sum(value * 10 ** j for j, value in enumerate(coefficients))) // 10 ** len(coefficients)


def fixed_two_edges(stages, edges, left_rows, key, low_cache):
    """Substitute the two inherited scalar equations, without a feasibility call."""
    phase, index, x, y, z = key
    base = stages[phase]['states'][index]
    if (phase, index) not in low_cache:
        left = left_rows[phase % 8]
        low_port = decimal_exit(left[:((phase + 3) // 4) % 20], decimal_exit(left + left, 0))
        low_cache[phase, index] = decimal_exit(base, low_port)
    low = low_cache[phase, index]
    result = []
    for eta in (0, 1):
        h2 = (z + eta) // 10
        h1 = (y + h2) // 10
        h0 = (x + h1) // 10
        low1 = (x + low) // 10
        low2 = (y + low1) // 10
        xp = (x + low) % 10 + ((x + h1) % 10 if phase % 2 else (base[-1] + h0) % 10)
        yp = (y + low1) % 10 + ((y + h2) % 10 if phase % 2 else (x + h1) % 10)
        zp = (z + low2) % 10 + ((z + eta) % 10 if phase % 2 else (y + h2) % 10)
        require(all(integer(a, 2) for a in (low, low1, low2, h0, h1, h2)), 'Same scalar carry bits')
        require(all(integer(a, 19) for a in (xp, yp, zp)), 'Three target coefficients')
        saved_edge = edges[phase].get((index, h0))
        result.append({'eta': eta, 'source_low': low, 'h0': h0, 'h1': h1, 'h2': h2,
                       'target_extras': [xp, yp, zp], 'saved_edge': saved_edge})
    return result


def retain_previous_records(session, data, stages, edges, initial_keys):
    """Stream authenticated prior records; never evaluate their scalar edges."""
    host = data['priorHost']
    report = data['priorInspection']
    previous = session.config['previous_extraction']
    require(host['status'] == 'ORIGINAL_BYTES_RETAINED_NOT_ADOPTED' and
            host['termination'] == 'AGGREGATE_OUTPUT_LIMIT' and
            host['launch_attempts'] == 1 and host['no_retry'] is True,
            'Exact original failed extraction qualification')
    require(host['source'] == previous['worker'] and host['runner'] == previous['runner'] and
            host['activation'] == previous['activation'], 'Exact original invocation identity')
    require(all(host[name] is None for name in ('result', 'failure', 'candidate')),
            'Original extraction has no finalized or failure document')
    require(report['host_process'] == session.config['inputs']['priorHost']['pin'] and
            report['host_status'] == host['status'] and report['host_termination'] == host['termination'],
            'Original inspection binds the failed host')
    require(report['complete_node_records'] == report['both_branch_records_retained'] == 141284 and
            report['complete_branch_records'] == 282568 and
            report['pending_requested_states'] == 18245 and
            report['incomplete_source_obligations'] == [], 'Exact retained progress boundary')
    names = (('prior_nodes', 'NODES.jsonl', 141284),
             ('prior_branches', 'BRANCHES.jsonl', 282568),
             ('prior_providers', 'EXTERNAL_PROVIDERS.jsonl', 9990))
    for key, name, count in names:
        item = report['line_reports'][name]
        require(item['original'] == session.config['inputs'][key]['pin'] and
                item['complete_json_lines'] == count and item['incomplete_lines'] == [],
                'Exact complete-line input contract: ' + key)
    old_nodes = {}
    masks = {}
    wants = {phase: set() for phase in range(25, 66)}
    for key in initial_keys:
        wants[key[0]].add(key)
    phases = Counter()
    for record, loc in session.lines('prior_nodes', 141284):
        state = record['state']
        key = (state['phase'], *state['key'])
        require(25 <= key[0] < 65 and state == full_state(stages, key) and key not in old_nodes,
                'Unique exact retained source state')
        require(record['status'] == 'FINITE_EDGE_OBLIGATION_NOT_A_PROOF' and
                record['saved_provider']['kind'] in ('FREE65_NEGATIVE', 'LATE65_NEGATIVE'),
                'Retained source is an explicit original negative obligation')
        old_nodes[key] = [loc['line'], loc['start_byte'], loc['end_byte']]
        masks[key] = 0
        wants[key[0]].add(key)
        phases[str(key[0])] += 1
    require(dict(phases) == report['node_phase_counts'], 'Exact retained phase counts')
    reasons = Counter()
    allowed = {'EXPAND_EXISTING_COMPLETED_NEGATIVE', 'EXPLICIT_SHORTER_PROVIDER_REQUIRED',
               'SAVED_EDGE_ABSENT_FULL_FINITE_IMPLICATION_REQUIRED', 'REUSE_EXACT_EXISTING_LATE_FOREST'}
    for record, loc in session.lines('prior_branches', 282568):
        key = tuple(record['source'])
        require(key in old_nodes and record['source_prefix'] == full_state(stages, key)['prefix'],
                'Retained branch belongs to an exact retained source')
        equation = record['equation']
        eta = equation['eta']
        require(integer(eta, 2) and not masks[key] & (1 << eta), 'Each retained carry once')
        masks[key] |= 1 << eta
        require(all(integer(equation[n], 2) for n in ('source_low', 'h0', 'h1', 'h2')) and
                len(equation['target_extras']) == 3 and
                all(integer(v, 19) for v in equation['target_extras']), 'Retained scalar-value bounds')
        original_edge = edges[key[0]].get((key[1], equation['h0']))
        require(equation['saved_edge'] == original_edge, 'Exact saved edge locator, without reevaluation')
        reason = record['disposition']
        require(reason in allowed, 'No unreported old unresolved branch')
        reasons[reason] += 1
        if original_edge is None:
            require(reason == 'SAVED_EDGE_ABSENT_FULL_FINITE_IMPLICATION_REQUIRED' and
                    record['target'] is None, 'Retained absence stays an unproved obligation')
            continue
        target = (key[0] + 1, original_edge['edge'][2], *equation['target_extras'])
        require(record['target'] == full_state(stages, target), 'Exact retained target coordinates')
        provider = record['provider']
        if reason == 'EXPAND_EXISTING_COMPLETED_NEGATIVE':
            require(target[0] < 65 and provider['kind'] in ('FREE65_NEGATIVE', 'LATE65_NEGATIVE'),
                    'Only retained negative requests are resumed')
            wants[target[0]].add(target)
        elif reason == 'EXPLICIT_SHORTER_PROVIDER_REQUIRED':
            require(provider['kind'] in ('ONE_NEGATIVE', 'TWO_NEGATIVE', 'THIRD_NEGATIVE'),
                    'Exact retained shorter-provider kind')
        else:
            require(reason == 'REUSE_EXACT_EXISTING_LATE_FOREST' and
                    provider['kind'] == 'EXACT_EXISTING_LATE_FOREST_MEMBERSHIP',
                    'Exact retained literal-forest kind')
    require(all(mask == 3 for mask in masks.values()), 'Every old source has both complete branches')
    require(dict(reasons) == report['branch_dispositions'], 'Exact retained branch disposition totals')
    old_provider_done = set()
    for record, loc in session.lines('prior_providers', 9990):
        state = record['state']
        key = (state['phase'], *state['key'])
        require(state == full_state(stages, key) and
                record['reference_kind'] in ('requested_state', 'branch_target'),
                'Exact original external-provider reference')
        require(record['provider']['kind'] in ('ONE_NEGATIVE', 'TWO_NEGATIVE', 'THIRD_NEGATIVE',
                                             'EXACT_EXISTING_LATE_FOREST_MEMBERSHIP'),
                'Original external-provider kind')
        if record['reference_kind'] == 'requested_state':
            old_provider_done.add(key)
    require(len(old_provider_done) == report['completed_requested_provider_states'] == 0,
            'Exact old requested-provider boundary')
    requested = set().union(*wants.values())
    pending = requested.difference(old_nodes, old_provider_done)
    require(len(requested) == report['exact_requested_state_count'] == 159529 and
            len(pending) == 18245, 'Exact pending requests derived solely from retained records')
    session.counts['retained_prior_nodes'] = len(old_nodes)
    session.counts['retained_prior_branches'] = 282568
    session.counts['retained_prior_provider_records'] = 9990
    session.counts['pending_original_requests'] = len(pending)
    session.counts['requested_nodes'] = len(pending)
    session.document('RETAINED_PRIOR.json', {
        'schema': 'p196-free65-compact-continuation-retained-prior-v1',
        'status': 'ORIGINAL_FAILED_EXTRACTION_PRESERVED_NOT_ADOPTED',
        'host': session.config['inputs']['priorHost']['pin'],
        'inspection': session.config['inputs']['priorInspection']['pin'],
        'streams': {key: session.config['inputs'][key] for key, name, count in names},
        'retained_nodes': len(old_nodes), 'retained_branches': 282568,
        'retained_provider_records': 9990, 'pending_recorded_requests': len(pending),
        'partial_lines': 0, 'incomplete_source_pairs': 0,
        'prior_scalar_substitutions_repeated': 0,
        'qualification': 'All complete original records are referenced unchanged. A nonempty partial line or incomplete source pair fails the fixed input contract; no unseen calculation is treated as durable work.'})
    return old_nodes, old_provider_done, wants


def compact_provider(provider):
    """A lossless original-row locator; no repeated memo row or prefix payload."""
    kind = provider['kind']
    if kind == 'EXACT_EXISTING_LATE_FOREST_MEMBERSHIP':
        return [kind, [[item['input'], item['phase'], item['row_ordinal']]
                       for item in provider['source_literals']]]
    saved = provider['saved_record']
    return [kind, saved['origin'], saved['field'], saved['level_ordinal'],
            saved['entry_ordinal'], saved.get('tested_bit')]


def extract(session):
    data = {key: session.metadata(key) for key in META_KEYS}
    stage_list = data['flat']['source_stages']
    require(len(stage_list) == 44, 'Original forty-four stages')
    stages = {stage['phase']: stage for stage in stage_list}
    require(set(stages) == set(range(22, 66)), 'Exact original stage interval')
    edges = {}
    for phase in range(22, 66):
        session.budget()
        stage = stages[phase]
        depth = 12 - ((phase - 1) // 4 - 5)
        require(stage['states'] and all(len(row) == depth and all(integer(a, 19) for a in row) for row in stage['states']), 'Original prefix depth and bounds')
        if phase == 22:
            continue
        outgoing = {}
        for edge_ordinal, edge in enumerate(stage['edges']):
            require(len(edge) == 3, 'Original edge shape')
            index, carry, target = edge
            require(integer(index, len(stages[phase - 1]['states'])) and integer(carry, 2) and integer(target, len(stage['states'])), 'Original edge bounds')
            require((index, carry) not in outgoing, 'Deterministic original edge')
            outgoing[index, carry] = {'edge': edge, 'destination_phase': phase, 'edge_ordinal': edge_ordinal}
        edges[phase - 1] = outgoing
    require(len(data['leftRows']) == 8 and all(len(row) == 20 and all(integer(a, 19) for a in row) for row in data['leftRows']), 'Exact authenticated scalar-table shape')
    tables = {}
    for name, dimensions, first, second, expected in (
            ('ONE_NEGATIVE', 1, 'firstBase', 'firstDelta', 124289),
            ('TWO_NEGATIVE', 2, 'twoBase', 'twoDelta', 38020),
            ('THIRD_NEGATIVE', 3, 'thirdBase', 'thirdDelta', 75390),
            ('FREE65_NEGATIVE', 3, 'resume0', 'resume1', 1458777)):
        first_field = 'memo_extension' if first == 'resume0' else 'levels'
        left = mask_segments(data[first], stages, dimensions, first, first_field, session)
        right = mask_segments(data[second], stages, dimensions, second, 'memo_extension', session)
        tables[name] = merge_completed(left, right, session)
        count = sum(item['visited'].bit_count() for records in tables[name].values() for item in records)
        require(count == expected, 'Exact inherited completed classification count: ' + name)
        session.counts['inherited_' + name] = count
    require(data['thirdBase']['complete'] is True and data['thirdDelta']['complete'] is True and data['twoBase']['complete'] is True, 'Closed earlier inherited inputs')
    for name in ('resume0', 'resume1'):
        require(data[name]['complete'] is False and data[name]['status'] == 'INCOMPLETE_SAVED_MEMO_NO_UNFINISHED_NEGATIVE_CLAIMS', 'Partial history qualification retained')
        require(all(not level.get('unfinished_keys', []) for level in data[name]['memo_extension']), 'No unfinished future bits exported')
    late = {}
    late_count = late_live = 0
    require(data['lateBase']['complete'] is True and len(data['lateBase']['levels']) == 13, 'Complete original late input')
    late_phases = set()
    for level_ordinal, level in enumerate(data['lateBase']['levels']):
        phase = level['phase']
        require(53 <= phase <= 65 and phase not in late_phases, 'Unique original late phase')
        late_phases.add(phase)
        for entry_ordinal, row in enumerate(level['entries']):
            require(len(row) == 7, 'Complete original late record')
            index, x, y, z, value, eta, qualification = row
            key = (phase, index, x, y, z)
            full_state(stages, key)
            require(integer(value, 2) and key not in late, 'Unique completed late state')
            require((value == 0 and eta == -1) or (value == 1 and (eta == -1 if phase == 65 else integer(eta, 2))), 'Exact late choice status')
            late[key] = {'origin': 'lateBase', 'field': 'levels', 'level_ordinal': level_ordinal,
                         'entry_ordinal': entry_ordinal, 'complete_saved_row': row, 'value': value}
            late_count += 1
            late_live += value
    require(late_count == 8227 and late_live == 13, 'Exact original late classifications')
    forests = {}
    for origin in ('oldLateLevels', 'selectedLateDelta'):
        levels = data[origin]['levels']
        require(len(levels) == 13, 'Complete retained forest phase list')
        phases = set()
        for level in levels:
            phase = level['phase']
            require(53 <= phase <= 65 and phase not in phases, 'Unique retained forest phase')
            phases.add(phase)
            rows = level['rows']
            require(all(len(row) == 15 - ((phase - 1) // 4 - 5) and all(integer(a, 19) for a in row) for row in rows), 'Retained forest row shape')
            require(len({tuple(row) for row in rows}) == len(rows), 'Unique physical forest literals')
            for row_ordinal, row in enumerate(rows):
                forests.setdefault((phase, tuple(row)), []).append({'input': origin, 'phase': phase, 'row_ordinal': row_ordinal})
            if phase == 65:
                require(not rows, 'Existing late terminal forest empty')
    def forest_provider(key):
        state = full_state(stages, key)
        locators = forests.get((key[0], tuple(state['prefix'])))
        if locators:
            return {'kind': 'EXACT_EXISTING_LATE_FOREST_MEMBERSHIP', 'source_literals': locators,
                    'forest': 'W20ScalarT240.Terminal53Stronger79LateDelta.forests',
                    'status': 'REVIEWED_SOURCE_ONLY_NOT_NATIVE_VERIFIED',
                    'required_guard': 'Terminal53Stronger79.terminalGuard at each target phase'}
        return None
    def saved_provider(key, shorter=True):
        phase, index, x, y, z = key
        if shorter:
            for label, coordinates, bit, length in (
                    ('ONE_NEGATIVE', (phase, index), x, 1),
                    ('TWO_NEGATIVE', (phase, index, x), y, 2),
                    ('THIRD_NEGATIVE', (phase, index, x, y), z, 3)):
                record = negative_at(tables[label], coordinates, bit)
                if record is not None:
                    return {'kind': label, 'saved_record': record, 'prefix': stages[phase]['states'][index] + [x, y, z][:length],
                            'status': 'EXPLICIT_SHORTER_FINITE_PROVIDER_OBLIGATION'}
        record = negative_at(tables['FREE65_NEGATIVE'], (phase, index, x, y), z)
        if record is not None:
            return {'kind': 'FREE65_NEGATIVE', 'saved_record': record, 'status': 'SAVED_NEGATIVE_NOT_A_PROOF'}
        record = late.get(key)
        if record is not None and record['value'] == 0:
            return {'kind': 'LATE65_NEGATIVE', 'saved_record': record, 'status': 'SAVED_NEGATIVE_NOT_A_PROOF'}
        return None
    records = data['stops']['records']
    require(len(records) == 3973, 'Exact frozen full-depth provider-map domain')
    initial_free = [record for record in records if record['label'] == 'FREE65_NEGATIVE']
    initial_late = [record for record in records if record['label'] == 'LATE65_NEGATIVE']
    require(len(initial_free) == 3971 and len(initial_late) == 2,
            '3971 original missing and two already-bound original states')
    require(sum(record['state']['phase'] == 53 for record in initial_free) == 227,
            '227 original missing phase53 literals')
    initial_keys = set()
    for record in initial_free:
        state = record['state']
        key = (state['phase'], *state['key'])
        actual = full_state(stages, key)
        require(25 <= key[0] <= 53 and key not in initial_keys and actual['prefix'] == state['prefix'],
                'Exact unique original requested state')
        initial_keys.add(key)
        saved = saved_provider(key, False)
        require(saved is not None and saved['kind'] == 'FREE65_NEGATIVE', 'Exact original completed negative')
        origin = record['computational_provider']
        own = saved['saved_record']
        require(origin['history'] == own['origin'] and
                origin['original'] == session.config['inputs'][own['origin']]['pin'],
                'Exact initial negative origin')
        require(origin['entry_ordinal'] == own['entry_ordinal'] and
                origin['complete_saved_row'] == own['complete_saved_row'] and
                origin['tested_bit'] == own['tested_bit'], 'Exact original initial memo row')
    for record in initial_late:
        state = record['state']
        require(forest_provider((state['phase'], *state['key'])) is not None,
                'Previously bound two late states stay bound')
    old_nodes, old_provider_done, wants = retain_previous_records(session, data, stages, edges, initial_keys)
    session.document('SOURCE_CONTRACT.json', {
        'schema': 'p196-free65-compact-continuation-contract-v1',
        'phase_interval': [25, 65], 'original_initial_states': 3971, 'original_phase53_states': 227,
        'original_host_status': 'ORIGINAL_BYTES_RETAINED_NOT_ADOPTED',
        'original_termination': 'AGGREGATE_OUTPUT_LIMIT',
        'early_checker': 'guardedTripleForestStepClaim with gate=true and unchanged shortest-output guard',
        'late_checker': 'forestStepClaim with Terminal53Stronger79.terminalGuard',
        'reused_late_forest': 'W20ScalarT240.Terminal53Stronger79LateDelta.forests',
        'node_schema': ['phase', 'old_index', 'x', 'y', 'z', 'provider_id'],
        'branch_schema': ['phase', 'old_index', 'x', 'y', 'z', 'eta', 'source_low',
                          'h0', 'h1', 'h2', 'target_x', 'target_y', 'target_z',
                          'target_index_or_null', 'disposition_code', 'provider_id_or_null'],
        'provider_schema': ['provider_id', 'locator'],
        'memo_locator_schema': ['kind', 'input_key', 'field', 'level_ordinal', 'entry_ordinal', 'tested_bit_or_null'],
        'forest_locator_schema': ['kind', [['input_key', 'phase', 'row_ordinal']]],
        'external_reference_schema': ['phase', 'old_index', 'x', 'y', 'z', 'provider_id', 'reference_kind'],
        'dispositions': {
            '0': 'SAVED_EDGE_ABSENT_FULL_FINITE_IMPLICATION_REQUIRED',
            '1': 'REUSE_EXACT_EXISTING_LATE_FOREST',
            '2': 'EXPLICIT_SHORTER_PROVIDER_REQUIRED',
            '3': 'EXPAND_EXISTING_COMPLETED_NEGATIVE',
            '4': 'UNRESOLVED_NO_NEGATIVE_CLAIM'},
        'original_records': 'Complete original nodes and both branches stay in their authenticated immutable streams. Only their exact keys and locators are reused; no old scalar substitution is repeated.',
        'partial_lines': 'The fixed original input has zero partial lines and zero incomplete pairs. Any disagreement fails closed before a new scalar substitution.',
        'no_absence_premise': 'Every missing edge needs a complete partialEdgeB plus actual target-guard finite implication.',
        'shorter_stops': 'Original negative memo labels remain explicit finite-provider obligations, never Lean proofs.',
        'new_rows': 'Only previously completed FREE65 or LATE65 negative states may receive unwritten branch obligations.',
        'no_new_hypothesis': 'No phase55/56/57 profile, forced early carry code, endpoint premise or whole-cap claim is introduced.'})
    low_cache = {}
    new_rows = {phase: set() for phase in range(25, 66)}
    old_rows = {phase: set() for phase in range(25, 66)}
    new_keys = {phase: [] for phase in range(25, 66)}
    retained_keys = {phase: [] for phase in range(25, 66)}
    for key, locator in old_nodes.items():
        old_rows[key[0]].add(tuple(full_state(stages, key)['prefix']))
        retained_keys[key[0]].append([list(key), locator])
    provider_ids = {}
    provider_counts = Counter()
    unresolved_count = 0
    complete_new_pairs = 0
    reasons = ('SAVED_EDGE_ABSENT_FULL_FINITE_IMPLICATION_REQUIRED',
               'REUSE_EXACT_EXISTING_LATE_FOREST', 'EXPLICIT_SHORTER_PROVIDER_REQUIRED',
               'EXPAND_EXISTING_COMPLETED_NEGATIVE', 'UNRESOLVED_NO_NEGATIVE_CLAIM')
    def provider_id(provider):
        locator = compact_provider(provider)
        identity = json.dumps(locator, ensure_ascii=False, separators=(',', ':'))
        number = provider_ids.get(identity)
        if number is None:
            number = len(provider_ids)
            provider_ids[identity] = number
            session.record('PROVIDERS.jsonl', [number, locator])
        return number
    def record_provider(key, provider, reference_kind):
        number = provider_id(provider)
        provider_counts[provider['kind']] += 1
        session.record('EXTERNAL_REFERENCES.jsonl', [*key, number, reference_kind])
        return number
    for phase in range(25, 66):
        session.budget()
        for key in sorted(wants[phase]):
            session.budget()
            if key in old_nodes or key in old_provider_done:
                session.counts['old_requests_skipped_without_scalar_evaluation'] += 1
                continue
            state = full_state(stages, key)
            existing = forest_provider(key)
            if existing is not None:
                record_provider(key, existing, 'requested_state')
                continue
            saved = saved_provider(key)
            if saved is not None and saved['kind'] in ('ONE_NEGATIVE', 'TWO_NEGATIVE', 'THIRD_NEGATIVE'):
                record_provider(key, saved, 'requested_state')
                continue
            if saved is None or phase == 65:
                unresolved_count += 1
                session.record('UNRESOLVED.jsonl', {'key': list(key),
                               'reason': 'NO_EXPANDABLE_COMPLETED_NEGATIVE',
                               'provider_id': None if saved is None else provider_id(saved),
                               'no_negative_claim': True})
                continue
            session.counts['nodes'] += 1
            session.budget()
            new_rows[phase].add(tuple(state['prefix']))
            new_keys[phase].append(list(key))
            session.record('NODES.jsonl', [*key, provider_id(saved)])
            equations = fixed_two_edges(stages, edges, data['leftRows'], key, low_cache)
            for equation in equations:
                session.counts['links'] += 1
                session.counts['fixed_scalar_edge_substitutions'] += 1
                session.budget()
                original_edge = equation['saved_edge']
                target_index = None
                target_provider_id = None
                if original_edge is None:
                    disposition = 0
                else:
                    target_index = original_edge['edge'][2]
                    target = (phase + 1, target_index, *equation['target_extras'])
                    full_state(stages, target)
                    existing = forest_provider(target)
                    target_saved = saved_provider(target)
                    if existing is not None:
                        disposition = 1
                        target_provider_id = record_provider(target, existing, 'branch_target')
                    elif target_saved is not None and target_saved['kind'] in ('ONE_NEGATIVE', 'TWO_NEGATIVE', 'THIRD_NEGATIVE'):
                        disposition = 2
                        target_provider_id = record_provider(target, target_saved, 'branch_target')
                    elif target_saved is not None and phase + 1 < 65:
                        disposition = 3
                        target_provider_id = provider_id(target_saved)
                        if target not in wants[phase + 1]:
                            require(target not in old_nodes and target not in old_provider_done,
                                    'A retained completed state was omitted from its original request set')
                            session.counts['requested_nodes'] += 1
                            session.budget()
                            wants[phase + 1].add(target)
                    else:
                        disposition = 4
                        unresolved_count += 1
                        target_provider_id = None if target_saved is None else provider_id(target_saved)
                        session.record('UNRESOLVED.jsonl', {
                            'source': list(key), 'eta': equation['eta'], 'target': list(target),
                            'provider_id': target_provider_id, 'no_negative_claim': True})
                session.reasons[reasons[disposition]] += 1
                session.record('BRANCHES.jsonl', [*key, equation['eta'], equation['source_low'],
                               equation['h0'], equation['h1'], equation['h2'],
                               *equation['target_extras'], target_index, disposition, target_provider_id])
            complete_new_pairs += 1
    require(session.counts['links'] == 2 * session.counts['nodes'] == 2 * complete_new_pairs,
            'Both fresh scalar obligations retained for every newly expanded source')
    require(session.counts['old_requests_skipped_without_scalar_evaluation'] == len(old_nodes) + len(old_provider_done),
            'Every prior completed request reused without a scalar call')
    require(not new_rows[65] and not old_rows[65], 'No terminal65 negative source row')
    combined_rows = 0
    for phase in range(25, 66):
        session.budget()
        rows = old_rows[phase] | new_rows[phase]
        combined_rows += len(rows)
        session.record('NEW_LEVELS.jsonl', {
            'phase': phase, 'depth': 15 - ((phase - 1) // 4 - 5),
            'rows': [list(row) for row in sorted(rows)],
            'retained_state_locators': sorted(retained_keys[phase]),
            'new_state_keys': sorted(new_keys[phase]),
            'retained_node_stream': session.config['inputs']['prior_nodes']['pin'],
            'qualification': 'Literal finite-obligation set; no memo status or absent edge is a proof.'})
    return {'initial_free65_states': 3971, 'initial_free65_phase53_states': 227,
            'already_bound_late65_states': 2,
            'retained_expanded_state_keys': len(old_nodes),
            'fresh_expanded_state_keys': session.counts['nodes'],
            'combined_expanded_state_keys': len(old_nodes) + session.counts['nodes'],
            'combined_distinct_physical_rows': combined_rows,
            'fresh_provider_locator_count': len(provider_ids),
            'external_provider_counts': dict(provider_counts),
            'unresolved_occurrences': unresolved_count,
            'old_scalar_substitutions_repeated': 0,
            'original_failed_extraction_adopted': False,
            'formal_finite_certificates': 'NOT_YET_GENERATED_OR_INVOKED',
            'unknowns_never_classified': True, 'saved_edge_absence_never_proof': True}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--activation-pin', required=True)
    args = parser.parse_args()
    require(re.fullmatch(r'[0-9a-f]{40}', args.activation_pin) is not None, 'Activation Git identity')
    raw_config = read_small(BINDINGS)
    config = strict_json(raw_config)
    raw_activation = read_small(ACTIVATION)
    activation = strict_json(raw_activation)
    require(pin(raw_activation)['git_blob'] == args.activation_pin, 'Activation identity')
    require(config['ready'] is False and config['limits'] == LIMITS, 'Frozen inert binding/limits')
    require(activation['ready'] is True and activation['bindings'] == pin(raw_config), 'Reviewed activation binding')
    require(activation['source'] == config['worker'] == pin(read_small(SOURCE)), 'Exact worker source')
    require(isinstance(activation['source_review'], dict) and re.fullmatch(r'[0-9a-f]{40}', activation['source_review'].get('git_blob', '')) is not None, 'Independent source review required')
    require(config['output'] == str(OUTPUT), 'Fixed fresh output path')
    expected_keys = set(META_KEYS) | set(STREAM_KEYS)
    require(set(config['inputs']) == expected_keys, 'Exact fixed input scope')
    require(not OUTPUT.exists() and not OUTPUT.is_symlink(), 'Output latch already exists')
    session = Session(config, activation)
    try:
        session.document('EXTRACTION_STARTED.json', {'source': config['worker'], 'activation': pin(raw_activation),
                         'bindings': pin(raw_config), 'limits': LIMITS, 'attempt': 1,
                         'feasibility_query_calls': 0, 'classification_updates': 0,
                         'fixed_scalar_edge_substitutions': 'PENDING_ONLY_UNWRITTEN_NODE_OBLIGATIONS',
                         'previous_failed_extraction': config['previous_extraction']})
        summary = extract(session)
        receipt = session.finalize(summary)
        print(json.dumps(receipt), flush=True)
    except BaseException as error:
        session.failure(error)
        raise


if __name__ == '__main__':
    main()
