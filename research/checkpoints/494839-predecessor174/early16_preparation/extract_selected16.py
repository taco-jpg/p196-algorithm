"""Extract selected saved negative obligations; never evaluate a transition.

Only the sixteen fixed decisions and existing false comparison rows are
followed.  A historical negative label is retained as a provider obligation,
not converted into a Lean theorem.  Missing rows/edges never imply falsity.
The complete source is inert until an independently bound activation exists.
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
PREP = ROOT / 'frontier_selected16_early_graph_preparation'
OUTPUT = ROOT / 'frontier_selected16_early_graph_execution01'
BINDINGS = PREP / 'BINDINGS.json'
ACTIVATION = PREP / 'ACTIVATION.json'
SOURCE = PREP / 'extract_selected16.py'
SELECTED = tuple([(171, j) for j in (1, 2, 5, 6)] +
                 [(165, j) for j in range(4)] +
                 [(164, j) for j in range(4)] +
                 [(166, j) for j in range(4)])
LIMITS = {'worker_wall_seconds': 110, 'host_wall_seconds': 120,
          'address_space_bytes': 2147483648,
          'aggregate_output_bytes': 268435456,
          'nodes': 250000, 'links': 500000,
          'input_file_bytes': 67108864, 'input_line_bytes': 4194304,
          'input_total_bytes': 536870912}
META_KEYS = ('comparison', 'decisions', 'flat', 'thirdBase', 'context_join',
             'context_records', 'terminal_frontier', 'provider_api',
             'provider_peer', 'provider_source')
FRESH = {'FRESH_FORCED', 'FRESH_FUTURE'}
INHERITED = {'ONE_NEGATIVE', 'TWO_NEGATIVE', 'THIRD_NEGATIVE',
             'FREE65_NEGATIVE', 'LATE65_NEGATIVE', 'TWO_FORCED_NEGATIVE',
             'THIRD_FORCED_NEGATIVE', 'FREE65_FORCED_NEGATIVE'}
REJECTIONS = {'FORCED_CARRY_MISMATCH', 'SAVED_PREFIX_EDGE_ABSENT'}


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
        require(self.output_bytes + len(raw) <= LIMITS['aggregate_output_bytes'] - 131072,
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
        result = {'schema': 'p196-selected16-early-saved-graph-extraction-v1',
                  'status': 'COMPLETE_SAVED_GRAPH_WITH_EXPLICIT_PROVIDER_OBLIGATIONS',
                  'complete': True, 'summary': summary, 'counts': dict(self.counts),
                  'stopping_labels': dict(self.reasons), 'artifacts': artifacts,
                  'authenticated_inputs': self.authenticated,
                  'activation': self.activation,
                  'elapsed_seconds_before_final_write': time.monotonic() - self.start,
                  'source_native_status': 'NOT_INVOKED',
                  'query_calls': 0, 'transition_evaluations': 0,
                  'incoming_enumerations': 0, 'Lean_invocations': 0,
                  'qualification': 'Saved-record extraction only. Every external label remains a proof-provider obligation; no original15 exclusion or arbitrary incoming membership is established.'}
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
            value = {'schema': 'p196-selected16-early-extraction-failure-v1',
                     'status': 'PARTIAL_BYTES_RETAINED_NOT_ADOPTED',
                     'type': type(error).__name__, 'message': str(error)[:4096],
                     'elapsed_seconds': time.monotonic() - self.start,
                     'counts': dict(self.counts), 'stopping_labels': dict(self.reasons),
                     'authenticated_inputs': self.authenticated,
                     'no_query_or_transition_evaluation': True,
                     'result_not_adopted_even_if_present': True}
            raw = (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()
            require(len(raw) <= 131072, 'Failure receipt reserve')
            with (OUTPUT / 'FAILURE.json').open('xb') as handle:
                handle.write(raw)
                handle.flush()
                os.fsync(handle.fileno())


def forced_key(index, extras, code):
    x, y, z = extras
    return (((index * 19 + x) * 19 + y) * 19 + z) * 8 + code


def decode(kind, key):
    if kind == 'future':
        require(isinstance(key, tuple) and len(key) == 4, 'Future key shape')
        index, x, y, z = key
        code = None
    else:
        require(integer(key), 'Forced key type')
        packed, code = divmod(key, 8)
        packed, z = divmod(packed, 19)
        packed, y = divmod(packed, 19)
        index, x = divmod(packed, 19)
    require(integer(index) and all(integer(v, 19) for v in (x, y, z)), 'Decoded state bounds')
    return index, [x, y, z], code


def node_id(kind, phase, key):
    payload = ','.join(map(str, key)) if kind == 'future' else str(key)
    return kind + ':' + str(phase) + ':' + payload


def full_state(stages, kind, phase, key):
    index, extras, code = decode(kind, key)
    require(phase in stages and index < len(stages[phase]['states']), 'Stored row index')
    if kind == 'forced':
        require(22 <= phase <= 24 and code < 2 ** (25 - phase), 'Remaining forced-code range')
    prefix = stages[phase]['states'][index] + extras
    return {'id': node_id(kind, phase, key), 'kind': kind, 'phase': phase,
            'key': list(key) if kind == 'future' else key,
            'old_index': index, 'extras': extras, 'prefix': prefix,
            'retained_depth': len(stages[phase]['states'][index]),
            'full_depth': len(prefix), 'remaining_forced_code': code}


def provider_for(reason, comparison):
    mapping = {'ONE_NEGATIVE': ['firstBase', 'firstDelta'],
               'TWO_NEGATIVE': ['twoBase', 'twoDelta'],
               'THIRD_NEGATIVE': ['thirdBase', 'thirdDelta'],
               'FREE65_NEGATIVE': ['resume0', 'resume1'],
               'LATE65_NEGATIVE': ['lateBase'],
               'TWO_FORCED_NEGATIVE': ['twoBase', 'twoDelta'],
               'THIRD_FORCED_NEGATIVE': ['thirdBase'],
               'FREE65_FORCED_NEGATIVE': ['resume0', 'resume1']}
    return {'recorded_label': reason,
            'computational_provider_inputs': {k: comparison['inputs'][k] for k in mapping.get(reason, [])},
            'formal_provider': None,
            'status': 'EXPLICIT_UNRESOLVED_FORMAL_PROVIDER_OBLIGATION',
            'absence_is_not_impossibility': True}


def compact_locator(locator):
    return [locator['input_key'], locator['line'], locator['start_byte'],
            locator['end_byte'], locator['line_pin']['sha256']]


def request_node(session, wants, kind, phase, key, mask):
    wanted = wants[kind, phase]
    if key not in wanted:
        session.counts['requested_nodes'] += 1
        session.budget()
    wanted[key] = wanted.get(key, 0) | mask


def extract(session):
    data = {key: session.metadata(key) for key in META_KEYS}
    comp, details, third = data['comparison'], data['decisions'], data['thirdBase']
    join, prior = data['context_join'], data['context_records']
    config = session.config
    require(config['inputs']['flat']['pin'] == comp['inputs']['flat'], 'Exact flat input binding')
    require(config['inputs']['thirdBase']['pin'] == comp['inputs']['thirdBase'], 'Exact third input binding')
    require(config['inputs']['decisions']['pin'] == comp['decision_comparison'], 'Exact decision comparison')
    require(config['inputs']['context_records']['pin'] == join['prior_record_projection'], 'Context projection binding')
    require(prior['third_input'] == comp['inputs']['thirdBase'], 'Context third input binding')
    require(prior['frontier'] == config['inputs']['terminal_frontier']['pin'], 'Existing frontier binding')
    require(data['terminal_frontier']['input_comparison'] == config['inputs']['comparison']['pin'], 'Existing frontier comparison')
    require(config['inputs']['candidate_records']['pin'] == {k: details['candidate_comparison'][k] for k in ('git_blob', 'bytes', 'sha256')}, 'Candidate record binding')
    require(tuple((x['preimage_id'], x['future_identifier']) for x in join['selected_choices']) == SELECTED, 'Exact selected16 order')
    require(len(join['contexts']) == 4, 'Four source contexts')
    stages = {s['phase']: s for s in data['flat']['source_stages']}
    require(all(t in stages for t in range(22, 54)), 'Complete retained stages22..53')
    contexts = {c['id']: c for c in third['incoming_contexts']}
    preimages = {p['preimage']: p for p in third['incoming_preimages']}
    require(len(contexts) == 4 and len(preimages) == 146, 'Original incoming domain')
    prior_records = {tuple(r['decision_key']): r for r in prior['records']}
    decisions = {tuple(d['key']): d for d in details['complete_decisions']}
    phases = {(r['kind'], r['phase']): r for r in comp['fresh_phases']}
    wanted_phases = [('forced', t) for t in range(22, 25)] + [('future', t) for t in range(25, 54)]
    for kind, phase in wanted_phases:
        desc = phases[kind, phase]['comparisons']
        bound = config['inputs'][kind + '_' + str(phase)]
        require(bound['pin'] == {k: desc[k] for k in ('git_blob', 'bytes', 'sha256')}, 'Comparison record pin')
        require(bound['path'] == str(ROOT / 'semantic_stronger79_data_review' / desc['path']), 'Comparison record path')
    provider_api = data['provider_api']
    selected_defs = [r for r in provider_api['records'] if r['qualified_name'] == 'W20ScalarT240.Terminal53Stronger79LateDelta.selected53']
    require(len(selected_defs) == 1, 'Exact terminal selected53 definition')
    selected_literal = strict_json(selected_defs[0]['body'])
    frontier = data['terminal_frontier']['phase53_union']
    require(len(frontier) == len(selected_literal) == 220, 'Existing selected220 count')
    require(selected_literal == [r['prefix'] for r in frontier], 'Literal selected220 identity')
    terminal_keys = {tuple(r['state']): pos for pos, r in enumerate(frontier)}
    terminal_prefixes = {tuple(q) for q in selected_literal}
    require(len(terminal_keys) == len(frontier), 'Existing terminal keys unique')
    require(data['provider_peer']['actual_source'] == config['inputs']['provider_source']['pin']['git_blob'], 'Provider actual source pin')
    require(data['provider_peer']['status'] == 'CLOSED_SOURCE_DATA_API_PEER_NOT_COMPILED', 'Provider source-only qualification')
    terminal_provider = {'endpoint': 'W20ScalarT240.Terminal53Stronger79LateDelta.caps_selected53_excluded',
                         'source': config['inputs']['provider_source']['pin'],
                         'API': config['inputs']['provider_api']['pin'],
                         'peer': config['inputs']['provider_peer']['pin'],
                         'status': 'REVIEWED_SOURCE_ONLY_NOT_NATIVE_VERIFIED',
                         'premises': 'capsB width rows=true; b=0/80/160; 15<=width; same actual phase53 take7'}
    session.document('RETAINED_INCOMING_CONTEXTS.json', {'incoming_contexts': third['incoming_contexts'],
                     'incoming_preimages': [preimages[i] for i in (171, 165, 164, 166)],
                     'original_case_join': join['contexts'],
                     'qualification': 'Original numerical image records, not an actual-membership proof or an enumeration replay.'})
    session.document('SOURCE_CONTRACT.json', {'selection': [list(k) for k in SELECTED],
                     'phases': [22, 53], 'forced_phases': [22, 23, 24],
                     'complete_candidate_membership': 'Requires the independent universal actual incoming cover; saved representatives are not substitutes.',
                     'terminal_provider': terminal_provider,
                     'excluded_earlier_choices': join['earlier_negative_choices_require_existing_certificates'],
                     'excluded_absent_codes': join['absent_codes_require_physical_proof'],
                     'old_root11_selector_not_invoked': True,
                     'saved_branch_fields': ['eta', 'h0', 'h1', 'h2', 'x_next', 'y_next', 'z_next', 'old_next_index', 'recorded_truth', 'label'],
                     'external_provider_catalog': {reason: provider_for(reason, comp) for reason in sorted(INHERITED | REJECTIONS)},
                     'compact_record_schemas': {
                         'INITIAL_CANDIDATES': ['selection_index', 'candidate_position', 'context_triple_index', 'node_id', 'recorded_truth', 'recorded_label'],
                         'NODES': ['node_id', 'selection_mask', 'old_index', 'extras', 'remaining_forced_code', 'full_prefix', 'original_comparison_row', 'original_line_locator'],
                         'LINKS': ['source_node_id', 'original_branch_position', 'eta', 'selection_mask', 'target_node_id_or_null', 'stored_old_edge_locator_or_null', 'recorded_label', 'disposition'],
                         'original_line_locator': ['input_key', 'one_based_line', 'start_byte', 'end_byte', 'line_sha256'],
                         'stored_old_edge_locator': ['destination_phase', 'edge_index', 'complete_original_edge'],
                         'EXTERNAL_OBLIGATIONS': 'Each record retains the complete target/source state and refers to external_provider_catalog by its original label. It is not a proof of exclusion.'},
                     'line_file_pins': {key: value['pin'] for key, value in config['inputs'].items()},
                     'branch_order': 'Original preferred order is preserved; both eta=0 and eta=1 must be present.'})
    coverage = {}
    for row, locator in session.lines('candidate_records'):
        require(isinstance(row, dict) and isinstance(row.get('key'), list), 'Candidate row schema')
        key = tuple(row['key'])
        if key in SELECTED:
            require(key not in coverage, 'Duplicate selected candidate line')
            coverage[key] = (row, locator)
    require(set(coverage) == set(SELECTED), 'Every selected candidate line retained')
    wants = {pair: {} for pair in wanted_phases}
    selected_case_records = []
    masks_for_preimage = Counter()
    for ordinal, key in enumerate(SELECTED):
        session.budget()
        choice = join['selected_choices'][ordinal]
        saved = prior_records[key]
        require(choice['selected220_record'] == saved, 'Whole same-context record identity')
        require(decisions[key]['class'] == 'FRESH_NEGATIVE', 'Selected decision must be recorded fresh-negative')
        pre = preimages[key[0]]
        ctx = contexts[pre['context']]
        require(pre['complete'] is True and ctx['complete'] is True, 'Complete saved incoming tables')
        require(pre['row21'] == saved['row21_take12'] and pre['old_index'] == saved['old_index'], 'Same incoming row/index')
        require(pre['c21'] == saved['c21'] == ctx['c21'] and pre['low21'] == saved['low21'] == ctx['low21'], 'Same incoming ports')
        require(pre['parameter'] == saved['parameter'], 'Same root parameter')
        require(stages[22]['states'][pre['old_index']] == saved['row22_take12'], 'Same actual phase22 retained prefix')
        row, locator = coverage[key]
        code = row['forced_code']
        require(integer(code, 8) and code == choice['packed_actual_code'] == saved['forced_code'], 'Same actual forced code')
        require(choice['bits'] == saved['forced_bits_c22_c23_c24'], 'Same actual forced bits')
        require(code == sum(bit << j for j, bit in enumerate(choice['bits'])), 'Forced code convention')
        require(row['same_context'] == pre['context'] == saved['same_context_id'], 'Same candidate context')
        indices = pre['candidate_indices']
        require(indices == sorted(set(indices)), 'Candidate indices distinct and ordered')
        require(row['source_candidate_count'] == row['audited_prefix_length'] == len(indices) == saved['source_candidate_count'], 'Complete selected candidate coverage')
        require([entry[0] for entry in row['records']] == indices, 'Exact candidate-index sequence')
        mask = 1 << ordinal
        masks_for_preimage[key[0]] |= mask
        selected_case_records.append({'selection_index': ordinal, 'decision_key': list(key),
                                      'saved_context': saved, 'saved_decision_comparison': decisions[key],
                                      'candidate_line': locator, 'candidate_count': len(indices),
                                      'remaining_forced_code_at22': code})
        for position, (candidate, truth, reason) in enumerate(row['records']):
            session.budget()
            require(type(truth) is int and truth == 0, 'A selected candidate is not saved-negative')
            require(integer(candidate, len(ctx['triples'])), 'Saved context triple index')
            q = ctx['triples'][candidate]
            extras = [q['x22'], q['y22'], q['z22']]
            nodekey = forced_key(pre['old_index'], extras, code)
            state = full_state(stages, 'forced', 22, nodekey)
            if reason == 'FRESH_FORCED':
                request_node(session, wants, 'forced', 22, nodekey, mask)
            else:
                require(reason in INHERITED, 'Unknown initial stopping label')
                session.record('EXTERNAL_OBLIGATIONS.jsonl', {
                    'origin': 'initial', 'selection_index': ordinal,
                    'candidate_position': position, 'context_triple_index': candidate,
                    'state': state, 'label': reason,
                    'status': 'EXPLICIT_UNRESOLVED_FORMAL_PROVIDER_OBLIGATION'})
                session.counts['initial_external_obligations'] += 1
                session.reasons[reason] += 1
            session.record('INITIAL_CANDIDATES.jsonl', [ordinal, position, candidate,
                           state['id'], truth, reason])
            session.counts['selected_saved_candidates'] += 1
    session.document('SELECTED_DECISIONS.json', selected_case_records)
    for preimage_id in (171, 165, 164, 166):
        pre = preimages[preimage_id]
        ctx = contexts[pre['context']]
        chosen = set(pre['candidate_indices'])
        for n, q in enumerate(ctx['triples']):
            if n in chosen:
                continue
            session.budget()
            variants = [{'selection_index': k, 'forced_code': coverage[key][0]['forced_code']}
                        for k, key in enumerate(SELECTED) if key[0] == preimage_id]
            extras = [q['x22'], q['y22'], q['z22']]
            session.record('OMITTED_CONTEXT_TRIPLES.jsonl', {
                'preimage': preimage_id, 'context': pre['context'], 'context_triple_index': n,
                'old_index': pre['old_index'], 'extras': extras,
                'prefix': stages[22]['states'][pre['old_index']] + extras,
                'selection_mask': masks_for_preimage[preimage_id], 'forced_variants': variants,
                'status': 'NOT_IN_ORIGINAL_CANDIDATE_LIST_UNRESOLVED_PROVIDER',
                'negative_classification': None,
                'obligation': 'Establish actual exclusion or coverage from an existing formal provider; this set difference alone proves neither.'})
            session.counts['omitted_context_triples'] += 1
    old_edges = {}
    for t in range(22, 53):
        edge_map = {}
        for pos, edge in enumerate(stages[t + 1]['edges']):
            require(isinstance(edge, list) and len(edge) == 3, 'Stored old edge schema')
            i, carry, j = edge
            pair = (i, carry)
            require(pair not in edge_map, 'Ambiguous stored old edge')
            edge_map[pair] = (j, pos, edge)
        old_edges[t] = edge_map
    for kind, phase in wanted_phases:
        selected = wants[kind, phase]
        found = set()
        for row, locator in session.lines(kind + '_' + str(phase), phases[kind, phase]['states']):
            require(isinstance(row, list) and len(row) == 3, 'Saved node row schema')
            rawkey, value, branches = row
            key = tuple(rawkey) if kind == 'future' else rawkey
            if key not in selected:
                continue
            require(key not in found, 'Duplicate selected saved node')
            found.add(key)
            require(type(value) is int and value == 0, 'Fresh-negative target has no false comparison row')
            require(isinstance(branches, list) and len(branches) == 2, 'False row must retain both branches')
            require(all(isinstance(branch, list) and len(branch) == 10 for branch in branches), 'Saved branch arity')
            require(sorted(branch[0] for branch in branches) == [0, 1], 'Exact both-bit coverage; preserve original order')
            state = full_state(stages, kind, phase, key)
            mask = selected[key]
            session.counts['nodes'] += 1
            session.budget()
            session.record('NODES.jsonl', [state['id'], mask, state['old_index'],
                           state['extras'], state['remaining_forced_code'], state['prefix'],
                           row, compact_locator(locator)])
            if phase == 53:
                require(kind == 'future', 'Terminal53 must be future mode')
                matched = key in terminal_keys and tuple(state['prefix']) in terminal_prefixes
                if matched:
                    require(frontier[terminal_keys[key]]['prefix'] == state['prefix'], 'Exact terminal key-prefix join')
                session.record('TERMINAL53_JOIN.jsonl', {'state': state, 'selection_mask': mask,
                               'selected220_position': terminal_keys.get(key), 'matched': matched,
                               'provider': terminal_provider if matched else None,
                               'status': 'EXACT_DATA_JOIN_PROVIDER_SOURCE_ONLY' if matched else 'UNRESOLVED_TERMINAL_WITHOUT_PROVIDER'})
                session.counts['terminal53_nodes'] += 1
                session.counts['terminal53_unmatched'] += int(not matched)
                continue
            for branch_position, branch in enumerate(branches):
                require(isinstance(branch, list) and len(branch) == 10, 'Saved branch arity')
                eta, h0, h1, h2, xp, yp, zp, j, truth, reason = branch
                require(all(integer(c, 2) for c in (eta, h0, h1, h2)), 'Saved carry tags')
                require(all(integer(v, 19) for v in (xp, yp, zp)), 'Saved next extras')
                require(truth is False, 'Selected negative branch must retain false outcome')
                require(reason in FRESH | INHERITED | REJECTIONS, 'Unknown saved branch label')
                edge = old_edges[phase].get((state['old_index'], h0))
                if reason == 'FORCED_CARRY_MISMATCH':
                    require(kind == 'forced' and h0 != (state['remaining_forced_code'] & 1) and j is None, 'Mismatch label binding')
                else:
                    if kind == 'forced':
                        require(h0 == (state['remaining_forced_code'] & 1), 'Same forced source carry')
                    if reason == 'SAVED_PREFIX_EDGE_ABSENT':
                        require(edge is None and j is None, 'Saved edge-absence label binding')
                    else:
                        require(edge is not None and integer(j) and edge[0] == j, 'Exact stored old-edge join')
                next_kind = 'forced' if kind == 'forced' and phase < 24 else 'future'
                next_key = None
                target = None
                if j is not None:
                    next_key = forced_key(j, [xp, yp, zp], state['remaining_forced_code'] >> 1) if next_kind == 'forced' else (j, xp, yp, zp)
                    target = full_state(stages, next_kind, phase + 1, next_key)
                stored_edge = None if edge is None else [phase + 1, edge[1], edge[2]]
                if reason in FRESH:
                    require(target is not None, 'Fresh successor lacks stored target')
                    require(reason == ('FRESH_FORCED' if next_kind == 'forced' else 'FRESH_FUTURE'), 'Fresh mode transition')
                    request_node(session, wants, next_kind, phase + 1, next_key, mask)
                    disposition = 'FOLLOW_EXISTING_FALSE_COMPARISON_ROW'
                else:
                    disposition = 'EXPLICIT_EXTERNAL_OR_REJECTION_PROOF_OBLIGATION'
                    session.record('EXTERNAL_OBLIGATIONS.jsonl', {
                        'origin': 'branch', 'source_node_id': state['id'],
                        'original_branch_position': branch_position,
                        'selection_mask': mask, 'target': target, 'label': reason,
                        'status': disposition})
                    session.counts['branch_external_obligations'] += 1
                    session.reasons[reason] += 1
                session.counts['links'] += 1
                session.budget()
                session.record('LINKS.jsonl', [state['id'], branch_position, eta, mask,
                               None if target is None else target['id'], stored_edge, reason, disposition])
        missing = set(selected) - found
        if missing:
            for key in sorted(missing):
                session.record('MISSING_COMPARISON_ROWS.jsonl', full_state(stages, kind, phase, key))
            raise ValueError('Fresh target missing its complete saved false row; absence is not impossibility')
        session.counts['processed_layers'] += 1
        session.flush()
        print(json.dumps({'phase': phase, 'kind': kind, 'selected_nodes': len(selected),
                          'cumulative_nodes': session.counts['nodes'], 'links': session.counts['links']}), flush=True)
    require(session.counts['processed_layers'] == 32, 'Exact layer count')
    require(session.counts['requested_nodes'] == session.counts['nodes'], 'Every requested fresh row retained')
    require(len(session.authenticated) == len(config['inputs']), 'Every input authenticated')
    return {'selected_decisions': 16, 'actual_contexts': 4,
            'parameters': [[15, 0, 9, 5], [15, 0, 18, 0], [15, 0, 18, 9]],
            'phase_range': [22, 53], 'all_terminal53_joined_selected220': session.counts['terminal53_unmatched'] == 0,
            'external_stops_are_formal_obligations': True,
            'omitted_context_triples_are_not_classified': True,
            'arbitrary_actual_incoming_membership_remains_external': True,
            'no_transition_or_old_selector_invocation': True}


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
    expected_keys = set(META_KEYS) | {'candidate_records'} | {'forced_' + str(t) for t in range(22, 25)} | {'future_' + str(t) for t in range(25, 54)}
    require(set(config['inputs']) == expected_keys, 'Exact fixed input scope')
    require(not OUTPUT.exists() and not OUTPUT.is_symlink(), 'Output latch already exists')
    session = Session(config, activation)
    try:
        session.document('EXTRACTION_STARTED.json', {'source': config['worker'], 'activation': pin(raw_activation),
                         'bindings': pin(raw_config), 'limits': LIMITS, 'attempt': 1,
                         'query_calls': 0, 'transition_evaluations': 0})
        summary = extract(session)
        receipt = session.finalize(summary)
        print(json.dumps(receipt), flush=True)
    except BaseException as error:
        session.failure(error)
        raise


if __name__ == '__main__':
    main()
