"""First controls for the new P196 cutoff emitter only; no solver or old emitter.

The fixtures are synthetic transition valuations, not original P196 candidates.
This checks the new four-family delta, including deliberately invalid inputs.
The complete original closure/safety/seed checks remain the driver's obligation.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import os

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'first36_reachable_constructor/controls'
ADAPTER = ROOT / 'anchored_reachable_constructor/reachable_cutoff_adapter.py'
ADAPTER_SHA = '0e2f956ae6d87209153718dd79996bb477f2d2a771ed89a0c19199b8fee405b4'
FAMILIES = ['cutoff_prefix', 'upward_closure',
            'earlier_source_discovery', 'reachable_predecessor']
EXPECTED = {
    20: {'families': [0, 0, 0, 0], 'clauses': 0, 'variables': 0,
         'literals': 0, 'width': 0},
    21: {'families': [0, 380, 1, 0], 'clauses': 381, 'variables': 1,
         'literals': 1141, 'width': 381},
    23: {'families': [2, 1197, 3, 114], 'clauses': 1316, 'variables': 3,
         'literals': 50395, 'width': 438},
    36: {'families': [15, 8360, 16, 4560], 'clauses': 12951, 'variables': 16,
         'literals': 2460166, 'width': 685},
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(',', ':'), allow_nan=False)


def write_new(path, data):
    with path.open('x') as handle:
        json.dump(data, handle, indent=2)
        handle.write('\n')
        handle.flush()
        os.fsync(handle.fileno())


class Ids:
    def __init__(self):
        self.top = 0
        self.keys = {}
        self.reverse = {}

    def id(self, key):
        if key not in self.keys:
            self.top += 1
            self.keys[key] = self.top
            self.reverse[self.top] = key
        return self.keys[key]


def fixture(name, active, transitions=None, false_families=()):
    return {'name': name, 'active': set(active), 'transitions': transitions or {},
            'expected_false_families': list(false_families)}


def fixtures(n):
    if n == 20:
        return [fixture('no_free_states', [])]
    if n == 21:
        return [fixture('single_unused_state', []),
                fixture('single_discovered_state', [20], {(0, 0): 20}),
                fixture('active_state_without_discovery', [20],
                        false_families=['earlier_source_discovery'])]
    if n == 23:
        return [
            fixture('inactive_tail_arbitrary_rows', [],
                    {(20, 0): 22, (21, 5): 22, (22, 4): 21}),
            fixture('one_active_state_with_arbitrary_tail', [20],
                    {(0, 0): 20, (21, 5): 22, (22, 4): 21}),
            fixture('ordered_same_row_discoveries', [20, 21, 22],
                    {(0, 0): 20, (20, 0): 21, (20, 1): 22}),
            fixture('ordered_earlier_row_discoveries', [20, 21, 22],
                    {(0, 0): 20, (20, 0): 21, (21, 0): 22}),
            fixture('reversed_free_row_discoveries', [20, 21, 22],
                    {(0, 0): 20, (20, 0): 22, (20, 1): 21},
                    ['reachable_predecessor']),
            fixture('active_row_enters_inactive_label', [20],
                    {(0, 0): 20, (20, 0): 21}, ['upward_closure']),
            fixture('active_label_has_no_incoming_discovery', [20, 21],
                    {(0, 0): 20}, ['earlier_source_discovery']),
            fixture('membership_has_a_hole', [21], {(0, 0): 21}, ['cutoff_prefix']),
            fixture('anchor_enters_inactive_free_state', [],
                    {(0, 0): 20}, ['upward_closure']),
        ]
    if n == 36:
        chain = {(0, 0): 20}
        chain.update({(q - 1, 0): q for q in range(21, n)})
        return [fixture('native36_minimum_cutoff_arbitrary_tail', [],
                        {(20, 0): 35, (35, 18): 21}),
                fixture('native36_intermediate_cutoff', [20],
                        {(0, 0): 20, (21, 0): 35, (35, 18): 21}),
                fixture('native36_maximum_cutoff_ordered_chain', range(20, n), chain)]
    raise ValueError('Unreviewed fixture size')


def semantic_false_families(n, case):
    """Check transition conditions directly, without reading emitted clauses."""
    active = set(range(20)) | case['active']
    transition = case['transitions']
    step = lambda s, a: transition.get((s, a), 0)
    need(all(20 <= q < n for q in case['active']), 'Fixture active label range')
    need(all(0 <= s < n and 0 <= a < 19 and 0 <= q < n
             for (s, a), q in transition.items()), 'Fixture transition range')
    answers = {
        'cutoff_prefix': all(q - 1 in active for q in active if q > 20),
        'upward_closure': all(step(s, a) in active
                              for s in active for a in range(19)),
        'earlier_source_discovery': all(
            any(step(s, a) == q for s in range(q) for a in range(19))
            for q in case['active']),
        'reachable_predecessor': all(
            q <= 20 or any(step(t, b) == q - 1
                           for t in range(s + 1) for b in range(19)
                           if (t, b) < (s, a))
            for s in case['active'] for a in range(19)
            for q in [step(s, a)]),
    }
    return [name for name in FAMILIES if not answers[name]]


class Learner:
    def __init__(self, n, cases=()):
        self.k = n
        self.ids = Ids()
        for source in range(n):
            for symbol in range(19):
                for target in range(n):
                    self.ids.id(('d', source, symbol, target))
        self.original_ids = dict(self.ids.keys)
        self._anchored_successor_order_applied = True
        self.cases = list(cases)
        self.count = self.literal_count = self.width = 0
        self.digest = hashlib.sha256()
        self.family_counts = {name: 0 for name in FAMILIES}
        self.failures = {case['name']: {name: 0 for name in FAMILIES} for case in cases}

    def family_at(self, index):
        end = 0
        for name, count in zip(FAMILIES, EXPECTED[self.k]['families'], strict=True):
            end += count
            if index < end:
                return name
        raise ValueError('Emitter produced an unexpected extra clause')

    def truth(self, variable, case):
        key = self.ids.reverse[variable]
        if key[0] == 'd':
            _, source, symbol, target = key
            return case['transitions'].get((source, symbol), 0) == target
        need(key[0] == 'P196AnchoredReachableCutoffV1' and len(key) == 2,
             'Unexpected variable namespace')
        return key[1] in case['active']

    def clause(self, clause):
        need(isinstance(clause, list) and all(type(v) is int and v != 0
             and abs(v) <= self.ids.top for v in clause), 'Malformed emitted clause')
        family = self.family_at(self.count)
        self.count += 1
        self.family_counts[family] += 1
        self.literal_count += len(clause)
        self.width = max(self.width, len(clause))
        self.digest.update((' '.join(map(str, clause)) + ' 0\n').encode())
        for case in self.cases:
            satisfied = any(self.truth(abs(v), case) == (v > 0) for v in clause)
            if not satisfied:
                self.failures[case['name']][family] += 1


def assert_original_ids_unchanged(learner):
    need(all(learner.ids.keys[key] == value for key, value in learner.original_ids.items()),
         'An original transition variable was replaced')


def control_size(adapter, n):
    cases = fixtures(n)
    for case in cases:
        need(semantic_false_families(n, case) == case['expected_false_families'],
             'Hand-labeled semantic fixture differs: ' + case['name'])
    learner = Learner(n, cases)
    before = learner.ids.top
    record = adapter.add_reachable_cutoff_order(learner, adapter.expected_parent_record(n))
    expected = EXPECTED[n]
    need(learner.count == record['clauses'] == expected['clauses'] and
         learner.literal_count == record['literals'] == expected['literals'] and
         learner.width == record['maximum_clause_length'] == expected['width'] and
         learner.ids.top - before == record['new_variables'] == expected['variables'],
         'Independent emitted size/literal/width accounting differs')
    need(learner.family_counts == record['clause_families'] ==
         dict(zip(FAMILIES, expected['families'], strict=True)), 'Family accounting differs')
    assert_original_ids_unchanged(learner)
    need(set(learner.ids.keys) - set(learner.original_ids) ==
         {('P196AnchoredReachableCutoffV1', q) for q in range(20, n)},
         'The emitter allocated another namespace')
    for key in ['new_transition_variables', 'new_prefix_seen_variables',
                'anchor_clauses_reemitted', 'native_query_calls', 'solver_solve_calls']:
        need(record[key] == 0, 'Old block or query was invoked')
    for key in ['cutoff_fixed_in_advance', 'all_states_reachable_requirement',
                'unreachable_tail_outgoing_constraints', 'unused_state_occurrence_requirement',
                'original_transition_and_final_constraints_replaced',
                'lean_theorem_asserted_by_this_program']:
        need(record[key] is False, 'Scope flag changed')
    rows = []
    for case in cases:
        false_families = [name for name in FAMILIES if learner.failures[case['name']][name]]
        need(false_families == case['expected_false_families'],
             'Emitted clause truth differs: ' + case['name'])
        rows.append({'name': case['name'], 'active_free_states': sorted(case['active']),
                     'transition_overrides': [[s, a, q] for (s, a), q in
                                              sorted(case['transitions'].items())],
                     'expected_false_families': case['expected_false_families'],
                     'actual_false_family_counts': learner.failures[case['name']],
                     'direct_semantics_agree': True})
    before_repeat = (learner.count, learner.ids.top, dict(learner.ids.keys))
    try:
        adapter.add_reachable_cutoff_order(learner, adapter.expected_parent_record(n))
    except ValueError as exc:
        need(str(exc) == 'Reachable cutoff constraints were already emitted',
             'Duplicate block failed for an unexpected reason')
    else:
        raise ValueError('Duplicate emitter was accepted')
    need(before_repeat == (learner.count, learner.ids.top, learner.ids.keys),
         'Duplicate rejection changed clauses or IDs')
    return {'states': n, 'record': record, 'actual_clause_stream_sha256': learner.digest.hexdigest(),
            'original_transition_ids_preserved': True, 'valuations': rows,
            'duplicate_emission_rejected_without_change': True}


def guard_controls(adapter):
    rows = []
    for name in ['wrong_parent_record', 'missing_parent_flag',
                 'preexisting_cutoff_namespace', 'missing_original_transition']:
        learner = Learner(21)
        record = adapter.expected_parent_record(21)
        if name == 'wrong_parent_record':
            record['clauses'] += 1
            expected = 'The exact original anchored block record differs'
        elif name == 'missing_parent_flag':
            learner._anchored_successor_order_applied = False
            expected = 'The unchanged anchored-successor block must precede this extension'
        elif name == 'preexisting_cutoff_namespace':
            learner.ids.id(('P196AnchoredReachableCutoffV1', 20))
            expected = 'The cutoff namespace must allocate exactly fresh consecutive IDs'
        else:
            value = learner.ids.keys.pop(('d', 0, 0, 20))
            learner.ids.reverse.pop(value)
            expected = 'Required original transition atoms were not allocated'
        before = learner.ids.top
        try:
            adapter.add_reachable_cutoff_order(learner, record)
        except ValueError as exc:
            need(str(exc) == expected, 'Unexpected guard rejection: ' + name)
        else:
            raise ValueError('Invalid adapter input was accepted: ' + name)
        need(learner.count == 0, 'Invalid input emitted a clause')
        need(learner.ids.top - before == (1 if name == 'missing_original_transition' else 0),
             'Unexpected allocation during preflight rejection')
        rows.append({'name': name, 'rejection': expected, 'clauses_emitted': 0,
                     'fresh_ids_before_rejection': learner.ids.top - before})
    return rows


def main():
    need(__debug__, 'Controls require unoptimized Python')
    need(sha(ADAPTER) == ADAPTER_SHA, 'Frozen new adapter identity changed')
    review_path = D / 'independent_controls_review.json'
    review = json.loads(review_path.read_bytes())
    need(review['status'] == 'PASS_NEW_REACHABLE_CUTOFF_CONTROLS_SOURCE_REVIEW' and
         review['adapter_sha256'] == ADAPTER_SHA and
         review['control_program_sha256'] == sha(Path(__file__).resolve()),
         'Independent source-bound control review required')
    need(not (D / 'execution_started.json').exists() and not (D / 'result.json').exists(),
         'Do not repeat completed or partially executed controls')
    write_new(D / 'execution_started.json', {
        'schema': 'p196-new-reachable-cutoff-controls-invocation-v1',
        'adapter_sha256': ADAPTER_SHA, 'control_program_sha256': sha(Path(__file__).resolve()),
        'independent_review_sha256': sha(review_path), 'status': 'STARTED'})
    spec = importlib.util.spec_from_file_location('new_p196_reachable_cutoff_controls', ADAPTER)
    adapter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    result = {
        'schema': 'p196-new-reachable-cutoff-controls-result-v1', 'status': 'PASS',
        'scope': 'Only new four-family emitter on synthetic transition valuations; not original P196 candidates.',
        'adapter_sha256': ADAPTER_SHA, 'control_program_sha256': sha(Path(__file__).resolve()),
        'independent_review_sha256': sha(review_path),
        'sizes': [control_size(adapter, n) for n in [20, 21, 23, 36]],
        'preflight_rejections': guard_controls(adapter),
        'old_emitter_calls': 0, 'old_control_calls': 0, 'native_query_calls': 0,
        'solver_calls': 0, 'Lean_calls': 0, 'old_proof_replays': 0,
        'theorem_acceptance_claimed': False,
        'original_closure_safety_seed_and_candidate_validation_still_required': True}
    need(sha(ADAPTER) == ADAPTER_SHA, 'Adapter changed during controls')
    write_new(D / 'result.json', result)
    print(json.dumps({'status': result['status'], 'result_sha256': sha(D / 'result.json'),
                      'sizes': [20, 21, 23, 36], 'valuations': sum(len(r['valuations']) for r in result['sizes']),
                      'preflight_rejections': len(result['preflight_rejections']),
                      'old_control_calls': 0, 'solver_calls': 0, 'Lean_calls': 0}))


if __name__ == '__main__':
    main()
