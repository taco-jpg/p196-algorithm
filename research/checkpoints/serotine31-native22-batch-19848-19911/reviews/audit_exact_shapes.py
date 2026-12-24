"""Independent literal/live-table audit. No solver, RUP evaluator, or Lean invocation."""
from collections import Counter, defaultdict
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
INPUT = Path('/workspace/scratch/4afafa01ec65/rup19592_19719/data')
PINS = {
    'rebased_core.cnf': '39e12842170f5c347992a5159eb34a86fb179af99d4116d331a51ac3b61b8529',
    'rebased_core.lrat': '9223b267a2d1dcdabe02bb3c701346f66579d0ee0d92fad1ea7586a5100c44c1',
}
PRIOR = [
    Path('/workspace/scratch/472fcb6ef11b/rup_batch/data/saved_batch.json'),
    Path('/workspace/scratch/4afafa01ec65/rup19592_19719/data/saved_batch.json'),
    Path('/workspace/scratch/2cf5071bbd4d/rup19720_19847/data/saved_samples.json'),
]
FIRST, LAST = 19848, 19911


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def normalized(row):
    variables = {}
    clauses = []
    for clause in [row['learned_clause']] + row['hint_clauses']:
        out = []
        for literal in clause:
            variable = abs(literal)
            if variable not in variables:
                variables[variable] = len(variables)
            out.append((variables[variable], literal > 0))
        clauses.append(tuple(out))
    return tuple(clauses), list(variables)


def prior_hints(row):
    if 'hint_clauses' in row:
        return row['hint_clauses']
    by_id = {item['id']: item['clause'] for item in row['unique_hint_clauses']}
    return [by_id[identifier] for identifier in row['saved_hints']]


def main():
    raw = {name: (INPUT / name).read_bytes() for name in PINS}
    for name, expected in PINS.items():
        assert digest(raw[name]) == expected, name
    core, locations, pending, start_line = [], [], [], None
    header = None
    for line_number, line in enumerate(raw['rebased_core.cnf'].decode().splitlines(), 1):
        if not line.strip() or line.startswith('c'):
            continue
        if line.startswith('p'):
            assert header is None
            _, kind, variables, count = line.split()
            assert kind == 'cnf'
            header = (int(variables), int(count))
            continue
        for literal in map(int, line.split()):
            if start_line is None:
                start_line = line_number
            if literal == 0:
                core.append(pending)
                locations.append([start_line, line_number])
                pending, start_line = [], None
            else:
                assert header and abs(literal) <= header[0]
                pending.append(literal)
    assert not pending and header == (12063, len(core)) and len(core) == 19462

    live = {i + 1: clause for i, clause in enumerate(core)}
    rows, deletions, seen_additions = {}, [], set()
    deletion_ids = 0
    for line_number, line in enumerate(raw['rebased_core.lrat'].decode().splitlines(), 1):
        tokens = line.split()
        if not tokens or tokens[0] == 'c':
            continue
        identifier = int(tokens[0])
        if identifier > LAST:
            break
        assert tokens[-1] == '0'
        if tokens[1] == 'd':
            removed = list(map(int, tokens[2:-1]))
            assert len(removed) == len(set(removed))
            for old_id in removed:
                assert old_id in live, (line_number, 'deleting nonlive clause', old_id)
                del live[old_id]
            deletions.append({'trace_line': line_number, 'action_id': identifier, 'deleted_ids': removed})
            deletion_ids += len(removed)
            continue
        numbers = list(map(int, tokens[1:]))
        separator = numbers.index(0)
        learned, hints = numbers[:separator], numbers[separator + 1:-1]
        assert all(hint > 0 for hint in hints), (identifier, 'nonpositive hint')
        assert all(hint in live for hint in hints), (identifier, 'nonlive hint')
        assert identifier not in live and identifier not in seen_additions
        rows[identifier] = {
            'saved_id': identifier,
            'trace_line': line_number,
            'trace_action_index_zero_based': line_number - 1,
            'sequence_learned_index_zero_based': len(seen_additions),
            'raw_trace_line': line,
            'learned_clause': learned,
            'saved_hints': hints,
            'hint_clauses': [live[hint] for hint in hints],
            'hint_origins': ['initial_core' if hint <= len(core) else 'prior_learned' for hint in hints],
            'prior_deletion_actions': len(deletions),
            'prior_deleted_ids': deletion_ids,
            'live_clauses_before': len(live),
        }
        live[identifier] = learned
        seen_additions.add(identifier)
    assert sorted(rows) == list(range(19463, LAST + 1))
    assert all(row['saved_id'] == row['sequence_learned_index_zero_based'] + 19463 for row in rows.values())

    comparison_reports = []
    for path in PRIOR:
        body = path.read_bytes()
        previous = json.loads(body)
        samples = previous['samples']
        for row in samples:
            actual = rows[row['saved_id']]
            assert row['learned_clause'] == actual['learned_clause']
            assert row['saved_hints'] == actual['saved_hints']
            assert prior_hints(row) == actual['hint_clauses']
            if 'raw_trace_line' in row:
                assert row['raw_trace_line'] == actual['raw_trace_line']
            if 'trace_line' in row:
                assert row['trace_line'] == actual['trace_line']
            if 'trace_line_one_based' in row:
                assert row['trace_line_one_based'] == actual['trace_line']
        comparison_reports.append({'path': str(path), 'sha256': digest(body), 'count': len(samples),
                                   'range': [min(r['saved_id'] for r in samples), max(r['saved_id'] for r in samples)],
                                   'exact_live_hint_correspondence': True})

    target_groups, prior_groups = defaultdict(list), defaultdict(list)
    shapes, variables_by_id = {}, {}
    for identifier, row in rows.items():
        shape, variables = normalized(row)
        shapes[identifier], variables_by_id[identifier] = shape, variables
        (target_groups if identifier >= FIRST else prior_groups)[shape].append(identifier)

    parent_reported_accepted = {19528, 19553, *range(19592, 19608), *range(19720, 19723)}
    groups, mappings = [], []
    for shape, members in target_groups.items():
        prior_matches = prior_groups.get(shape, [])
        checked_candidates = [identifier for identifier in prior_matches if identifier in parent_reported_accepted]
        representative = (checked_candidates or prior_matches or members)[0]
        group = {
            'first_target': members[0], 'members': members,
            'hint_count': len(rows[members[0]]['saved_hints']),
            'learned_clause_length': len(rows[members[0]]['learned_clause']),
            'shape_sha256': digest(encode(shape)),
            'prior_exact_shape_ids': prior_matches,
            'parent_reported_accepted_matches': checked_candidates,
            'selected_representative': representative,
            'representative_acceptance': 'parent_reported_not_reaudited' if checked_candidates else
                ('requires_receipt_check' if prior_matches else 'new_local_class'),
            'variable_count': len(variables_by_id[members[0]]),
        }
        groups.append(group)
        for identifier in members:
            mapping = dict(zip(variables_by_id[representative], variables_by_id[identifier]))
            assert len(set(mapping.values())) == len(mapping)
            def rename(clause):
                return [(1 if literal > 0 else -1) * mapping[abs(literal)] for literal in clause]
            source, target = rows[representative], rows[identifier]
            assert rename(source['learned_clause']) == target['learned_clause']
            assert [rename(clause) for clause in source['hint_clauses']] == target['hint_clauses']
            source_local = [[-literal] for literal in source['learned_clause']] + source['hint_clauses']
            target_local = [[-literal] for literal in target['learned_clause']] + target['hint_clauses']
            assert [rename(clause) for clause in source_local] == target_local
            mappings.append({'saved_id': identifier, 'representative': representative,
                             'renaming_one_based': sorted(mapping.items()),
                             'renaming_zero_based': sorted((a - 1, b - 1) for a, b in mapping.items()),
                             'ordered_learned_and_hint_lists_match': True,
                             'ordered_negated_units_then_hints_match': True})

    targets = [rows[i] for i in range(FIRST, LAST + 1)]
    hint_ids = [hint for row in targets for hint in row['saved_hints']]
    target_deletions = [item for item in deletions if FIRST <= item['action_id'] <= LAST]
    summary = {
        'selected_additions': len(targets), 'shape_classes': len(groups),
        'classes_with_prior_shape': sum(bool(g['prior_exact_shape_ids']) for g in groups),
        'classes_without_prior_shape': sum(not g['prior_exact_shape_ids'] for g in groups),
        'actions_with_prior_shape': sum(len(g['members']) for g in groups if g['prior_exact_shape_ids']),
        'hint_occurrences': len(hint_ids), 'unique_hint_ids': len(set(hint_ids)),
        'learned_hint_occurrences': sum(hint > len(core) for hint in hint_ids),
        'learned_hint_ids': sorted({hint for hint in hint_ids if hint > len(core)}),
        'learned_literal_count': sum(len(row['learned_clause']) for row in targets),
        'hint_count_histogram': dict(sorted(Counter(len(row['saved_hints']) for row in targets).items())),
        'target_addition_trace_lines': [targets[0]['trace_line'], targets[-1]['trace_line']],
        'prefix_additions_through_last': len(rows),
        'prefix_deletion_actions_through_last': len(deletions),
        'prefix_deleted_ids_through_last': deletion_ids,
        'target_deletion_actions': len(target_deletions),
        'target_deleted_ids': sum(len(item['deleted_ids']) for item in target_deletions),
        'live_count_after_last_deletion': len(live),
        'prior_json_samples_compared': sum(r['count'] for r in comparison_reports),
    }
    report = {
        'schema': 'p196-independent-live-input-shape-audit-v1',
        'status': 'LITERAL_AND_SHAPE_AUDIT_PASS_NOT_A_LEAN_OR_RUP_RESULT',
        'script_sha256': digest(Path(__file__).read_bytes()),
        'input_sha256': PINS,
        'input_paths': {name: str(INPUT / name) for name in PINS},
        'initial_core_variables': header[0], 'initial_core_clauses': len(core),
        'selection': [FIRST, LAST], 'summary': summary,
        'prior_comparisons': comparison_reports, 'groups': groups,
        'renamings': sorted(mappings, key=lambda item: item['saved_id']),
        'target_rows': targets, 'prefix_deletions': deletions,
        'unique_target_initial_hints': [
            {'id': identifier, 'core_clause_index_zero_based': identifier - 1,
             'core_lines': locations[identifier - 1], 'clause': core[identifier - 1]}
            for identifier in sorted(set(hint_ids)) if identifier <= len(core)],
        'scope': 'No solver, unit-propagation evaluation, Lean compilation, proof replay, global-core entailment, or UNSAT assertion. Clause IDs retain provenance; signed variable renaming preserves literal order and hint occurrence order exactly. Acceptance of old representatives requires actual source/receipt binding.',
    }
    output = ROOT / 'independent_input_shape_audit.json'
    output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'report': str(output), 'sha256': digest(output.read_bytes()), 'summary': summary}, indent=2))


if __name__ == '__main__':
    main()
