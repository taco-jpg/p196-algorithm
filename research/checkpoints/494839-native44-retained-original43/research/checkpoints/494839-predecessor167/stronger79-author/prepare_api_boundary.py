"""Static exact inputs, whole-source interfaces, and retained-witness joins.
No subject JavaScript evaluation, recurrence, normalization, or search occurs.
"""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent


def pin(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def load(path):
    return json.loads(Path(path).read_bytes())


def save(name, value):
    raw = (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()
    (HERE / name).open('xb').write(raw)
    return pin(raw)


checks = []
def check(name, condition, evidence=None):
    checks.append({'name': name, 'pass': bool(condition), 'evidence': evidence})
    if not condition:
        raise AssertionError(name)


def blocks(text):
    result = {}
    for m in re.finditer(r'\bfunction\s+([A-Za-z][A-Za-z0-9_]*)\s*\(', text):
        name = m.group(1)
        if name in ('resumeThirdColumnTo65', 'reopenThirdColumnThrough79'):
            continue
        start = text.find('{', m.end())
        depth = 0
        i = start
        quote = None
        line = block = escape = False
        while i < len(text):
            ch = text[i]
            following = text[i + 1] if i + 1 < len(text) else ''
            if line:
                if ch == '\n':
                    line = False
            elif block:
                if ch == '*' and following == '/':
                    block = False
                    i += 1
            elif quote:
                if escape:
                    escape = False
                elif ch == '\\':
                    escape = True
                elif ch == quote:
                    quote = None
            elif ch == '/' and following == '/':
                line = True
                i += 1
            elif ch == '/' and following == '*':
                block = True
                i += 1
            elif ch in ('"', "'", '`'):
                quote = ch
            elif ch == '{':
                depth += 1
            elif ch == '}':
                depth -= 1
                if depth == 0:
                    result[name] = {'start_byte': len(text[:m.start()].encode()),
                                    'end_byte': len(text[:i + 1].encode()), 'full': text[m.start():i + 1]}
                    break
            i += 1
        check('whole lexical function ' + name, name in result)
    return result


source = (HERE / 'reopen_third_column_through79.js').read_text()
old = (BASE / 'root_third65_resume_preparation/resume_third_column_to65.js').read_text()
inverse = load(HERE / 'SOURCE_INVERSE.json')
check('exact original source', pin(old)['git_blob'] == '3a34caced3dc57d58d012dcd1e601ebc04551f92')
check('exact generated source', pin(source) == inverse['current'])
work = old
for i, edit in enumerate(inverse['operations']):
    check('unique whole forward region ' + str(i), work.count(edit['before']) == 1)
    work = work.replace(edit['before'], edit['after'])
check('whole forward exact', work == source)
for i, edit in reversed(list(enumerate(inverse['operations']))):
    check('unique whole reverse region ' + str(i), work.count(edit['after']) == 1)
    work = work.replace(edit['after'], edit['before'])
check('whole inverse exact', work == old)
check('exact sixteen source regions', inverse['operation_count'] == len(inverse['operations']) == 16)
new_functions, old_functions = blocks(source), blocks(old)
check('eighteen complete current functions', len(new_functions) == 18)
check('seventeen complete previous functions', len(old_functions) == 17)
changed = {'future', 'forced', 'witness', 'check'}
unchanged = []
function_records = []
for name, record in new_functions.items():
    previous_name = 'verifySavedPositive' if name == 'verifySaved79Positive' else name
    previous = old_functions.get(previous_name)
    equal = previous is not None and previous['full'] == record['full']
    if equal:
        unchanged.append(name)
    if name in old_functions:
        check('exact changed function boundary ' + name, (not equal) == (name in changed))
    function_records.append({'name': name, **record, 'full_pin': pin(record['full']),
                             'previous': previous, 'previous_pin': pin(previous['full']) if previous else None,
                             'byte_exact': equal})
check('twelve old complete functions exact', len(unchanged) == 12, unchanged)
inline = []
for name in ['assert', 'key', 'MASK', 'integer', 'isMask', 'norm']:
    pattern = r'(?m)^ const ' + name + r'=.*$'
    a, b = re.search(pattern, source), re.search(pattern, old)
    check('complete inline helper unchanged ' + name, a is not None and b is not None and a[0] == b[0])
    inline.append({'name': name, 'full': a[0], 'pin': pin(a[0])})
check('future never returns inherited free65 positive', 'return !!(inherited.l&bit)' not in new_functions['future']['full'] and 'return !!(continued.l&bit)' not in new_functions['future']['full'])
check('forced never returns inherited free65 positive', 'return retained>0' not in new_functions['forced']['full'])
check('exact stronger terminal decision', 'live=terminal65Info(i,x,y,z).feasible' in new_functions['future']['full'])
check('unchanged linked coordinate update', new_functions['update']['full'] == old_functions['update']['full'])
check('same old pending candidate prefix only', 'k===cursorKey?resumeCursor.candidate_position:0' in new_functions['check']['full'])
check('old unknown records preserved', 'if(d&&d.feasible===false)' in source and 'return true;' in source[source.index(' const records=[],dropped=[];'):])
check('new witness uses fresh stronger choices', 'resumedForced' not in new_functions['witness']['full'] and 'resumedFuture' not in new_functions['witness']['full'] and 'late.get' not in new_functions['witness']['full'])
check('unchanged false commit after both alternatives', new_functions['forced']['full'].rfind('m.set(k,0);return false;') > new_functions['forced']['full'].find('for(const eta'))

prior_boundary = load(BASE / 'root_third65_resume2_preparation/BOUNDARY.json')
inputs = prior_boundary['inputs'][:]
inputs += [
    {'argument': 'terminal79', 'path': str(BASE / 'semantic_terminal79_execution/RESULT_DATA.json'),
     'pin': {'git_blob': '87fdda6fbeb1a099f25bee6136ca2c890f34ff43', 'bytes': 7344206,
             'sha256': '7f31bd720f86573144895b7e17979d79910b9e44a3e483fa8b08eaa2ce468d62'}, 'json_field': None},
    {'argument': 'terminalJoin', 'path': str(BASE / 'root_terminal79_result_custody/SAVED65_TERMINAL_JOIN.json'),
     'pin': {'git_blob': 'a01fc177587bdab7c51c574cec4309392dd3b67a', 'bytes': 45974,
             'sha256': '20c9bee4c9ef71dc0fe72f412f45d18568feec7150363f1b01af77185394541c'}, 'json_field': None},
]
values = {}
for item in inputs:
    raw = Path(item['path']).read_bytes()
    check('whole input identity ' + item['argument'], pin(raw) == item['pin'])
    value = json.loads(raw)
    values[item['argument']] = value[item['json_field']] if item['json_field'] else value
check('exact fourteen files', len(inputs) == 14)
snapshots = [values['resume0'], values['resume1']]
current = {str(d['preimage']) + '/' + str(d['future']): d for d in snapshots[1]['future_decisions']}
roots79 = {tuple(d['prefix']): (i, d['feasible']) for i, d in enumerate(values['terminal79']['roots'])}
choices = {str(d['preimage']) + '/' + str(d['future']): d for d in values['terminalJoin']['choices']}
preimages = {d['preimage']: d for d in values['thirdBase']['incoming_preimages']}
contexts = {d['id']: d for d in values['thirdBase']['incoming_contexts']}
stages = {d['phase']: d for d in values['flat'] if 22 <= d['phase'] <= 65}
positives = []
needed_future = set()
needed_forced = set()
for key, choice in choices.items():
    d = current[key]
    check('saved positive projection ' + key, d['feasible'] is True and choice['parameter'] == d['parameter'])
    check('same terminal79 label ' + key, roots79[tuple(choice['terminal65'])][1] is choice['chosen_path_extends79'])
    if not choice['chosen_path_extends79']:
        continue
    w = d['witness']
    a = preimages[d['preimage']]
    q = contexts[a['context']]['triples'][w['incoming_context_index']]
    check('retained incoming same context ' + key, w['incoming_context'] == a['context'] and w['incoming_context_index'] in a['candidate_indices'])
    for field, value in q.items():
        check('retained incoming full field ' + key + ':' + field, w[field] == value)
    path = w['path22_to65']
    check('retained whole44-row witness ' + key, len(path) == 44)
    check('retained source state ' + key, path[0]['state'] == [a['old_index'], w['x22'], w['y22'], w['z22']])
    code = d['carries'][0] + 2 * d['carries'][1] + 4 * d['carries'][2]
    for t, point in zip(range(22, 66), path):
        check('retained phase ' + key + ':' + str(t), point['phase'] == t)
        i, x, y, z = point['state']
        if t < 25:
            needed_forced.add((t, (((i * 19 + x) * 19 + y) * 19 + z) * 8 + code))
            code >>= 1
        elif t < 65:
            needed_future.add((t, i, x, y))
    end = path[-1]['state']
    prefix = stages[65]['states'][end[0]] + end[1:]
    check('exact retained terminal join ' + key, prefix == choice['terminal65'] and roots79[tuple(prefix)][1] is True)
    positives.append({'key': key, 'parameter': d['parameter'], 'terminal65': prefix,
                      'terminal79_root_index': roots79[tuple(prefix)][0], 'path': path, 'carries': d['carries']})
check('twelve retained positives', len(positives) == 12)
check('two hundred eighty inherited negatives', sum(not d['feasible'] for d in current.values()) == 280)
check('two hundred fifty seven undecided', 549 - 280 - len(positives) == 257)
check('old pending cursor unchanged', snapshots[1]['stopped']['active_decision'] == prior_boundary['scope']['resume_cursor'])

# Look up only the stored choice records needed by the12 retained witnesses.
# No transition, raw digit, or successor equation is evaluated here.
found_future = {}
found_forced = {}
for snapshot in snapshots:
    for level in snapshot['memo_extension']:
        t = level['phase']
        for i, x, y, v, live, chosen in level['entries']:
            key = (t, i, x, y)
            if key in needed_future:
                prior = found_future.get(key, (0, 0, 0))
                found_future[key] = (prior[0] | v, prior[1] | live, prior[2] | chosen)
    for level in snapshot['forced_extension']:
        for key, value in level['entries']:
            lookup = (level['phase'], key)
            if lookup in needed_forced:
                check('unique retained forced lookup', lookup not in found_forced)
                found_forced[lookup] = value
late = {}
for level in values['lateBase']['levels']:
    for i, x, y, z, live, eta, _ in level['entries']:
        if (level['phase'], i, x, y) in needed_future:
            late[(level['phase'], i, x, y, z)] = (live, eta)
for p in positives:
    code = p['carries'][0] + 2 * p['carries'][1] + 4 * p['carries'][2]
    for point in p['path'][:-1]:
        t = point['phase']
        i, x, y, z = point['state']
        if t < 25:
            k = (((i * 19 + x) * 19 + y) * 19 + z) * 8 + code
            check('exact retained forced choice ' + p['key'] + ':' + str(t), found_forced[t, k] == point['eta'] + 1)
            code >>= 1
        else:
            old = late.get((t, i, x, y, z))
            if old is not None:
                live, eta = old
                check('exact retained late choice ' + p['key'] + ':' + str(t), live == 1 and eta == point['eta'])
            else:
                v, live, chosen = found_future[t, i, x, y]
                bit = 1 << z
                check('exact retained free65 choice ' + p['key'] + ':' + str(t), bool(v & bit) and bool(live & bit) and point['eta'] == int(bool(chosen & bit)))

prior_api = load(BASE / 'frontier_third65_resume_source_review/COMPLETE_API.json')
terminal_api = load(BASE / 'semantic_terminal79_preparation/COMPLETE_API.json')
terminal_records = [d for d in terminal_api['own'] if d['name'] in ('caps_negative_tree_excluded', 'caps_phase65_four_prefix_survives') or d['name'].endswith('.caps_negative_tree_excluded') or d['name'].endswith('.caps_phase65_four_prefix_survives')]
check('both complete conditional terminal suppliers', len(terminal_records) == 2)
api = {
    'schema': 'P196.third79-reopening-complete-source-api.v1', 'status': 'SOURCE_ONLY_NOT_INVOKED',
    'source': pin(source), 'full_outer_function': source, 'complete_inner_functions': function_records,
    'complete_inline_helpers': inline, 'previous_complete_api': pin((BASE / 'frontier_third65_resume_source_review/COMPLETE_API.json').read_bytes()),
    'physical_primitives': prior_api['physical_primitives'],
    'current_actual_companion': prior_api['current_actual_companion'],
    'conditional_terminal_suppliers': terminal_records,
    'terminal_full_dependency_api': pin((BASE / 'semantic_terminal79_preparation/COMPLETE_API.json').read_bytes()),
    'ordered_arguments': ['flat', 'leftRows', 'firstBase', 'firstDelta', 'twoBase', 'twoDelta', 'thirdBase', 'thirdDelta', 'lateBase', 'projection', '[resume0,resume1]', 'terminal79', 'terminalJoin', 'limits'],
    'qualification': 'The terminal membership theorem retains explicit finite coverage,14 tree-step claims and empty79 as certificate premises. No pending finite/native theorem is treated as already compiled.',
    'source_function_invocations': 0, 'primitive_evaluations': 0, 'Lean_invocations': 0,
}
api_pin = save('COMPLETE_API.json', api)
boundary = {
    'schema': 'P196.sparse-third79-reopening-boundary.v1', 'status': 'NOT_INVOKED_INDEPENDENT_SOURCE_AND_CONTROL_REVIEW_PENDING',
    'program': pin(source), 'function': 'reopenThirdColumnThrough79', 'inputs': inputs,
    'call_mapping': 'Original ten arguments, then [resume0,resume1] in chronological order, then terminal79, terminalJoin, unchanged algorithm_limits.',
    'source_phase_interval': [22, 64], 'computed_state_interval': [22, 65], 'terminal_table_interval': [65, 79],
    'full_depth_interval': [15, 4], 'explicit_width_requirement': 15,
    'algorithm_limits': prior_boundary['algorithm_limits'], 'driver_requirements': prior_boundary['driver_requirements'],
    'future_output_root': str(BASE / 'root_third79_reopening_execution'),
    'initial_scope': {'original_roots': 136, 'prior_roots': 84, 'prior_records': 356, 'original_decisions': 549,
                      'inherited_negative_decisions': 280, 'retained_verified_positive_decisions': 12,
                      'invalidated_chosen_positives_unresolved': 149, 'previous_unknown_decisions': 108,
                      'remaining_decisions': 257, 'terminal_universe': 6859, 'terminal_positive_prefixes': 45,
                      'same_incoming_contexts': 4, 'same_preimages': 146, 'same_context_triples': 25382, 'same_candidate_indices': 533546},
    'memo_reuse': {'one': 124289, 'two': 38020, 'old_third': 75390, 'old_third_negative': 67893,
                  'late': 8227, 'free65_future': 1458777, 'free65_forced': 827443,
                  'policy': 'Only completed negative labels prune. All old positive state labels only order both new alternatives. Twelve complete decision witnesses ending in the45 set are retained separately.'},
    'same_incoming_rule': prior_boundary['same_incoming_rule'],
    'old_pending_cursor': prior_boundary['scope']['resume_cursor'],
    'cursor_rule': 'The exact completed1309 candidate prefix of148/0 was already false under free65 and may be skipped. All other unresolved decisions use their full original candidate list; cached negative lookups do not rerun the old recurrence.',
    'guard_rule': 'Original22..53 actual guards and unchanged complete53..65 physical/head graph. No55/56/57 profiles. The65 endpoint uses exact membership in the audited45-prefix table.',
    'negative_commit_rule': prior_boundary['negative_commit_rule'],
    'positive_rule': 'Complete actual-indexed22..65 witness followed by a recorded audited65..79 partial-prefix witness. This is a necessary prefix path, not a full cap.',
    'future_resume_rule': 'Exported memo_extension/forced_extension are fresh STRONGER79 classifications and use a distinct schema. Preserve all old free65 inputs plus every subsequent stronger snapshot; do not feed this result to the free65 resume source.',
    'no_unproved_graph_absence': 'All saved-edge exclusions remain conditional on the closed complete graph/source correspondence and eventual full partialEdgeB finite certificates. No new edge-table pruning is introduced.',
    'full_api': api_pin, 'source_inverse': pin((HERE / 'SOURCE_INVERSE.json').read_bytes()),
    'prior_reviews': {'same65_source': '0de40df3116901aa017c667fd0e6263d080c616e',
                      'first_partial_data': '27c0936a5979e77c4717038219c0968b0a6b3d50',
                      'second_partial_data': '0ff2434603d6462452aa99da76d68798349cfef6',
                      'terminal79_source': '121c97871c44ca3ac00ac80eed070be0862bb34d',
                      'terminal79_data': '0c345584e7e24d25673ca7ea0c68c071ef3ac0c2'},
    'prior_host_qualifications': prior_boundary['ordered_history_host_qualifications'],
    'terminal79_custody': {'original_index': '864c17125ccfa5f263e655349c54d7e1935900fc',
                          'lossless_transport': '331136dcf9360d658efbd87824a2d218079dbb14',
                          'raw_git_object_materialized': False, 'direct_whole_raw_fetch_claimed': False},
    'free65_resume2': {'status': 'PREPARED_BUT_NOT_INVOKED_SUPERSEDED_BY_STRONGER_ENDPOINT',
                       'handoff': '69927aab81529394ce62140742d261baa8ba60c4'},
    'source_function_invocations': 0, 'query_replays': 0, 'incoming_enumerations': 0, 'native_invocations': 0,
}
boundary_pin = save('BOUNDARY.json', boundary)
comparison = {'schema': 'P196.third79-author-static-comparison.v1', 'status': 'PASS_SOURCE_ONLY',
              'source': pin(source), 'boundary': boundary_pin, 'api': api_pin, 'checks': checks, 'check_count': len(checks),
              'complete_functions': function_records, 'byte_exact_old_functions': unchanged,
              'retained_positive_witnesses': positives, 'source_inverse': inverse,
              'query_function_calls': 0, 'normalization_calls': 0, 'transition_evaluations': 0,
              'incoming_assignments_recomputed': 0, 'new_feasibility_states': 0, 'native_invocations': 0}
comparison_pin = save('AUTHOR_COMPARISON.json', comparison)
print(json.dumps({'checks': len(checks), 'source': pin(source), 'boundary': boundary_pin, 'api': api_pin,
                  'comparison': comparison_pin, 'functions': len(new_functions), 'exact_old_functions': len(unchanged), 'query_invocations': 0}))
