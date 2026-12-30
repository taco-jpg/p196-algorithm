from pathlib import Path
import copy, json, re, sys

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/phase13_low_fourth'
P = D / 'packet'
P.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(R / 'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin, parse

checks = []
def ck(name, value):
    checks.append({'name': name, 'pass': bool(value)})
    assert value, name
def text(path, value):
    p = P / path
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(value)
    return pin(value)
def save(path, value):
    return text(path, json.dumps(value, ensure_ascii=False, indent=2) + '\n')

pre = 'P196.W20ScalarT240.'
module = pre + 'Terminal13LowFourthAlgebra'
source_path = D / 'source/P196/W20ScalarT240/Terminal13LowFourthAlgebra.lean'
source = source_path.read_text()
ck('frozen new source', pin(source)['git_blob'] == '15b6713af1e9ee60bf01578e9d8cb6ab853a529a')
prior_api = json.loads((R / 'semantic_pending/phase15_low_fourth/packet/COMPLETE_API.json').read_text())
boundary = copy.deepcopy(next(s for s in prior_api['whole_sources'] if s['module'] == pre + 'Terminal76BoundaryAlgebra'))
boundary['path'] = 'reference/' + boundary['module'].replace('.', '/') + '.lean.txt'
ck('accepted Boundary supplier exact', boundary['pin']['git_blob'] == '3ad6a9a970c2d1efa4d80bacff92ecf5b22bf661')
whole = [{'module': module, 'path': 'source/' + module.replace('.', '/') + '.lean.txt',
          'pin': pin(source), 'source_text': source}, boundary]
for s in whole:
    ck(s['module'] + ' complete source identity', pin(s['source_text']) == s['pin'])
    text(s['path'], s['source_text'])
own = parse(source, module, whole[0]['path'])[1]
called = parse(boundary['source_text'], boundary['module'], boundary['path'], ['step'])[1]
by_module = {s['module']: s for s in whole}
for r in own + called:
    s = by_module[r['module']]['source_text']
    sp = r['span']
    key = r['module'] + ':' + r['name']
    ck(key + ' character span', s[sp['char_start']:sp['char_end']] == r['full'])
    ck(key + ' byte span', s.encode()[sp['byte_start']:sp['byte_end']].decode() == r['full'])
    ck(key + ' inverse split', r['type'] + r['separator'] + r['body'] == r['full'])
    for part in ['full', 'type', 'body']:
        ck(key + ' ' + part, pin(r[part]) == r[part + '_pin'])

def rec(name):
    return next(r for r in own if r['name'] == name)
ck('only requested accepted import', re.findall(r'^import (\S+)$', source, re.M) == [boundary['module']])
ck('exact phase13 source', '(step 13 [8,6,1+5*k.val,v.val] c.val).take 4' in rec('row14')['body'])
ck('same row14 consumed by phase14', '(step 14 (row14 k v c) d.val).take 4' in rec('row15')['body'])
ck('cut3 premise exact', '(cut : (v.val+c.val)/10=1-k.val)' in rec('certificate')['type'])
for n in [10, 11, 15, 16]:
    ck('actual row15 fourth choice ' + str(n), '(row15 k v c d).getD 3 0=' + str(n) in rec('certificate')['type'])
ck('no other certificate premise', re.findall(r'^    \(([A-Za-z][A-Za-z0-9_]*) :', rec('certificate')['type'], re.M) == ['cut', 'fifteen'])
ck('152 bounded input statement', '∀ k : Fin 2, ∀ v : Fin 19, ∀ c d : Fin 2, Gate k v c d' in rec('closed_certificate')['type'])
ck('two computable predicate instances', sum(r['kind'] == 'instance' for r in own) == 2)
ck('kernel certificate without external evaluation', rec('closed_certificate')['body'].strip() == 'by\n  decide +kernel')
ck('eight exact alternatives', rec('Profile')['body'].count(' ∨') == 7)
ck('distinct inlet d remains free', not re.search(r'\bd\s*=|\bc\s*=\s*d\b|\bd\s*=\s*c\b', rec('Profile')['body']))
cases = [
    [0, 13, 1, 'any', [17, 12, 3, 7], [8, 11, 6, 10], 0],
    [0, 14, 0, 'any', [17, 12, 3, 8], [8, 11, 6, 11], 0],
    [0, 18, 0, 'any', [17, 12, 3, 16], [8, 11, 6, 10], 1],
    [0, 18, 1, 'any', [17, 12, 3, 17], [8, 11, 6, 11], 1],
    [1, 3, 1, 'any', [17, 12, 12, 7], [8, 11, 6, 10], 0],
    [1, 4, 0, 'any', [17, 12, 12, 8], [8, 11, 6, 11], 0],
    [1, 8, 0, 'any', [17, 12, 12, 16], [8, 11, 6, 10], 1],
    [1, 8, 1, 'any', [17, 12, 12, 17], [8, 11, 6, 11], 1]
]
for k, v, c, d, q14, q15, carry in cases:
    arm = f'(k={k} ∧ v={v} ∧ c={c} ∧ q14=' + str(q14).replace(' ', '') + ' ∧ q15=' + str(q15).replace(' ', '') + f' ∧\n    (q14.getD 3 0+d)/10={carry})'
    ck('full literal profile ' + str((k, v, c)), arm in rec('Profile')['body'])
ck('no holes or nonkernel evaluator', not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s|^#(?:eval|reduce)', source, re.M))
ck('no new cap or chosen actual suffix premise', 'capsB' not in source and 'Selection' not in source)
prints = [{'module': module, 'command': m.group(), 'qualified_name': 'W20ScalarT240.Terminal13LowFourth.' + m.group(1)}
          for m in re.finditer(r'^#print axioms (\S+)$', source, re.M)]
ck('two exact public audits', [p['qualified_name'].split('.')[-1] for p in prints] == ['certificate', 'profile_fifteen_fourth'])

old = json.loads((R / 'semantic_pending/phase15_low_fourth/packet/NATIVE_PROJECTION.json').read_text())
imports = copy.deepcopy(old['complete_import_map'])
imports[module] = [boundary['module']]
rows = {r['module']: copy.deepcopy(r) for r in old['accepted_rows']}
order = []
def visit(m):
    if m == 'Std' or m in order:
        return
    for n in imports[m]:
        visit(n)
    order.append(m)
visit(module)
objects = Path(old['objects_root'])
accepted = []
for m in order:
    if m == module:
        continue
    r = rows[m]
    p = objects / (m.replace('.', '/') + '.olean')
    obj = pin(p.read_bytes())
    ck(m + ' accepted raw identity', obj['bytes'] == r['object']['bytes'] and obj['sha256'] == r['object']['sha256'])
    r['object'] = obj
    r['path'] = str(p)
    r['restoration_only'] = True
    accepted.append(r)
scope = {'subjects': 1, 'pending_imports': 0, 'accepted_originals': len(accepted), 'modules': len(order), 'audits': len(prints)}
ck('minimal exact pure cone', scope == {'subjects': 1, 'pending_imports': 0, 'accepted_originals': 6, 'modules': 7, 'audits': 2})
subject = {'module': module, 'source': pin(source), 'path': str(source_path), 'status': 'NOT_INVOKED'}
native = save('NATIVE_PROJECTION.json', {
    'schema': 'P196_PHASE13_LOW_FOURTH_PURE_NATIVE_V1', 'status': 'SOURCE_ONLY_NOT_INVOKED',
    'scope': scope, 'subjects': [subject], 'accepted_rows': accepted, 'dependency_order': order,
    'complete_import_map': {m: imports[m] for m in order}, 'prints': prints, 'limits': old['limits'],
    'objects_root': str(objects), 'native_owner': 'Root', 'author_native_calls': 0, 'query_calls': 0
})
counts = {'own': len(own), 'called': len(called), 'whole_sources': len(whole), 'prints': len(prints)}
api = save('COMPLETE_API.json', {'schema': 'P196_PHASE13_LOW_FOURTH_COMPLETE_API_V1',
    'own': own, 'called': called, 'whole_sources': whole, 'prints': prints, 'counts': counts})
review = save('REVIEW.json', {
    'status': 'PURE_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING', 'subject': subject, 'counts': counts,
    'checks': {'passed': len(checks), 'failed': 0},
    'profile_columns': ['k', 'v=Q13fourth', 'c=H13cut4', 'd=H14cut4', 'Q14take4', 'Q15take4', 'H14cut3'],
    'cases': cases,
    'hand_review': [
        'The only carry premise is(v+c)/10=1-k. The two source steps consume that same prefix and the distinct binary inlet d; no suffix is identified with another suffix.',
        'Under that gate, phase13 gives Q14=[17,12,3+9*k,D], where D=v%10+(v+c)%10. The phase14 last coefficient uses the low carry k and the reverse quotient(D+d)/10.',
        'For k0, E=D%10+(3+(D+d)/10)%10. For k1, E=(D+1)%10+(12+(D+d)/10)%10. In either case the allowed E10/11/15/16 condition leaves D7/8/16/17, and E is10/11.',
        'D7/8 has reverse quotient zero for either binary d; D16/17 has quotient one. Inverting D with the original cut3 gate gives exactly the eight listed(k,v,c) choices.',
        'Every arm retains full Q14/Q15 literal prefixes. The inlet d is unconstrained beyond its original Fin2 type. The added quotient correlation can be attached directly to actual H14cut3.',
        'The bounded universal proposition contains152 inputs and is delegated to the Lean kernel certificate in the first new source invocation. No external predicate or saved transition query was evaluated by the author.'
    ],
    'native_owner': 'Root', 'actual_wrapper_owner': 'Root',
    'native_calls': 0, 'query_calls': 0, 'finite_predicate_evaluations': 0, 'accepted_source_replays': 0
})
comparison = save('COMPARISON.json', {'checks': checks, 'passed': len(checks), 'failed': 0})
text('CHECKER.py', Path(__file__).read_text())
text('BINDING_HELPERS.py', (R / 'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files = {str(p.relative_to(P)): pin(p.read_bytes()) for p in sorted(P.rglob('*'))
         if p.is_file() and str(p.relative_to(P)) not in ['INDEX.json', 'HANDOFF.json']}
index = save('INDEX.json', {'schema': 'P196_PHASE13_LOW_FOURTH_PURE_INDEX_V1', 'files': files})
handoff = save('HANDOFF.json', {'status': 'PURE_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',
    'subject': subject, 'api': api, 'review': review, 'comparison': comparison, 'native_projection': native,
    'index': index, 'scope': scope, 'counts': dict(counts, files=len(files)),
    'checks': {'passed': len(checks), 'failed': 0}, 'native_owner': 'Root', 'author_native_calls': 0, 'query_calls': 0})
print(json.dumps({'handoff': handoff, 'index': index, 'api': api, 'native': native, 'scope': scope, 'checks': len(checks)}))
