from pathlib import Path
import copy
import json
import re
import sys

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/phase21_thirteen_low_reduced/context_repair'
P = D / 'packet'
OLD = R / 'semantic_pending/phase21_thirteen_low_reduced/packet'
P.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(R / 'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin, parse
checks = []
def ck(name, value):
    checks.append({'name': name, 'pass': bool(value)})
    assert value, name
def save(name, value):
    text = value if isinstance(value, str) else json.dumps(value, ensure_ascii=False, indent=2) + '\n'
    path = P / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return pin(text)

api_old_text = (OLD / 'COMPLETE_API.json').read_text()
api_old = json.loads(api_old_text)
inverse_text = (D / 'INVERSE.json').read_text()
inverse = json.loads(inverse_text)
old, current = inverse['old_source_text'], inverse['new_source_text']
path = D / 'source/P196/W20ScalarT240/Terminal21ThirteenLowFourthReduced.lean'
ck('old exact source retained', pin(old)['git_blob'] == '86d9e1d296e8ba1765271659c0c31e53d58fe3bf')
ck('new exact source', pin(current)['git_blob'] == 'ba0e8f287d3761146d09a212f24b96b40e1a7eb6' and path.read_text() == current)
back = current
for edit in reversed(inverse['replacements']):
    ck('exact inverse region ' + str(len(checks)), back.count(edit['new']) == 1)
    back = back.replace(edit['new'], edit['old'], 1)
back = back.replace(inverse['added_private_helpers'], '', 1)
ck('whole inverse exact', back == old)

module = 'P196.W20ScalarT240.Terminal21ThirteenLowFourthReduced'
rel = 'source/Terminal21ThirteenLowFourthReduced.lean.txt'
own = parse(current, module, rel, None)[1]
old_own = {r['name']: r for r in api_old['own']}
new_own = {r['name']: r for r in own}
changed = []
for name, record in old_own.items():
    replacement = new_own[name]
    ck(name + ' unchanged complete type', replacement['type'] == record['type'])
    if replacement['full'] != record['full']:
        changed.append(name)
ck('exact two changed old proof bodies', set(changed) == {'profile_reduce', 'reduced_fourth_cover'})
helpers = {'eleven_incompatible', 'above_fourteen_incompatible', 'small_increment_zero'}
ck('only three new private scalar helpers', set(new_own) - set(old_own) == helpers)
for name, record in new_own.items():
    ck(name + ' exact partition', record['type'] + record['separator'] + record['body'] == record['full'])
    for field in ['full', 'type', 'body']:
        ck(name + ' exact ' + field, pin(record[field]) == record[field + '_pin'])
    span = record['span']
    ck(name + ' exact intervals', current[span['char_start']:span['char_end']] == record['full'] and current.encode()[span['byte_start']:span['byte_end']].decode() == record['full'])
    if name in helpers:
        ck(name + ' scalar-only private helper', record['type'].startswith('private theorem ') and 'Nat' in record['type'] and not any(word in record['type'] for word in ['List', 'Profile', 'rows', 'capsB']))
    else:
        ck(name + ' no arithmetic tactic in larger context', 'omega' not in record['body'])
for pattern in [r'^import .+$', r'^set_option .+$', r'^#print axioms .+$']:
    ck('exact controls ' + pattern, re.findall(pattern, current, re.M) == re.findall(pattern, old, re.M))
ck('predicates byte exact', all(new_own[n]['full'] == old_own[n]['full'] for n in ['ReducedProfile', 'ReducedFourthCover', 'ActualReducedRows', 'ReducedActualProfile']))
ck('actual caller proofs byte exact', all(new_own[n]['full'] == old_own[n]['full'] for n in ['caps_low11_high13_fourth_reduced_profile', 'caps_low11_high13_fourth_reduced_cover']))
ck('no proof escape or finite replay', not any(re.search(p, current) for p in [r'\bsorry\b', r'\badmit\b', r'^axiom\b', r'native_decide', r'decide \+kernel']))

whole = copy.deepcopy(api_old['whole_sources'])
whole[0].update({'pin': pin(current), 'path': rel, 'original_path': str(path), 'source_text': current})
for source in whole:
    ck(source['module'] + ' complete source identity', pin(source['source_text']) == source['pin'])
    save(source['path'], source['source_text'])
counts = {'own': len(own), 'called': len(api_old['called']), 'whole_sources': len(whole), 'prints': len(api_old['prints'])}
api = save('COMPLETE_API.json', {'own': own, 'called': api_old['called'], 'whole_sources': whole,
                              'prints': api_old['prints'], 'counts': counts})
iv = save('INVERSE.json', inverse_text)
save('historical/SOURCE_86d9.lean.txt', old)
save('historical/COMPLETE_API_86d9.json', api_old_text)

nd = R / 'root_pending/checkpoint280/native/phase21_reduced_first'
native = {}
for name in ['RECEIPT.json', 'STDOUT.txt', 'STDERR.txt']:
    native[name] = save('historical/native_original/' + name, (nd / name).read_text())
receipt = json.loads((nd / 'RECEIPT.json').read_text())
ck('retained first invocation is old source', receipt['source_git_blob'] == pin(old)['git_blob'])
ck('retained first invocation rejected', receipt['exit_code'] == -9 and receipt.get('object_bytes') is None)
ck('retained logs are empty', (nd / 'STDOUT.txt').read_bytes() == b'' and (nd / 'STDERR.txt').read_bytes() == b'')

old_boundary = json.loads((OLD / 'NATIVE_BOUNDARY.json').read_text())
for accepted in old_boundary['accepted_suppliers']:
    for field in ['receipt', 'stdout']:
        expected = accepted[field]
        matches = [p for p in (OLD / 'accepted').rglob('*') if p.is_file() and pin(p.read_bytes()) == expected]
        ck(accepted['module'] + ' retained ' + field, len(matches) == 1)
        save(str(matches[0].relative_to(OLD)), matches[0].read_text())
boundary = save('NATIVE_BOUNDARY.json', {
    'status': 'ONE_CHANGED_SOURCE_TWO_REUSE_ONLY_DIRECT_IMPORTS',
    'subject': {'module': module, 'source': pin(current), 'path': str(path),
                'imports': re.findall(r'^import (\S+)$', current, re.M),
                'prints': api_old['prints'], 'status': 'NOT_INVOKED'},
    'accepted_suppliers': old_boundary['accepted_suppliers'],
    'objects_root': old_boundary['objects_root'], 'full_transitive_count_claimed': False,
    'predecessor': {'source': pin(old), 'receipt': native['RECEIPT.json'],
                    'stdout': native['STDOUT.txt'], 'stderr': native['STDERR.txt'],
                    'exit_code': -9, 'elapsed_seconds': receipt['elapsed_seconds'],
                    'declaration_attribution': None, 'cause_attribution': None},
    'inverse': iv, 'native_owner': 'Root', 'author_native_calls': 0, 'diagnostic_calls': 0
})
review = save('REVIEW.json', {
    'status': 'STATEMENT_PRESERVING_PROOF_CONTEXT_REPAIR_SOURCE_COMPLETE',
    'original': pin(old), 'successor': pin(current), 'inverse': iv,
    'findings': [
        'The first original ended exit -9 after 241.66168 seconds with empty stdout/stderr and no object. No theorem or resource cause is attributed.',
        'All ten existing declaration types, both public actual proof bodies, all four predicate/structure bodies, imports, options and four ordered audit selectors are byte-exact.',
        'Only profile_reduce and reduced_fourth_cover proof bodies change. The three arithmetic conclusions are proved in new private Nat-only helpers. No Profile, list equation, actual caps or row data enters their omega contexts.',
        'The seven-way fourth cover now follows by explicit Or constructors and exact pair projections. It contains no arithmetic tactic or proposition search over the retained full row families.',
        'The same-row mathematical result is unchanged: old arms2/4 are excluded by global Q25 third10/14 and old arm5 forces actual H23cut4zero. All three literal row families, conditional H22 zeros and free H24 bit remain intact.',
        'The two accepted direct import originals are retained from the already closed source packet. Root owns the sole first invocation of this changed source; there is no accepted import compilation or finite classification replay.'
    ], 'counts': counts, 'checks': {'passed': len(checks), 'failed': 0},
    'author_native_calls': 0, 'diagnostic_calls': 0
})
save('COMPARISON.json', {'checks': checks, 'passed': len(checks), 'failed': 0})
save('GENERATOR.py', (D / 'generate.py').read_text())
save('CHECKER.py', Path(__file__).read_text())
save('BINDING_HELPERS.py', (R / 'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files = {str(p.relative_to(P)): pin(p.read_bytes()) for p in sorted(P.rglob('*'))
         if p.is_file() and p.name not in ['INDEX.json', 'HANDOFF.json']}
index = save('INDEX.json', {'files': files})
handoff = save('HANDOFF.json', {'status': 'SOURCE_REPAIR_COMPLETE_NATIVE_NOT_INVOKED',
    'source': pin(current), 'api': api, 'inverse': iv, 'review': review, 'index': index,
    'native_boundary': boundary, 'counts': dict(counts, files=len(files)+2),
    'checks': {'passed': len(checks), 'failed': 0}, 'native_owner': 'Root',
    'native_calls': 0, 'diagnostic_calls': 0})
print(json.dumps({'source': pin(current), 'handoff': handoff, 'index': index,
                  'api': api, 'inverse': iv, 'boundary': boundary,
                  'checks': len(checks), 'counts': counts, 'files': len(files)+2}))
