from pathlib import Path
import hashlib
import json
import re
import shutil

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/root_cp262_eleven_peer'
P = D / 'packet'
P.mkdir(parents=True, exist_ok=True)
PREFIX = 'P196.W20ScalarT240.'
checks = []

def pin(value):
    b = value if isinstance(value, bytes) else value.encode()
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}

def save(path, value):
    target = P / path
    target.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(value, ensure_ascii=False, indent=2) + '\n'
    target.write_text(text)
    return pin(text)

def ck(name, condition):
    checks.append({'name': name, 'pass': bool(condition)})

def parse(text, module, path, wanted=None):
    namespace = re.search(r'^namespace (\S+)', text, re.M).group(1)
    starts = list(re.finditer(r'^(?P<mods>(?:(?:private|noncomputable|protected) )*)(?P<kind>theorem|def|abbrev|structure|instance)\b(?P<tail>[^\n]*)', text, re.M))
    result = []
    anon = 0
    for i, m in enumerate(starts):
        kind = m.group('kind')
        if kind == 'instance':
            anon += 1
            name = '@source_instance_' + str(anon)
        else:
            name = re.match(r'\s+([A-Za-z0-9_]+)', m.group('tail')).group(1)
        if wanted is not None and name not in wanted:
            continue
        end = starts[i + 1].start() if i + 1 < len(starts) else len(text)
        block = text[m.start():end]
        stop = re.search(r'^(?:#print axioms|end\b|/--|/-!)', block, re.M)
        if stop:
            block = block[:stop.start()]
        block = block.rstrip()
        end = m.start() + len(block)
        sep = re.search(r' where\n' if kind == 'structure' else r'\s+:=', block)
        assert sep, (module, name)
        record = {'module': module, 'name': name,
                  'qualified_name': None if kind == 'instance' else namespace + '.' + name,
                  'source_scoped_id': module + ':' + name, 'kind': kind,
                  'visibility': 'private' if 'private' in m.group('mods') else 'public',
                  'source_file': path, 'source': pin(text),
                  'span': {'char_start': m.start(), 'char_end': end,
                           'byte_start': len(text[:m.start()].encode()), 'byte_end': len(text[:end].encode())},
                  'full': block, 'type': block[:sep.start()], 'separator': sep.group(), 'body': block[sep.end():]}
        for field in ['full', 'type', 'body']:
            record[field + '_pin'] = pin(record[field])
        result.append(record)
    if wanted is not None:
        assert set(wanted) == {r['name'] for r in result}, (module, wanted)
    return namespace, result

primary = {
    'Terminal9FourElevenProfileAlgebra': 'ba47f4847fbbc1d2a53004956702aba842ed5804',
    'Terminal9FourElevenProfileActual': 'd84a2e553ed928e8af234ea376c0d5e22522c10f',
}
locations = {n: R / 'root_pending/checkpoint262/source/P196/W20ScalarT240' / (n + '.lean') for n in primary}
prior = R / 'semantic_pending/root_cp259_selection_peer/packet'
ref = prior / 'reference/P196/W20ScalarT240'
for n in ['Spec', 'OuterHead', 'ColumnNormalization', 'ActualPrefixForward', 'Terminal76BoundaryAlgebra',
          'Terminal9TwelveThirdProfile', 'Terminal11SevenFutureActual', 'Terminal9FourNineSmallAlgebra',
          'Terminal17PairProfileAlgebra', 'Terminal17PairProfileActual']:
    locations[n] = ref / (n + '.lean.txt')
for n in ['Terminal9FourFourteenClosed', 'Terminal9FourFourteenSmallAlgebra']:
    locations[n] = prior / 'source/P196/W20ScalarT240' / (n + '.lean.txt')
called_names = {
    'Spec': ['capsB', 'edgeB', 'scalarCarry'],
    'OuterHead': ['HeadData', 'caps_head_data'],
    'ColumnNormalization': ['highCarryAt', 'highCarryAt_eq', 'edge_ports'],
    'ActualPrefixForward': ['forwardPrefix', 'caps_forward_prefix'],
    'Terminal76BoundaryAlgebra': ['step'],
    'Terminal9TwelveThirdProfile': ['ThirdProfile', 'caps_phase9_512_third_profile'],
    'Terminal11SevenFutureActual': ['caps_phase11_17_third_six'],
    'Terminal9FourNineSmallAlgebra': ['highTwo'],
    'Terminal9FourFourteenClosed': ['caps_phase17_selection_of_head'],
    'Terminal9FourFourteenSmallAlgebra': ['Selection'],
    'Terminal17PairProfileAlgebra': ['PairProfile'],
    'Terminal17PairProfileActual': ['caps_phase17_pair_profile'],
}

whole, own, called, prints = [], [], [], []
for name, local in locations.items():
    text = local.read_text()
    role = 'primary' if name in primary else 'reference'
    path = ('source' if role == 'primary' else 'reference') + '/P196/W20ScalarT240/' + name + '.lean.txt'
    target = P / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text)
    ns, records = parse(text, PREFIX + name, path, None if role == 'primary' else called_names[name])
    whole.append({'module': PREFIX + name, 'namespace': ns, 'role': role, 'path': path,
                  'pin': pin(text), 'source_text': text, 'local_source': str(local),
                  'imports': re.findall(r'^import (\S+)$', text, re.M)})
    (own if role == 'primary' else called).extend(records)
    if role == 'primary':
        prints.extend({'module': PREFIX + name, 'command': m.group(), 'qualified_name': ns + '.' + m.group(1)}
                      for m in re.finditer(r'^#print axioms (\S+)$', text, re.M))
sm = {w['module']: w for w in whole}
texts = {w['module'].rsplit('.', 1)[-1]: w['source_text'] for w in whole}
for w in whole:
    ck(w['module'] + ' exact whole source copy', pin((P / w['path']).read_bytes()) == w['pin'])
for n, expected in primary.items():
    ck(n + ' exact frozen identity', sm[PREFIX + n]['pin']['git_blob'] == expected)
    ck(n + ' no proof holes or extra axioms', re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s', texts[n], re.M) is None)
    ck(n + ' no evaluator or external command directives', re.search(r'\bnative_decide\b|^#(?:eval|reduce)', texts[n], re.M) is None)
    ck(n + ' direct import texts complete', all(i in sm for i in sm[PREFIX + n]['imports']))
for row in own + called:
    source = sm[row['module']]['source_text']
    span = row['span']
    ck(row['source_scoped_id'] + ' character span', source[span['char_start']:span['char_end']] == row['full'])
    ck(row['source_scoped_id'] + ' UTF8 byte span', source.encode()[span['byte_start']:span['byte_end']].decode() == row['full'])
    ck(row['source_scoped_id'] + ' exact type/body partition', row['type'] + row['separator'] + row['body'] == row['full'])
    for key in ['full', 'type', 'body']:
        ck(row['source_scoped_id'] + ' ' + key + ' identity', pin(row[key]) == row[key + '_pin'])

old_path = R / 'root_pending/checkpoint262/research/fourth11_actual_prenative_408b.lean.txt'
old = old_path.read_text()
now = texts['Terminal9FourElevenProfileActual']
before = 'Terminal9FourFourteenSmall.caps_phase17_selection_of_head'
after = 'Terminal9FourFourteenClosed.caps_phase17_selection_of_head'
history = P / 'history/Terminal9FourElevenProfileActual.408b.lean.txt'
history.parent.mkdir(parents=True, exist_ok=True)
history.write_text(old)
ck('Pre-native predecessor full identity', pin(old)['git_blob'] == '408b195a6f555c0470603e41530e90ff0fe252d2')
ck('Exactly one namespace correction', old.count(before) == 1 and old.replace(before, after) == now)
ck('Whole inverse restores predecessor', now.replace(after, before) == old)
_, old_records = parse(old, PREFIX + 'Terminal9FourElevenProfileActual', 'history/Terminal9FourElevenProfileActual.408b.lean.txt')
new_records = [x for x in own if x['module'].endswith('.Terminal9FourElevenProfileActual')]
ck('All four actual declaration types retained', [x['type'] for x in old_records] == [x['type'] for x in new_records])
ck('All imports/options/audits retained', re.findall(r'^(?:import|set_option|#print axioms).*$', old, re.M) == re.findall(r'^(?:import|set_option|#print axioms).*$', now, re.M))
inverse = {'schema': 'P196_CP262_ELEVEN_NAMESPACE_INVERSE_V1', 'old': pin(old), 'current': pin(now),
           'regions': [{'old': before, 'current': after}], 'whole_forward_verified': True,
           'whole_inverse_verified': True, 'classification': 'PRE_NATIVE_SOURCE_API_FINDING_NOT_COMPILER_DIAGNOSTIC'}
inverse_pin = save('NAMESPACE_INVERSE.json', inverse)

alg = texts['Terminal9FourElevenProfileAlgebra']
ck('Result retains exact correlated fifth/carry alternatives', '(p=4 ∧ a=0) ∨ ((p=7 ∨ p=8) ∧ a=1)' in alg)
ck('Finite subject retains seven requested cases', all('theorem at_' + str(p) + ' :' in alg for p in [4, 5, 6, 7, 8, 12, 13]))
ck('Finite gate has nine distinct binary inlets', '(a b c d e f g h i : Fin 2)' in alg)
ck('Finite theorem has no extra actual-row assumption', alg.count('capsB') == 0)
for term in ['highTwo (row11 p a b) 3 c.val=0', 'highTwo (row13 p a b c d) 2 e.val=0',
             'highTwo (row15 p a b c d e f) 2 g.val=1',
             'Selection ((row17 p a b c d e f g h).getD 1 0)',
             '(((row17 p a b c d e f g h).getD 2 0+i.val)/10)']:
    ck('Finite gate exact premise ' + term, term in alg)
public = next(r for r in new_records if r['name'] == 'caps_phase9_5121411_selected_fifth_profile')
ck('Actual width bound exactly five', '(hw : 5≤width)' in public['type'])
ck('Actual entry is the same phase9 row', '(hentry : (rows.getD (base+9) []).take 5=[5,12,14,11,p])' in public['type'])
ck('Actual conclusion uses same phase9 scalar and cut5', 'ElevenResult p (highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 5)' in public['type'])
ck('No Selection caller premise', 'Selection' not in public['type'])
ck('No independent per-phase row premise', public['type'].count('(rows : List (List Nat))') == 1)
ck('Same caps/base arguments in all nine transports', now.count('caps_forward_prefix width rows hc base hb') == 9)
for phase, k, r, bit, equality in [(9,5,5,'a','aa'),(10,5,5,'b','ba'),(11,5,5,'c','ca'),
                                  (12,5,4,'d','da'),(13,4,4,'e','ea'),(14,4,4,'f','fa'),
                                  (15,4,4,'g','ga'),(16,4,3,'h','ha'),(17,3,3,'i','ia')]:
    ck('Actual phase ' + str(phase) + ' depth/crop', re.search(r'\b' + str(phase) + r' \(by decide\) ' + str(k) + r' \(by decide\) \w+ ' + str(r) + r' \(by decide\)', now) is not None)
    ck('Actual phase ' + str(phase) + ' distinct inlet witness', 'obtain ⟨' + bit + ',' + equality + ',' in now)
ck('Phase9 third14 derived from exact same prefix', '(q9triple.symm.trans entry3)' in now)
ck('Phase11 third6 derived internally', 'simpa only [forced.2] using q11triple' in now)
ck('Phase13/15 cuts and phase17 head share the same witness', 'caps_phase11_17_third_six width rows hc base hb hw3' in now)
ck('Correct public namespace resolves exact accepted supplier', after in now and before not in now)
ck('Phase17 selection is derived from actual head', 'width rows hc base hb (by omega) q17head' in now)
for phase, deeper, bit, field in [(11,5,'c','ca'),(13,4,'e','ea'),(15,4,'g','ga'),(17,3,'i','ia')]:
    ck('Actual cut ' + str(phase) + ' retains own source scalar',
       'highCarryAt (rows.getD (base+' + str(phase) + ') []) (scalarCarry (base+' + str(phase) + ')) ' + str(deeper) + '=' + bit + '.val := ' + field + '.symm' in now)
for phase, index, bit, required in [(11,3,'c',0),(13,2,'e',0),(15,2,'g',1)]:
    ck('Two-cut gate ' + str(phase) + ' exact index and required value',
       'two_cuts (rows.getD (base+' + str(phase) + ') []) (scalarCarry (base+' + str(phase) + ')) ' + str(index) + ' ' + bit + '.val ' + str(required) in now)
ck('Selection rewrites only same phase17 coefficient/carry', 'rw [←val17_1,←carry17]' in now and 'exact h17' in now)
ck('Phase17 quotient uses actual separate depth3 inlet', 'rw [icut,val17_2] at carry17' in now)
ck('Returned a is rewritten with its actual phase9 cut', 'simpa only [aa] using result' in now)
ck('Value extraction beta reduced before take_getD rewrite', now.count('dsimp only at h') == 8)
ck('No unknown-word base identification', not any(x in now for x in ['rows.getD (base+80)', 'rows.getD ((base+80)', 'rows.getD ((base + 80)']))

finding = {'schema': 'P196_CP262_PRE_NATIVE_API_FINDING_V1', 'status': 'CORRECTED_BEFORE_ACTUAL_NATIVE',
           'historical_source': pin(old), 'current_source': pin(now),
           'finding': 'The predecessor qualified caps_phase17_selection_of_head with Terminal9FourFourteenSmall. The accepted declaration belongs to Terminal9FourFourteenClosed.',
           'correction': inverse, 'theorem_types_changed': False, 'mathematical_assumptions_changed': False,
           'observed_compiler_diagnostic': False, 'author_lane_native_invocations': 0}
finding_pin = save('FINDING.json', finding)

observations = []
for folder, name in [('fourth11_algebra_first','Terminal9FourElevenProfileAlgebra'),
                     ('fourth11_actual_first','Terminal9FourElevenProfileActual')]:
    src = R / 'root_pending/checkpoint262/native' / folder
    receipt = src / 'RECEIPT.json'
    if not receipt.exists():
        continue
    j = json.loads(receipt.read_text())
    ck(name + ' retained original receipt exact source', j['source_git_blob'] == primary[name])
    records = {}
    for leaf in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']:
        f = src / leaf
        if f.exists():
            dest = P / 'native_observations' / folder / leaf
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(f, dest)
            records[leaf] = {'path': str(dest.relative_to(P)), **pin(dest.read_bytes())}
    if j['status'] == 'PASS':
        out = (src / 'STDOUT.txt').read_text()
        selectors = [p['qualified_name'] for p in prints if p['module'] == PREFIX + name]
        ck(name + ' retained PASS exit0', j['exit_code'] == 0)
        ck(name + ' exact retained audit count', j['axiom_prints'] == len(selectors))
        ck(name + ' each audit selector present', all(n in out for n in selectors))
        ck(name + ' no rejected sorryAx', 'sorryAx' not in out)
        ck(name + ' retained stdout digest', hashlib.sha256(out.encode()).hexdigest() == j['stdout_sha256'])
    observations.append({'module': PREFIX + name, 'status': j['status'], 'records': records,
                         'ownership': 'Root sole original; reviewer did not invoke'})

api = {'schema': 'P196_CP262_ELEVEN_SOURCE_API_PEER_V1', 'scope': 'Two primary sources plus complete direct and selection-discharge contracts; no full transitive native cone claim.',
       'own_declarations': own, 'called_declarations': called, 'whole_sources': whole, 'prints': prints,
       'counts': {'own': len(own), 'called': len(called), 'whole_sources': len(whole), 'prints': len(prints)}}
api_pin = save('COMPLETE_API.json', api)
source_index_pin = save('SOURCE_INDEX.json', {'schema': 'P196_CP262_ELEVEN_SOURCE_INDEX_V1',
    'sources': [{k: v for k, v in w.items() if k != 'source_text'} for w in whole]})
prior_review = prior / 'REVIEW.json'
shutil.copyfile(prior_review, P / 'CP259_REUSED_REVIEW.json')
failed = [x for x in checks if not x['pass']]
comparison_pin = save('COMPARISON.json', {'schema': 'P196_CP262_ELEVEN_PEER_COMPARISON_V1',
    'checks': checks, 'passed': len(checks) - len(failed), 'failed': len(failed),
    'physical_evaluations': 0, 'finite_predicate_evaluations': 0, 'native_invocations': 0})
review = {'schema': 'P196_CP262_ELEVEN_INDEPENDENT_PEER_V1',
    'status': 'CLOSED' if not failed else 'BLOCKED', 'subjects': primary,
    'passed': len(checks) - len(failed), 'failed': failed,
    'findings': [finding_pin], 'inverse': inverse_pin, 'api': api_pin, 'source_index': source_index_pin,
    'comparison': comparison_pin, 'reused_peer': pin(prior_review.read_bytes()),
    'conclusions': [
        'The selected seven-value phase9 premise is explicit; no cover for every p<=18 is claimed.',
        'Nine actual suffix inlets remain distinct, with depths5,5,5,5,4,4,4,4,3 and crops at12 and16.',
        'Actual phase11 third6 derives the required cuts0,0,1 and phase17 head10 on the same rows/caps/base.',
        'Selection at phase17 is discharged internally through the accepted pair profile; it is not an added caller premise.',
        'The two-cut normalization equations use the actual scalar at their own source phase.',
        'The sole source defect was a namespace qualification, corrected before Actual invocation with all types unchanged.'
    ], 'native_observations': observations,
    'qualifications': ['Review is source/math/API and retained-receipt binding only.',
                       'No native compilation, physical transition, finite predicate, or saved query was invoked by the reviewer.',
                       'Root retains native ownership. Old408b is pre-native history, not a compiler-rejected source.',
                       'No assertion about phase5 m13/m17 follows until a separate actual adapter proves its entry.']}
review_pin = save('REVIEW.json', review)
shutil.copyfile(Path(__file__), P / 'CHECKER.py')
files = {str(p.relative_to(P)): pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index_pin = save('INDEX.json', {'schema': 'P196_CP262_ELEVEN_PEER_INDEX_V1', 'files': files})
handoff_pin = save('HANDOFF.json', {'schema': 'P196_CP262_ELEVEN_PEER_HANDOFF_V1',
    'status': review['status'], 'review': review_pin, 'api': api_pin, 'index': index_pin,
    'source_index': source_index_pin, 'namespace_inverse': inverse_pin,
    'current_actual': pin(now), 'algebra': sm[PREFIX + 'Terminal9FourElevenProfileAlgebra']['pin'],
    'checks': {'passed': len(checks)-len(failed), 'failed': len(failed)},
    'files': len(files)+2, 'native_owner': 'Root', 'reviewer_native_invocations': 0})
print(json.dumps({'review': review_pin, 'handoff': handoff_pin, 'index': index_pin,
                  'counts': api['counts'], 'checks': len(checks), 'failed': failed,
                  'files': len(files)+2}, ensure_ascii=False))
assert not failed
